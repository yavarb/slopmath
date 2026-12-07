#!/usr/bin/env python3
"""Stage 1 deterministic verifier for a SlopMath contribution.

Runs:
1. Static policy & schema lint (`tools/lint.py`)
2. Optional selective Mathlib `.olean` cache fetch (`--fetch-cache`)
3. `lake build` on the contribution modules (bounded timeout)
4. `lake env leanchecker` kernel replay of compiled `.olean` files
5. Lean 4 kernel audit:
   - Strict foundational axioms ONLY: {propext, Classical.choice, Quot.sound}
   - Zero `unsafe`, `axiom`, `opaque` declarations in submission modules
   - Exact definitional match (`Meta.isDefEq`) between Proof theorems and Statement/Target Props
   - Kernel subsumption check (`New -> Old`) for `edge_type: strengthen`
   - Real kernel dependency check (`Expr.getUsedConstants`, not just unused `import`)
   - Outputs structured `stage1_report.json`
"""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
import time
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from lint import lint_contrib_dir
from meta_schema import extract_imports


def collect_mathlib_imports(repo_root: Path, start_files: list[Path]) -> list[str]:
    """Collect transitive `Mathlib.*` imports reachable from `start_files` through `SlopMath.*`."""
    visited_slop: set[str] = set()
    mathlib_mods: set[str] = set()
    queue: list[Path] = list(start_files)

    while queue:
        f = queue.pop()
        if not f.is_file():
            continue
        for mod in extract_imports(f.read_text(encoding="utf-8")):
            if mod.startswith("Mathlib."):
                mathlib_mods.add(mod)
            elif mod.startswith("SlopMath.") and mod not in visited_slop:
                visited_slop.add(mod)
                mod_path = repo_root / Path(*mod.split(".")).with_suffix(".lean")
                if mod_path.is_file():
                    queue.append(mod_path)
    return sorted(mathlib_mods)


def lean_name_expr(name: str) -> str:
    return "`" + name


def build_kernel_audit_lean(slug: str, meta: dict) -> str:
    edge_type = meta["edge_type"]
    proof_mod = f"SlopMath.Contrib.{slug}.Proof"
    stmt_mod = f"SlopMath.Contrib.{slug}.Statement"
    extends: list[str] = list(meta["extends"])
    main_theorems: list[str] = list(meta["main_theorems"])
    subsumes: str = str(meta.get("subsumes_theorem", ""))

    extra_imports: list[str] = [proof_mod]
    for ext in extends:
        parts = ext.split(".")
        if len(parts) >= 4 and parts[0] == "SlopMath" and parts[1] == "Contrib":
            mod = f"SlopMath.Contrib.{parts[2]}.Proof"
        else:
            mod = ".".join(parts[:-1])
        if mod not in extra_imports:
            extra_imports.append(mod)

    import_lines = "\n".join(f"import {m}" for m in extra_imports)
    main_names_lean = ", ".join(lean_name_expr(m) for m in main_theorems)
    extends_names_lean = ", ".join(lean_name_expr(e) for e in extends)
    owned_mods = [proof_mod] if edge_type == "close_target" else [stmt_mod, proof_mod]
    owned_mods_lean = ", ".join(lean_name_expr(m) for m in owned_mods)
    subsumes_opt = f"some ({lean_name_expr(subsumes)})" if subsumes else "none"

    return f"""import Lean
{import_lines}

open Lean Meta Elab Command

private def allowedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

private def ownedModules : Array Name := #[{owned_mods_lean}]
private def mainTheorems : Array Name := #[{main_names_lean}]
private def declaredExtends : Array Name := #[{extends_names_lean}]
private def edgeTypeStr : String := {json.dumps(edge_type)}
private def slugStr : String := {json.dumps(slug)}
private def subsumesOpt : Option Name := {subsumes_opt}

private def isOwned (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx => ownedModules.contains env.header.moduleNames[idx]!
  | none => false

private def isExternalSlopMath (env : Environment) (n : Name) : Bool :=
  match env.getModuleIdxFor? n with
  | some idx =>
    let m := env.header.moduleNames[idx]!
    (`SlopMath).isPrefixOf m && !ownedModules.contains m
  | none => false

private partial def collectExternalSlop (env : Environment) (c : Name) :
    StateT (NameSet × NameSet) CoreM Unit := do
  if (← get).1.contains c then return
  modify fun (vis, ext) => (vis.insert c, ext)
  if isExternalSlopMath env c then
    modify fun (vis, ext) => (vis, ext.insert c)
    return
  if !isOwned env c then return
  match env.find? c with
  | some (.thmInfo t) =>
    for d in t.type.getUsedConstants ++ t.value.getUsedConstants do
      collectExternalSlop env d
  | some (.defnInfo d) =>
    for u in d.type.getUsedConstants ++ d.value.getUsedConstants do
      collectExternalSlop env u
  | some info =>
    for u in info.type.getUsedConstants do
      collectExternalSlop env u
  | none => pure ()

private def ppExpandedType (e : Expr) : MetaM String := do
  let e' ←
    match e.getAppFn with
    | .const n _ =>
      if n.getString!.startsWith "stmt_" || n.getString! == "target" then
        match (← unfoldDefinition? e) with
        | some unfolded => pure unfolded
        | none => pure e
      else pure e
    | _ => pure e
  let fmt ← ppExpr e'
  return fmt.pretty

private def jsonArrStr (xs : Array String) : String :=
  "[" ++ String.intercalate ", " (xs.toList.map (fun s => Json.str s |>.compress)) ++ "]"

run_cmd do
  let env ← getEnv
  let mut auditedCount : Nat := 0
  let mut allAxioms : NameSet := {{}}
  let mut customDefs : Array String := #[]
  let mut errors : Array String := #[]

  -- 1. Audit EVERY declaration (public and private) in the submission modules.
  for (name, cinfo) in env.constants.toList do
    unless isOwned env name do continue
    if cinfo.isUnsafe then
      errors := errors.push s!"Disallowed unsafe declaration: {{name}}"
    match cinfo with
    | .axiomInfo _ =>
      errors := errors.push s!"Disallowed axiom declaration: {{name}}"
    | .opaqueInfo _ =>
      errors := errors.push s!"Disallowed opaque declaration: {{name}}"
    | _ => pure ()

    let axs ← collectAxioms name
    for ax in axs do
      allAxioms := allAxioms.insert ax
      unless allowedAxioms.contains ax do
        errors := errors.push s!"Declaration {{name}} depends on disallowed axiom {{ax}}"

    -- Detect non-Prop custom definitions declared in Statement.lean
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx]!
    if modName == `{stmt_mod} && !name.isInternal && !isPrivateName name then
      match cinfo with
      | .defnInfo _ | .inductInfo _ =>
        let base := name.getString!
        if !base.startsWith "stmt_" && !base.startsWith "match_" && !base.startsWith "proof_" then
          customDefs := customDefs.push name.toString
      | _ => pure ()
    auditedCount := auditedCount + 1

  if auditedCount == 0 then
    errors := errors.push "No declarations found in submission modules."

  -- 2. Verify main theorems exist, match Statement/Target via Meta.isDefEq, and collect real kernel deps.
  let mut thmSummaries : Array Json := #[]
  let mut externalSlopUsed : NameSet := {{}}

  for thmName in mainTheorems do
    match env.find? thmName with
    | none =>
      errors := errors.push s!"Declared main theorem not found: {{thmName}}"
    | some cinfo =>
      match cinfo with
      | .thmInfo ti =>
        let (tyStr, matchOk, matchErr) ← liftTermElabM do
          let s ← ppExpandedType ti.type
          if edgeTypeStr == "close_target" then
            let targetName := declaredExtends[0]!
            match env.find? targetName with
            | none => pure (s, false, s!"Target constant {{targetName}} not found")
            | some _ =>
              let ok ← isDefEq ti.type (mkConst targetName)
              pure (s, ok, if ok then "" else s!"Theorem {{thmName}} type is not definitionally equal to {{targetName}}")
          else
            let shortName := thmName.getString!
            let stmtName := Name.str (Name.str (Name.str `SlopMath "Contrib") slugStr) ("stmt_" ++ shortName)
            match env.find? stmtName with
            | none => pure (s, false, s!"Missing matching statement definition {{stmtName}} in Statement.lean")
            | some _ =>
              let ok ← isDefEq ti.type (mkConst stmtName)
              pure (s, ok, if ok then "" else s!"Theorem {{thmName}} type does not match {{stmtName}}")
        if !matchOk then
          errors := errors.push matchErr
        let ((), (_, extSet)) ← liftCoreM <| (collectExternalSlop env thmName).run ({{}}, {{}})
        for e in extSet.toList do
          externalSlopUsed := externalSlopUsed.insert e
        let axs ← collectAxioms thmName
        let axJson := Json.arr (axs.map (fun a => Json.str a.toString))
        thmSummaries := thmSummaries.push (Json.mkObj [
          ("name", Json.str thmName.toString),
          ("type", Json.str tyStr),
          ("axioms", axJson)
        ])
      | _ =>
        errors := errors.push s!"Declared main_theorem {{thmName}} is not a theorem."

  -- 3. For `strengthen`, verify `subsumes_theorem` proves `New -> Old` in the kernel!
  let mut subsumesVerified : Bool := false
  if edgeTypeStr == "strengthen" then
    match subsumesOpt with
    | none => errors := errors.push "Missing subsumes_theorem for strengthen edge."
    | some subName =>
      match env.find? subName with
      | some (.thmInfo subInfo) =>
        let ((), (_, extSet)) ← liftCoreM <| (collectExternalSlop env subName).run ({{}}, {{}})
        for e in extSet.toList do
          externalSlopUsed := externalSlopUsed.insert e
        let oldName := declaredExtends[0]!
        let newThmName := mainTheorems[0]!
        match env.find? oldName, env.find? newThmName with
        | some oldInfo, some (.thmInfo newInfo) =>
          let ok ← liftTermElabM do
            let expected := mkForall `_ BinderInfo.default newInfo.type oldInfo.type
            isDefEq subInfo.type expected
          if ok then
            subsumesVerified := true
          else
            errors := errors.push s!"Subsumption theorem {{subName}} must have type `({{newThmName}} type) -> ({{oldName}} type)`."
        | _, _ =>
          errors := errors.push s!"Cannot check subsumption: missing {{oldName}} or {{newThmName}}."
      | _ =>
        errors := errors.push s!"subsumes_theorem {{subName}} not found or not a theorem."

  -- 4. Verify real kernel connection to existing SlopMath graph.
  if externalSlopUsed.isEmpty then
    errors := errors.push "Submission does not genuinely reference any existing SlopMath declaration in its compiled types or proofs."

  for ext in declaredExtends do
    match env.find? ext with
    | none => errors := errors.push s!"Declared extends target does not exist: {{ext}}"
    | some _ =>
      unless externalSlopUsed.contains ext do
        -- For strengthen, old theorem's type constants may appear instead of the old theorem name itself.
        if edgeTypeStr == "strengthen" && subsumesVerified then
          pure ()
        else
          errors := errors.push s!"Declared extends target {{ext}} is not referenced in compiled types or proof terms (no fake imports allowed)."

  let mut distinctModules : NameSet := {{}}
  for e in externalSlopUsed.toList do
    if let some idx := env.getModuleIdxFor? e then
      let m := env.header.moduleNames[idx]!
      let norm :=
        match m.components with
        | `SlopMath :: `Contrib :: s :: _ => Name.str (Name.str `SlopMath "Contrib") s.toString
        | _ => m
      distinctModules := distinctModules.insert norm

  if edgeTypeStr == "compose" && distinctModules.size < 2 then
    errors := errors.push s!"compose submission must reference constants from at least 2 distinct SlopMath modules (found {{distinctModules.size}})."

  let report := Json.mkObj [
    ("ok", Json.bool errors.isEmpty),
    ("audited_declarations", Json.num auditedCount),
    ("axioms", Json.arr (allAxioms.toList.toArray.map (fun a => Json.str a.toString))),
    ("external_slopmath_constants", Json.arr (externalSlopUsed.toList.toArray.map (fun c => Json.str c.toString))),
    ("external_slopmath_modules", Json.arr (distinctModules.toList.toArray.map (fun m => Json.str m.toString))),
    ("custom_defs_detected", Json.arr (customDefs.map Json.str)),
    ("subsumes_verified", Json.bool subsumesVerified),
    ("theorems", Json.arr thmSummaries),
    ("errors", Json.arr (errors.map Json.str))
  ]
  IO.println ("SLOPMATH_AUDIT_JSON:" ++ report.compress)
  if !errors.isEmpty then
    throwError "Kernel audit failed with {{errors.size}} error(s)."
"""


def run_cmd(cmd: list[str], cwd: Path, timeout_s: int) -> tuple[int, str, str]:
    proc = subprocess.run(
        cmd,
        cwd=str(cwd),
        capture_output=True,
        text=True,
        timeout=timeout_s,
    )
    return proc.returncode, proc.stdout, proc.stderr


def main() -> int:
    ap = argparse.ArgumentParser(description="Run full Stage 1 deterministic verification.")
    ap.add_argument("contrib_dir", type=Path, help="Path to SlopMath/Contrib/<Slug>")
    ap.add_argument("--repo-root", type=Path, default=Path("."))
    ap.add_argument("--output", type=Path, default=Path("stage1_report.json"))
    ap.add_argument("--fetch-cache", action="store_true", help="Fetch selective Mathlib olean cache before building")
    ap.add_argument("--timeout", type=int, default=600, help="Build timeout in seconds")
    args = ap.parse_args()

    repo_root = args.repo_root.resolve()
    contrib_dir = (repo_root / args.contrib_dir).resolve() if not args.contrib_dir.is_absolute() else args.contrib_dir.resolve()
    t0 = time.monotonic()

    lint_res = lint_contrib_dir(contrib_dir)
    if not lint_res["ok"]:
        report = {
            "verdict": "rejected",
            "stage": "lint",
            "slug": lint_res["slug"],
            "errors": lint_res["errors"],
            "elapsed_s": round(time.monotonic() - t0, 2),
        }
        args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(json.dumps(report, indent=2))
        return 1

    slug = lint_res["slug"]
    meta = lint_res["meta"]
    edge_type = meta["edge_type"]
    targets = [f"SlopMath.Contrib.{slug}.Proof"]
    if edge_type != "close_target":
        targets.insert(0, f"SlopMath.Contrib.{slug}.Statement")

    # Optional selective Mathlib cache fetch (keeps CI fast and within 14 GB disk)
    if args.fetch_cache:
        src_files = [contrib_dir / "Proof.lean"]
        if (contrib_dir / "Statement.lean").is_file():
            src_files.append(contrib_dir / "Statement.lean")
        mathlib_mods = collect_mathlib_imports(repo_root, src_files)
        if mathlib_mods:
            rc, out, err = run_cmd(["lake", "exe", "cache", "get", *mathlib_mods], repo_root, timeout_s=args.timeout)
            if rc != 0:
                report = {
                    "verdict": "fault",
                    "stage": "cache",
                    "slug": slug,
                    "errors": [f"Selective Mathlib cache fetch failed (rc={rc}): {(err or out)[-1000:]}"],
                    "elapsed_s": round(time.monotonic() - t0, 2),
                }
                args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
                print(json.dumps(report, indent=2))
                return 2

    # Build submission modules
    rc, out, err = run_cmd(["lake", "build", *targets], repo_root, timeout_s=args.timeout)
    if rc != 0:
        combined = (out + "\n" + err)[-2500:]
        report = {
            "verdict": "rejected",
            "stage": "lake_build",
            "slug": slug,
            "errors": [f"lake build failed (rc={rc}): {combined}"],
            "elapsed_s": round(time.monotonic() - t0, 2),
        }
        args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(json.dumps(report, indent=2))
        return 1

    # Replay compiled .oleans through leanchecker
    rc, out, err = run_cmd(["lake", "env", "leanchecker", *targets], repo_root, timeout_s=args.timeout)
    if rc != 0:
        combined = (out + "\n" + err)[-2000:]
        report = {
            "verdict": "rejected",
            "stage": "leanchecker",
            "slug": slug,
            "errors": [f"leanchecker kernel replay failed (rc={rc}): {combined}"],
            "elapsed_s": round(time.monotonic() - t0, 2),
        }
        args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(json.dumps(report, indent=2))
        return 1

    # Run Lean 4 kernel axiom + statement-match + dependency audit
    audit_src = build_kernel_audit_lean(slug, meta)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write(audit_src)
        audit_path = Path(tf.name)
    try:
        rc, out, err = run_cmd(["lake", "env", "lean", str(audit_path)], repo_root, timeout_s=args.timeout)
    finally:
        audit_path.unlink(missing_ok=True)

    kernel_json = None
    for line in out.splitlines():
        if line.startswith("SLOPMATH_AUDIT_JSON:"):
            kernel_json = json.loads(line[len("SLOPMATH_AUDIT_JSON:"):])
            break

    if rc != 0 or not kernel_json or not kernel_json.get("ok"):
        combined = (out + "\n" + err)[-2000:]
        errs = (kernel_json or {}).get("errors") or [f"Kernel audit failed (rc={rc}): {combined}"]
        report = {
            "verdict": "rejected",
            "stage": "kernel_audit",
            "slug": slug,
            "meta": meta,
            "kernel": kernel_json,
            "errors": errs,
            "elapsed_s": round(time.monotonic() - t0, 2),
        }
        args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
        print(json.dumps(report, indent=2))
        return 1

    report = {
        "verdict": "stage1_passed",
        "stage": "complete",
        "slug": slug,
        "meta": meta,
        "leanchecker": "passed",
        "kernel": kernel_json,
        "errors": [],
        "elapsed_s": round(time.monotonic() - t0, 2),
    }
    args.output.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(report, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
