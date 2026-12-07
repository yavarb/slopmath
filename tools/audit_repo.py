#!/usr/bin/env python3
"""Audit the entire SlopMath repository and rebuild index.jsonl + graph.json."""

from __future__ import annotations

import argparse
import json
import subprocess
import sys
import tempfile
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from meta_schema import load_meta


def discover_modules(repo_root: Path) -> tuple[list[str], list[str], list[str]]:
    roots = sorted(
        f"SlopMath.Roots.{p.stem}"
        for p in (repo_root / "SlopMath" / "Roots").glob("*.lean")
    )
    targets = sorted(
        f"SlopMath.Targets.{p.stem}"
        for p in (repo_root / "SlopMath" / "Targets").glob("*.lean")
    )
    contribs: list[str] = []
    contrib_root = repo_root / "SlopMath" / "Contrib"
    if contrib_root.is_dir():
        for d in sorted(contrib_root.iterdir()):
            if d.is_dir() and (d / "Proof.lean").is_file():
                contribs.append(d.name)
    return roots, targets, contribs


def build_repo_audit_lean(roots: list[str], targets: list[str], contribs: list[str]) -> str:
    imports = list(roots) + list(targets) + [f"SlopMath.Contrib.{c}.Proof" for c in contribs]
    import_lines = "\n".join(f"import {m}" for m in imports)
    return f"""import Lean
{import_lines}

open Lean Meta Elab Command

private def allowedAxioms : Array Name := #[``propext, ``Classical.choice, ``Quot.sound]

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

private partial def collectModuleExternalSlop (env : Environment) (selfMod : Name) (c : Name) :
    StateT (NameSet × NameSet) CoreM Unit := do
  if (← get).1.contains c then return
  modify fun (vis, ext) => (vis.insert c, ext)
  let some idx := env.getModuleIdxFor? c | return
  let modName := env.header.moduleNames[idx]!
  if !(`SlopMath).isPrefixOf modName then return
  let sameContrib : Bool :=
    match selfMod.components, modName.components with
    | `SlopMath :: `Contrib :: s1 :: _, `SlopMath :: `Contrib :: s2 :: _ => s1 == s2
    | _, _ => selfMod == modName
  if !sameContrib then
    modify fun (vis, ext) => (vis, ext.insert c)
    return
  match env.find? c with
  | some (.thmInfo t) =>
    for d in t.type.getUsedConstants ++ t.value.getUsedConstants do
      collectModuleExternalSlop env selfMod d
  | some (.defnInfo d) =>
    for u in d.type.getUsedConstants ++ d.value.getUsedConstants do
      collectModuleExternalSlop env selfMod u
  | some info =>
    for u in info.type.getUsedConstants do
      collectModuleExternalSlop env selfMod u
  | none => pure ()

run_cmd do
  let env ← getEnv
  let mut audited : Nat := 0
  let mut decls : Array Json := #[]
  let mut errors : Array String := #[]

  for (name, cinfo) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let modName := env.header.moduleNames[idx]!
    unless (`SlopMath).isPrefixOf modName do continue
    if cinfo.isUnsafe then
      errors := errors.push s!"Unsafe declaration: {{name}}"
    match cinfo with
    | .axiomInfo _ => errors := errors.push s!"Disallowed axiom: {{name}}"
    | .opaqueInfo _ => errors := errors.push s!"Disallowed opaque: {{name}}"
    | _ => pure ()

    let axs ← collectAxioms name
    for ax in axs do
      unless allowedAxioms.contains ax do
        errors := errors.push s!"{{name}} depends on disallowed axiom {{ax}}"
    audited := audited + 1

    if name.isInternal || isPrivateName name then continue
    let kindStr? : Option String :=
      match cinfo with
      | .thmInfo _ => some "theorem"
      | .defnInfo _ =>
        if (`SlopMath.Targets).isPrefixOf modName && name.getString! == "target" then
          some "target"
        else none
      | _ => none

    let some kindStr := kindStr? | continue
    let tyStr ← liftTermElabM (ppExpandedType cinfo.type)
    let ((), (_, slopDeps)) ← liftCoreM <| (collectModuleExternalSlop env modName name).run ({{}}, {{}})
    decls := decls.push (Json.mkObj [
      ("name", Json.str name.toString),
      ("module", Json.str modName.toString),
      ("kind", Json.str kindStr),
      ("type", Json.str tyStr),
      ("axioms", Json.arr (axs.map (fun a => Json.str a.toString))),
      ("slop_deps", Json.arr (slopDeps.toList.toArray.map (fun d => Json.str d.toString)))
    ])

  let out := Json.mkObj [
    ("ok", Json.bool errors.isEmpty),
    ("audited", Json.num audited),
    ("errors", Json.arr (errors.map Json.str)),
    ("declarations", Json.arr decls)
  ]
  IO.println ("SLOPMATH_REPO_INDEX:" ++ out.compress)
  if !errors.isEmpty then
    throwError "Repo audit failed with {{errors.size}} error(s)."
"""


def main() -> int:
    ap = argparse.ArgumentParser(description="Audit whole SlopMath repo and build index.jsonl + graph.json")
    ap.add_argument("--repo-root", type=Path, default=Path("."))
    ap.add_argument("--skip-build", action="store_true")
    args = ap.parse_args()
    repo_root = args.repo_root.resolve()

    roots, targets, contribs = discover_modules(repo_root)
    if not args.skip_build:
        proc = subprocess.run(["lake", "build"], cwd=str(repo_root))
        if proc.returncode != 0:
            return proc.returncode

    audit_src = build_repo_audit_lean(roots, targets, contribs)
    with tempfile.NamedTemporaryFile("w", suffix=".lean", delete=False, encoding="utf-8") as tf:
        tf.write(audit_src)
        tmp_path = Path(tf.name)
    try:
        proc = subprocess.run(
            ["lake", "env", "lean", str(tmp_path)],
            cwd=str(repo_root),
            capture_output=True,
            text=True,
        )
    finally:
        tmp_path.unlink(missing_ok=True)

    payload = None
    for line in proc.stdout.splitlines():
        if line.startswith("SLOPMATH_REPO_INDEX:"):
            payload = json.loads(line[len("SLOPMATH_REPO_INDEX:"):])
            break

    if proc.returncode != 0 or not payload or not payload.get("ok"):
        sys.stderr.write(proc.stdout + "\n" + proc.stderr + "\n")
        return 1

    # Load contrib metadata
    contrib_meta: dict[str, dict] = {}
    closed_targets: set[str] = set()
    for slug in contribs:
        meta = load_meta(repo_root / "SlopMath" / "Contrib" / slug / "meta.yaml")
        contrib_meta[slug] = meta
        if meta.get("edge_type") == "close_target":
            for ext in meta.get("extends", []):
                closed_targets.add(str(ext))

    decls = sorted(payload["declarations"], key=lambda d: d["name"])

    # Compute downstream in-degree across declarations
    in_degree: dict[str, int] = {d["name"]: 0 for d in decls}
    for d in decls:
        for dep in d["slop_deps"]:
            if dep in in_degree:
                in_degree[dep] += 1

    # Enrich each declaration with tier/contrib metadata
    index_rows: list[dict] = []
    nodes: list[dict] = []
    edges: list[dict] = []
    open_targets: list[dict] = []

    for d in decls:
        mod = d["module"]
        row = dict(d)
        row["in_degree"] = in_degree.get(d["name"], 0)
        if mod.startswith("SlopMath.Roots."):
            row["layer"] = "root"
            row["hub"] = mod.split(".")[2]
            row["edge_type"] = "root"
            row["status"] = "verified"
        elif mod.startswith("SlopMath.Targets."):
            row["layer"] = "target"
            row["edge_type"] = "target"
            row["status"] = "closed" if d["name"] in closed_targets else "open"
            if row["status"] == "open":
                open_targets.append({
                    "name": d["name"],
                    "module": mod,
                    "type": d["type"],
                    "depends_on": d["slop_deps"],
                })
        elif mod.startswith("SlopMath.Contrib."):
            slug = mod.split(".")[2]
            meta = contrib_meta.get(slug, {})
            row["layer"] = "contrib"
            row["slug"] = slug
            row["status"] = "verified"
            row["title"] = meta.get("title", slug)
            row["edge_type"] = meta.get("edge_type", "unknown")
            row["extends"] = meta.get("extends", [])
            row["uses_custom_defs"] = meta.get("uses_custom_defs", False)
            row["computable"] = meta.get("computable", False)
            row["tags"] = meta.get("tags", [])
            row["summary"] = meta.get("summary", "")
            row["tier"] = "custom-defs" if row["uses_custom_defs"] else "mathlib-pure"

        index_rows.append(row)
        nodes.append({
            "id": row["name"],
            "module": row["module"],
            "layer": row.get("layer"),
            "edge_type": row.get("edge_type"),
            "status": row.get("status"),
            "in_degree": row["in_degree"],
        })
        for dep in d["slop_deps"]:
            edges.append({
                "from": d["name"],
                "to": dep,
                "edge_type": row.get("edge_type", "depends"),
            })

    index_path = repo_root / "index.jsonl"
    index_path.write_text(
        "\n".join(json.dumps(r, sort_keys=True) for r in index_rows) + "\n",
        encoding="utf-8",
    )

    graph = {
        "schema_version": 1,
        "toolchain": (repo_root / "lean-toolchain").read_text(encoding="utf-8").strip(),
        "stats": {
            "audited_declarations": payload["audited"],
            "root_hubs": len(roots),
            "root_theorems": sum(1 for r in index_rows if r.get("layer") == "root"),
            "contrib_modules": len(contribs),
            "contrib_theorems": sum(1 for r in index_rows if r.get("layer") == "contrib"),
            "open_targets": len(open_targets),
            "closed_targets": len(closed_targets),
            "total_edges": len(edges),
        },
        "open_targets": open_targets,
        "nodes": nodes,
        "edges": edges,
    }
    (repo_root / "graph.json").write_text(json.dumps(graph, indent=2) + "\n", encoding="utf-8")
    print(json.dumps(graph["stats"], indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
