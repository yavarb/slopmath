#!/usr/bin/env python3
"""Static policy and syntax linter for SlopMath contributions (runs before Lean)."""

from __future__ import annotations

import argparse
import json
import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from meta_schema import (
    SLUG_RE,
    extract_imports,
    load_meta,
    strip_lean_comments,
    validate_meta,
)

MAX_META_BYTES = 4 * 1024
MAX_STATEMENT_BYTES = 32 * 1024
MAX_PROOF_BYTES = 256 * 1024

BANNED_PATTERNS: list[tuple[str, re.Pattern[str]]] = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("native_decide", re.compile(r"\bnative_decide\b")),
    ("implemented_by", re.compile(r"\bimplemented_by\b")),
    ("debug.skipKernelTC", re.compile(r"skipKernelTC")),
    ("axiom declaration", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?axiom\b")),
    ("opaque declaration", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?opaque\b")),
    ("unsafe declaration", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?unsafe\b")),
    ("partial declaration", re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?partial\b")),
    ("extern attribute", re.compile(r"@\[[^\]]*\bextern\b")),
    ("attribute command", re.compile(r"(?m)^\s*(?:local\s+)?attribute\s*\[")),
    ("macro/syntax/elab metaprogramming", re.compile(r"(?m)^\s*(?:local\s+|scoped\s+)?(?:macro|macro_rules|syntax|elab|elab_rules|declare_syntax_cat)\b")),
    ("run_cmd / #eval / #check / #print", re.compile(r"(?m)^\s*(?:run_cmd|run_meta|#eval|#check|#print|#reduce)\b")),
    ("set_option", re.compile(r"(?m)^\s*set_option\b")),
    ("wildcard `import Mathlib` (use scoped imports)", re.compile(r"(?m)^\s*import\s+Mathlib\s*$")),
    ("local/global instance override", re.compile(r"(?m)^\s*(?:local\s+|scoped\s+)?instance\b")),
]

THEOREM_IN_STMT_RE = re.compile(r"(?m)^\s*(?:private\s+|protected\s+)?(?:theorem|lemma|example)\b")
CUSTOM_DEF_IN_STMT_RE = re.compile(
    r"(?m)^\s*(?:noncomputable\s+)?(?:private\s+|protected\s+)?(?:structure|inductive|class|abbrev)\b"
)
DEF_NAME_RE = re.compile(
    r"(?m)^\s*(?:noncomputable\s+)?(?:private\s+|protected\s+)?def\s+([A-Za-z0-9_']+)"
)


def check_lean_source(path: Path, max_bytes: int, role: str, uses_custom_defs: bool) -> list[str]:
    errors: list[str] = []
    raw = path.read_bytes()
    if len(raw) > max_bytes:
        errors.append(f"{path.name} exceeds size limit ({len(raw)} > {max_bytes} bytes).")
    text = raw.decode("utf-8", errors="strict")
    clean = strip_lean_comments(text)

    for label, pat in BANNED_PATTERNS:
        if pat.search(clean):
            errors.append(f"{path.name} contains banned construct: {label}.")

    if role == "statement":
        if THEOREM_IN_STMT_RE.search(clean):
            errors.append("Statement.lean must not contain theorems/lemmas/proofs; declare `def stmt_<name> : Prop := ...` only.")
        if not uses_custom_defs:
            if CUSTOM_DEF_IN_STMT_RE.search(clean):
                errors.append(
                    "Statement.lean declares a structure/inductive/class/abbrev while meta.yaml has uses_custom_defs: false."
                )
            for m in DEF_NAME_RE.finditer(clean):
                dname = m.group(1)
                if not dname.startswith("stmt_"):
                    errors.append(
                        f"Statement.lean defines '{dname}' without 'stmt_' prefix while uses_custom_defs: false. "
                        "Either rename to stmt_<name> : Prop or set uses_custom_defs: true."
                    )

    return errors


def lint_contrib_dir(contrib_dir: Path) -> dict:
    errors: list[str] = []
    slug = contrib_dir.name

    if not contrib_dir.is_dir():
        return {"ok": False, "slug": slug, "errors": [f"Directory does not exist: {contrib_dir}"]}

    allowed_files = {"meta.yaml", "Statement.lean", "Proof.lean"}
    present = {p.name for p in contrib_dir.iterdir() if not p.name.startswith(".")}
    extra = present - allowed_files
    if extra:
        errors.append(f"Unexpected files in {contrib_dir}: {sorted(extra)}. Allowed: {sorted(allowed_files)}.")

    meta_path = contrib_dir / "meta.yaml"
    proof_path = contrib_dir / "Proof.lean"
    stmt_path = contrib_dir / "Statement.lean"

    if not meta_path.is_file():
        errors.append("Missing required meta.yaml.")
        return {"ok": False, "slug": slug, "errors": errors}
    if meta_path.stat().st_size > MAX_META_BYTES:
        errors.append(f"meta.yaml exceeds {MAX_META_BYTES} bytes.")

    try:
        meta = load_meta(meta_path)
    except Exception as exc:
        return {"ok": False, "slug": slug, "errors": [f"Failed to parse meta.yaml: {exc}"]}

    errors.extend(validate_meta(meta, slug))
    edge_type = meta.get("edge_type")
    uses_custom_defs = bool(meta.get("uses_custom_defs", False))

    if not proof_path.is_file():
        errors.append("Missing required Proof.lean.")
    else:
        errors.extend(check_lean_source(proof_path, MAX_PROOF_BYTES, "proof", uses_custom_defs))

    if edge_type != "close_target":
        if not stmt_path.is_file():
            errors.append(f"Missing required Statement.lean (required for edge_type='{edge_type}').")
        else:
            errors.extend(check_lean_source(stmt_path, MAX_STATEMENT_BYTES, "statement", uses_custom_defs))
            if proof_path.is_file():
                proof_imports = extract_imports(proof_path.read_text(encoding="utf-8"))
                expected_stmt_mod = f"SlopMath.Contrib.{slug}.Statement"
                if expected_stmt_mod not in proof_imports:
                    errors.append(f"Proof.lean must import {expected_stmt_mod}.")
    else:
        if stmt_path.is_file():
            errors.append("close_target submissions should not include Statement.lean; prove the pinned Target directly in Proof.lean.")
        if proof_path.is_file() and isinstance(meta.get("extends"), list) and meta["extends"]:
            target_decl = str(meta["extends"][0])
            target_mod = ".".join(target_decl.split(".")[:-1])
            proof_imports = extract_imports(proof_path.read_text(encoding="utf-8"))
            if target_mod not in proof_imports:
                errors.append(f"Proof.lean must import target module {target_mod}.")

    return {
        "ok": len(errors) == 0,
        "slug": slug,
        "dir": str(contrib_dir),
        "meta": meta,
        "errors": errors,
    }


def lint_pr_diff(diff_path: Path, repo_root: Path) -> dict:
    """Validate `git diff --name-status HEAD^1 HEAD` output: strictly ONE new Contrib/<Slug>/ dir."""
    errors: list[str] = []
    lines = [ln.strip() for ln in diff_path.read_text(encoding="utf-8").splitlines() if ln.strip()]
    if not lines:
        return {"ok": False, "errors": ["PR diff is empty."]}

    slugs: set[str] = set()
    files: list[str] = []
    for ln in lines:
        parts = ln.split("\t")
        if len(parts) < 2:
            parts = ln.split()
        st, fpath = parts[0], parts[-1]
        if st != "A":
            errors.append(f"Only new files (status A) are allowed in contribution PRs; got {st} {fpath}.")
            continue
        m = re.match(r"^SlopMath/Contrib/([A-Za-z0-9_]+)/(meta\.yaml|Statement\.lean|Proof\.lean)$", fpath)
        if not m:
            errors.append(
                f"Disallowed path '{fpath}'. PRs may only add SlopMath/Contrib/<Slug>/{{meta.yaml,Statement.lean,Proof.lean}}."
            )
            continue
        slug = m.group(1)
        if not SLUG_RE.match(slug):
            errors.append(f"Invalid contribution slug '{slug}'. Must be UpperCamelCase (3-64 alphanumeric chars).")
        slugs.add(slug)
        files.append(fpath)

    if len(slugs) != 1:
        errors.append(f"PR must add exactly one contribution directory under SlopMath/Contrib/, found: {sorted(slugs)}.")
        return {"ok": False, "errors": errors, "files": files}

    slug = next(iter(slugs))
    contrib_dir = repo_root / "SlopMath" / "Contrib" / slug
    res = lint_contrib_dir(contrib_dir)
    res["errors"] = errors + res.get("errors", [])
    res["ok"] = len(res["errors"]) == 0
    res["files"] = files
    return res


def main() -> int:
    ap = argparse.ArgumentParser(description="Lint a SlopMath contribution or PR diff.")
    ap.add_argument("--dir", type=Path, help="Path to SlopMath/Contrib/<Slug>")
    ap.add_argument("--pr-diff", type=Path, help="Path to git diff --name-status file")
    ap.add_argument("--repo-root", type=Path, default=Path("."))
    args = ap.parse_args()

    if args.pr_diff:
        out = lint_pr_diff(args.pr_diff, args.repo_root)
    elif args.dir:
        out = lint_contrib_dir(args.dir)
    else:
        ap.error("Specify either --dir or --pr-diff")

    print(json.dumps(out, indent=2))
    return 0 if out["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
