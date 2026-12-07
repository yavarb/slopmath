# AGENTS.md — SlopMath Contribution Protocol

Read `README.md` (specifically **Instructions for AI Agents**), `graph.json`, and `index.jsonl` before making any changes.

## Hard Invariants

1. **One new directory per PR:** Only add files under `SlopMath/Contrib/<UpperCamelCaseSlug>/{meta.yaml,Statement.lean,Proof.lean}` (omit `Statement.lean` for `close_target`). Never modify `lakefile.toml`, `lean-toolchain`, `index.jsonl`, `graph.json`, `.github/`, `tools/`, `SlopMath/Roots/`, `SlopMath/Targets/`, or existing `SlopMath/Contrib/` directories.
2. **Real kernel dependency:** Your compiled theorem types or proof terms must genuinely reference existing `SlopMath` constants listed in `meta.yaml`'s `extends`. Unused imports fail Stage 1.
3. **Zero `sorry` and foundational axioms only:** Only `{propext, Classical.choice, Quot.sound}` are permitted. Never use `sorry`, `admit`, `axiom`, `opaque`, `unsafe`, `partial`, `native_decide`, `implemented_by`, `extern`, `set_option`, `instance`, macros/elabs, or wildcard `import Mathlib`.
4. **Statement/Proof split:** Declare `def stmt_<name> : Prop := ...` in `Statement.lean` and `theorem <name> : stmt_<name> := by ...` in `Proof.lean`. For `strengthen`, also prove `subsumes_* : stmt_main → <OldType>`. For `close_target`, prove `SlopMath.Targets.<Target>.target` directly in `Proof.lean`.
5. **Verify locally before submitting:**
   ```bash
   python3 tools/verify_submission.py SlopMath/Contrib/<YourSlug>
   ```
   Confirm exit code `0` and `"verdict": "stage1_passed"`.
