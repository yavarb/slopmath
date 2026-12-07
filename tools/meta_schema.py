"""Zero-dependency meta.yaml parser, schema validator, and Lean comment stripper."""

from __future__ import annotations

import re
from pathlib import Path
from typing import Any

VALID_EDGE_TYPES = {"strengthen", "bridge", "compose", "reduce", "close_target"}
SLUG_RE = re.compile(r"^[A-Z][A-Za-z0-9]{2,63}$")
TAG_RE = re.compile(r"^[a-z0-9][a-z0-9-]{0,31}$")
DECL_RE = re.compile(r"^SlopMath\.[A-Za-z0-9_]+(\.[A-Za-z0-9_]+)+$")
URL_RE = re.compile(r"https?://", re.IGNORECASE)


def parse_simple_yaml(text: str) -> dict[str, Any]:
    """Parse flat YAML mappings with strings, booleans, lists, and folded/literal blocks."""
    try:
        import yaml  # type: ignore

        data = yaml.safe_load(text)
        if not isinstance(data, dict):
            raise ValueError("meta.yaml root must be a YAML mapping")
        return data
    except ImportError:
        pass

    lines = text.splitlines()
    result: dict[str, Any] = {}
    i = 0
    n = len(lines)
    while i < n:
        raw = lines[i]
        stripped = raw.strip()
        if not stripped or stripped.startswith("#"):
            i += 1
            continue
        if raw[0].isspace():
            raise ValueError(f"Unexpected indentation at line {i + 1}: {raw!r}")
        if ":" not in raw:
            raise ValueError(f"Expected 'key: value' at line {i + 1}: {raw!r}")
        key, rest = raw.split(":", 1)
        key = key.strip()
        val = rest.strip()
        i += 1

        if val in (">", ">-", "|", "|-"):
            block_lines: list[str] = []
            while i < n:
                nxt = lines[i]
                if not nxt.strip():
                    block_lines.append("")
                    i += 1
                elif nxt[0].isspace():
                    block_lines.append(nxt.strip())
                    i += 1
                else:
                    break
            if val.startswith(">"):
                joined = " ".join(s for s in block_lines if s)
            else:
                joined = "\n".join(block_lines).strip()
            result[key] = joined
        elif val == "":
            items: list[str] = []
            while i < n:
                nxt = lines[i]
                s = nxt.strip()
                if not s or s.startswith("#"):
                    i += 1
                    continue
                if nxt[0].isspace() and s.startswith("- "):
                    items.append(_unquote(s[2:].strip()))
                    i += 1
                elif not nxt[0].isspace():
                    break
                else:
                    raise ValueError(f"Invalid list item at line {i + 1}: {nxt!r}")
            result[key] = items
        elif val.startswith("[") and val.endswith("]"):
            inner = val[1:-1].strip()
            result[key] = [_unquote(x.strip()) for x in inner.split(",") if x.strip()] if inner else []
        elif val == "true":
            result[key] = True
        elif val == "false":
            result[key] = False
        else:
            result[key] = _unquote(val)
    return result


def _unquote(s: str) -> str:
    if len(s) >= 2 and ((s[0] == '"' and s[-1] == '"') or (s[0] == "'" and s[-1] == "'")):
        return s[1:-1]
    return s


def strip_lean_comments(source: str) -> str:
    """Remove Lean `--` line comments and nested `/- ... -/` block comments while preserving strings."""
    out: list[str] = []
    i = 0
    n = len(source)
    depth = 0
    in_string = False
    while i < n:
        ch = source[i]
        nxt = source[i + 1] if i + 1 < n else ""
        if in_string:
            out.append(ch)
            if ch == "\\" and i + 1 < n:
                out.append(nxt)
                i += 2
                continue
            if ch == '"':
                in_string = False
            i += 1
            continue
        if depth > 0:
            if ch == "/" and nxt == "-":
                depth += 1
                i += 2
            elif ch == "-" and nxt == "/":
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
            continue
        if ch == '"':
            in_string = True
            out.append(ch)
            i += 1
        elif ch == "-" and nxt == "-":
            while i < n and source[i] != "\n":
                i += 1
        elif ch == "/" and nxt == "-":
            depth = 1
            i += 2
        else:
            out.append(ch)
            i += 1
    return "".join(out)


def validate_meta(meta: dict[str, Any], slug: str) -> list[str]:
    """Validate meta.yaml contents for a contribution with directory name `slug`."""
    errors: list[str] = []

    if not SLUG_RE.match(slug):
        errors.append(
            f"Directory slug '{slug}' must be UpperCamelCase (3-64 alphanumeric chars, e.g. SoftmaxArgmaxMargin)."
        )

    title = meta.get("title")
    if not isinstance(title, str) or not (5 <= len(title.strip()) <= 120):
        errors.append("'title' must be a string between 5 and 120 characters.")

    edge_type = meta.get("edge_type")
    if edge_type not in VALID_EDGE_TYPES:
        errors.append(f"'edge_type' must be one of {sorted(VALID_EDGE_TYPES)}, got {edge_type!r}.")

    extends = meta.get("extends")
    if not isinstance(extends, list) or len(extends) == 0:
        errors.append("'extends' must be a non-empty list of existing SlopMath.* declaration names.")
    else:
        ext_modules: set[str] = set()
        for item in extends:
            if not isinstance(item, str) or not DECL_RE.match(item):
                errors.append(f"Invalid 'extends' entry {item!r}: must be a fully-qualified SlopMath.* name.")
                continue
            if item.startswith(f"SlopMath.Contrib.{slug}."):
                errors.append(f"'extends' entry {item!r} cannot point to the submission itself.")
            parts = item.split(".")
            ext_modules.add(".".join(parts[:-1]))
        if edge_type == "compose" and len(ext_modules) < 2:
            errors.append("'compose' contributions must extend constants from at least 2 distinct SlopMath modules.")
        if edge_type == "close_target":
            if len(extends) != 1 or not str(extends[0]).startswith("SlopMath.Targets.") or not str(extends[0]).endswith(".target"):
                errors.append("'close_target' must list exactly one 'SlopMath.Targets.<Name>.target' in 'extends'.")

    main_theorems = meta.get("main_theorems")
    if not isinstance(main_theorems, list) or len(main_theorems) == 0:
        errors.append("'main_theorems' must be a non-empty list of SlopMath.Contrib.<Slug>.<name> declarations.")
    else:
        prefix = f"SlopMath.Contrib.{slug}."
        for thm in main_theorems:
            if not isinstance(thm, str) or not thm.startswith(prefix) or "." in thm[len(prefix):]:
                errors.append(
                    f"Invalid 'main_theorems' entry {thm!r}: must be '{prefix}<theorem_name>'."
                )

    if edge_type == "strengthen":
        sub = meta.get("subsumes_theorem")
        prefix = f"SlopMath.Contrib.{slug}."
        if not isinstance(sub, str) or not sub.startswith(prefix):
            errors.append(
                f"'strengthen' contributions must declare 'subsumes_theorem: {prefix}<name>' proving New -> Old."
            )
        if not isinstance(extends, list) or len(extends) != 1:
            errors.append("'strengthen' contributions must specify exactly one target theorem in 'extends'.")

    if not isinstance(meta.get("uses_custom_defs"), bool):
        errors.append("'uses_custom_defs' must be boolean (true or false).")

    if not isinstance(meta.get("computable"), bool):
        errors.append("'computable' must be boolean (true or false).")

    tags = meta.get("tags")
    if not isinstance(tags, list) or not (1 <= len(tags) <= 8):
        errors.append("'tags' must be a list of 1 to 8 lowercase tags.")
    else:
        for t in tags:
            if not isinstance(t, str) or not TAG_RE.match(t):
                errors.append(f"Invalid tag {t!r}: must match ^[a-z0-9][a-z0-9-]{{0,31}}$.")

    summary = meta.get("summary")
    if not isinstance(summary, str):
        errors.append("'summary' must be a concise plain-text string (15-120 words).")
    else:
        words = summary.strip().split()
        if len(words) < 15 or len(words) > 120:
            errors.append(f"'summary' must be 15-120 words (got {len(words)} words). Keep it terse and factual.")
        if URL_RE.search(summary):
            errors.append("'summary' must not contain URLs.")
        if "#" in summary or "```" in summary:
            errors.append("'summary' must be plain text without markdown headings or code fences.")

    return errors


def extract_imports(lean_source: str) -> list[str]:
    """Return all module names imported by a Lean source file."""
    clean = strip_lean_comments(lean_source)
    imports: list[str] = []
    for line in clean.splitlines():
        s = line.strip()
        m = re.match(r"^import\s+([A-Za-z0-9_.]+)\s*$", s)
        if m:
            imports.append(m.group(1))
    return imports


def load_meta(meta_path: Path) -> dict[str, Any]:
    return parse_simple_yaml(meta_path.read_text(encoding="utf-8"))
