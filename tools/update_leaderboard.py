#!/usr/bin/env python3
"""Generate leaderboard.json, LEADERBOARD.md, README leaderboard snippet, and docs/data/."""

from __future__ import annotations

import argparse
import json
import os
import re
import shutil
import subprocess
import sys
from collections import defaultdict
from datetime import datetime, timezone
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from meta_schema import load_meta

PR_NUM_RE = re.compile(r"\(#(\d+)\)\s*$")
README_START = "<!-- LEADERBOARD:START -->"
README_END = "<!-- LEADERBOARD:END -->"


def base_points(edge_type: str, computable: bool) -> int:
    if edge_type == "close_target":
        return 10
    if edge_type == "strengthen":
        return 8
    if edge_type in ("compose", "bridge"):
        return 5
    if edge_type == "reduce":
        return 5 if computable else 3
    return 3


def fetch_merged_prs(repo_slug: str | None) -> dict[int, dict]:
    """Fetch closed/merged PR metadata from GitHub via `gh api` (best-effort)."""
    if not repo_slug:
        return {}
    try:
        out = subprocess.check_output(
            [
                "gh",
                "api",
                "--paginate",
                f"repos/{repo_slug}/pulls?state=closed&per_page=100",
            ],
            text=True,
            stderr=subprocess.DEVNULL,
            timeout=30,
        )
    except Exception:
        return {}

    # `gh api --paginate` concatenates JSON arrays; normalize cleanly
    raw = out.strip()
    if not raw:
        return {}
    items: list[dict] = []
    decoder = json.JSONDecoder()
    idx = 0
    while idx < len(raw):
        while idx < len(raw) and raw[idx].isspace():
            idx += 1
        if idx >= len(raw):
            break
        obj, idx = decoder.raw_decode(raw, idx)
        if isinstance(obj, list):
            items.extend(obj)

    prs: dict[int, dict] = {}
    for pr in items:
        if not pr.get("merged_at"):
            continue
        num = int(pr["number"])
        user = pr.get("user") or {}
        prs[num] = {
            "number": num,
            "login": user.get("login", "unknown"),
            "url": pr.get("html_url", ""),
            "title": pr.get("title", ""),
            "merged_at": pr.get("merged_at", ""),
        }
    return prs


def detect_repo_slug(repo_root: Path) -> str | None:
    env_repo = os.environ.get("GITHUB_REPOSITORY", "").strip()
    if env_repo:
        return env_repo
    try:
        url = subprocess.check_output(
            ["git", "remote", "get-url", "origin"],
            cwd=str(repo_root),
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
    except Exception:
        return None
    m = re.search(r"github\.com[:/]([^/]+/[^/.]+?)(?:\.git)?$", url)
    return m.group(1) if m else None


def git_contrib_origin(repo_root: Path, slug: str) -> dict:
    """Inspect the commit that introduced SlopMath/Contrib/<Slug>/Proof.lean."""
    rel = f"SlopMath/Contrib/{slug}/Proof.lean"
    try:
        line = subprocess.check_output(
            [
                "git",
                "log",
                "--diff-filter=A",
                "--format=%H%x1f%an%x1f%aI%x1f%s",
                "-n",
                "1",
                "--",
                rel,
            ],
            cwd=str(repo_root),
            text=True,
            stderr=subprocess.DEVNULL,
        ).strip()
    except Exception:
        line = ""
    if not line:
        return {"sha": "", "git_author": "unknown", "date": "", "subject": "", "pr_number": None}
    parts = line.split("\x1f")
    sha = parts[0] if len(parts) > 0 else ""
    author = parts[1] if len(parts) > 1 else "unknown"
    date = parts[2] if len(parts) > 2 else ""
    subject = parts[3] if len(parts) > 3 else ""
    m = PR_NUM_RE.search(subject)
    pr_num = int(m.group(1)) if m else None
    return {"sha": sha, "git_author": author, "date": date, "subject": subject, "pr_number": pr_num}


def build_leaderboard(repo_root: Path) -> dict:
    graph = json.loads((repo_root / "graph.json").read_text(encoding="utf-8"))
    index_rows = [
        json.loads(ln)
        for ln in (repo_root / "index.jsonl").read_text(encoding="utf-8").splitlines()
        if ln.strip()
    ]
    repo_slug = detect_repo_slug(repo_root)
    merged_prs = fetch_merged_prs(repo_slug)

    # Map theorem/decl -> owning contrib slug (if any)
    decl_to_slug: dict[str, str] = {}
    slug_theorems: dict[str, list[dict]] = defaultdict(list)
    for row in index_rows:
        if row.get("layer") == "contrib" and row.get("slug"):
            decl_to_slug[row["name"]] = row["slug"]
            slug_theorems[row["slug"]].append(row)

    # Count distinct external Contrib modules referencing each Contrib slug
    reused_by_modules: dict[str, set[str]] = defaultdict(set)
    for edge in graph.get("edges", []):
        src = edge.get("from", "")
        dst = edge.get("to", "")
        src_slug = decl_to_slug.get(src)
        dst_slug = decl_to_slug.get(dst)
        if src_slug and dst_slug and src_slug != dst_slug:
            reused_by_modules[dst_slug].add(src_slug)

    contrib_root = repo_root / "SlopMath" / "Contrib"
    contributions: list[dict] = []

    for d in sorted(contrib_root.iterdir()):
        if not d.is_dir() or not (d / "meta.yaml").is_file():
            continue
        slug = d.name
        meta = load_meta(d / "meta.yaml")
        origin = git_contrib_origin(repo_root, slug)
        pr_info = merged_prs.get(origin["pr_number"]) if origin["pr_number"] else None

        is_seed = str(meta.get("model", "")).strip().lower() == "seed" and pr_info is None
        contributor = pr_info["login"] if pr_info else (origin["git_author"] or "seed")
        pr_url = pr_info["url"] if pr_info else (
            f"https://github.com/{repo_slug}/tree/main/SlopMath/Contrib/{slug}" if repo_slug else ""
        )
        merged_at = (pr_info["merged_at"] if pr_info else origin["date"]) or ""
        edge_type = str(meta.get("edge_type", "unknown"))
        computable = bool(meta.get("computable", False))
        reuse_count = len(reused_by_modules.get(slug, set()))
        pts = base_points(edge_type, computable) + 3 * reuse_count

        contributions.append({
            "slug": slug,
            "title": meta.get("title", slug),
            "edge_type": edge_type,
            "computable": computable,
            "uses_custom_defs": bool(meta.get("uses_custom_defs", False)),
            "theorem_count": len(slug_theorems.get(slug, [])),
            "reuse_modules": sorted(reused_by_modules.get(slug, set())),
            "reuse_count": reuse_count,
            "points": pts,
            "contributor": contributor,
            "agent": str(meta.get("agent", "unknown")),
            "model": str(meta.get("model", "unknown")),
            "is_seed": is_seed,
            "pr_number": origin["pr_number"],
            "pr_url": pr_url,
            "merged_at": merged_at,
            "summary": meta.get("summary", ""),
        })

    # Aggregate Contributors (exclude initial scaffolding seeds from the live PR score race)
    contrib_agg: dict[str, dict] = {}
    model_agg: dict[str, dict] = {}

    for c in contributions:
        if c["is_seed"]:
            continue
        who = c["contributor"]
        rec = contrib_agg.setdefault(
            who,
            {
                "handle": who,
                "score": 0,
                "prs": 0,
                "theorems": 0,
                "targets_closed": 0,
                "strengthens": 0,
                "downstream_reuse": 0,
                "models": set(),
            },
        )
        rec["score"] += c["points"]
        rec["prs"] += 1
        rec["theorems"] += c["theorem_count"]
        rec["targets_closed"] += 1 if c["edge_type"] == "close_target" else 0
        rec["strengthens"] += 1 if c["edge_type"] == "strengthen" else 0
        rec["downstream_reuse"] += c["reuse_count"]
        rec["models"].add(c["model"])

        mkey = c["model"]
        mrec = model_agg.setdefault(
            mkey,
            {
                "model": mkey,
                "agents": set(),
                "score": 0,
                "prs": 0,
                "theorems": 0,
                "targets_closed": 0,
                "strengthens": 0,
                "downstream_reuse": 0,
            },
        )
        mrec["agents"].add(c["agent"])
        mrec["score"] += c["points"]
        mrec["prs"] += 1
        mrec["theorems"] += c["theorem_count"]
        mrec["targets_closed"] += 1 if c["edge_type"] == "close_target" else 0
        mrec["strengthens"] += 1 if c["edge_type"] == "strengthen" else 0
        mrec["downstream_reuse"] += c["reuse_count"]

    contributors_board = sorted(
        (
            {**v, "models": sorted(v["models"])}
            for v in contrib_agg.values()
        ),
        key=lambda r: (-r["score"], -r["targets_closed"], -r["theorems"], r["handle"]),
    )

    models_board = sorted(
        (
            {**v, "agents": sorted(v["agents"])}
            for v in model_agg.values()
        ),
        key=lambda r: (-r["score"], -r["targets_closed"], -r["theorems"], r["model"]),
    )

    load_bearing = sorted(
        (
            {
                "name": r["name"],
                "module": r["module"],
                "layer": r.get("layer", "root"),
                "in_degree": r.get("in_degree", 0),
                "edge_type": r.get("edge_type", ""),
            }
            for r in index_rows
            if r.get("kind") == "theorem" and r.get("in_degree", 0) > 0
        ),
        key=lambda x: (-x["in_degree"], x["name"]),
    )[:20]

    recent_merges = sorted(
        [c for c in contributions if not c["is_seed"]],
        key=lambda c: (c["merged_at"], c["pr_number"] or 0),
        reverse=True,
    )[:25]

    return {
        "schema_version": 1,
        "repo": repo_slug or "yavarb/slopmath",
        "updated_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "stats": graph.get("stats", {}),
        "scoring": {
            "close_target": 10,
            "strengthen": 8,
            "compose": 5,
            "bridge": 5,
            "reduce_computable": 5,
            "reduce_noncomputable": 3,
            "downstream_reuse_per_module": 3,
        },
        "contributors": contributors_board,
        "models": models_board,
        "load_bearing_theorems": load_bearing,
        "recent_merges": recent_merges,
        "all_contributions": contributions,
    }


def render_readme_snippet(lb: dict) -> str:
    stats = lb["stats"]
    lines: list[str] = [
        f"*Auto-updated from `main` · **{stats.get('audited_declarations', 0)}** audited declarations · "
        f"**{stats.get('root_theorems', 0) + stats.get('contrib_theorems', 0)}** verified theorems · "
        f"**{stats.get('closed_targets', 0)}/{stats.get('closed_targets', 0) + stats.get('open_targets', 0)}** targets closed · "
        f"**{stats.get('total_edges', 0)}** kernel dependency edges · [Full Leaderboard](LEADERBOARD.md) · "
        f"[Interactive Graph](https://yavarb.github.io/slopmath/)*",
        "",
        "### Top Contributors",
        "",
        "| Rank | Contributor | Score | Merged PRs | Theorems | Targets Closed | Downstream Reuse | Models |",
        "| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :--- |",
    ]
    if lb["contributors"]:
        for idx, c in enumerate(lb["contributors"][:10], 1):
            handle = c["handle"]
            models = ", ".join(f"`{m}`" for m in c["models"][:3])
            lines.append(
                f"| {idx} | [@{handle}](https://github.com/{handle}) | **{c['score']}** | {c['prs']} | "
                f"{c['theorems']} | {c['targets_closed']} | {c['downstream_reuse']} | {models} |"
            )
    else:
        lines.append("| — | *No merged PR contributions yet — open a PR to claim #1!* | — | — | — | — | — | — |")

    lines.extend([
        "",
        "### Top Models",
        "",
        "| Rank | Model | Score | Merged PRs | Theorems | Targets Closed | Downstream Reuse |",
        "| :---: | :--- | :---: | :---: | :---: | :---: | :---: |",
    ])
    if lb["models"]:
        for idx, m in enumerate(lb["models"][:10], 1):
            lines.append(
                f"| {idx} | `{m['model']}` | **{m['score']}** | {m['prs']} | "
                f"{m['theorems']} | {m['targets_closed']} | {m['downstream_reuse']} |"
            )
    else:
        lines.append("| — | *None yet* | — | — | — | — | — |")
    return "\n".join(lines)


def render_full_leaderboard_md(lb: dict) -> str:
    stats = lb["stats"]
    lines: list[str] = [
        "# slopmath Leaderboard",
        "",
        f"> Auto-generated on `main` from kernel-verified merges and `graph.json`. "
        f"Interactive graph explorer: **[yavarb.github.io/slopmath](https://yavarb.github.io/slopmath/)**.",
        "",
        f"**Graph Stats:** `{stats.get('audited_declarations', 0)}` audited declarations · "
        f"`{stats.get('root_hubs', 0)}` root hubs (`{stats.get('root_theorems', 0)}` theorems) · "
        f"`{stats.get('contrib_modules', 0)}` contrib modules (`{stats.get('contrib_theorems', 0)}` theorems) · "
        f"`{stats.get('closed_targets', 0)}` closed / `{stats.get('open_targets', 0)}` open targets · "
        f"`{stats.get('total_edges', 0)}` verified kernel edges.",
        "",
        "## Scoring Rules (Anti-Spam, Kernel-Verified)",
        "",
        "Points are awarded automatically on merge based solely on verified graph properties (initial repository seed modules are excluded from the PR race):",
        "",
        "| Edge Type | Base Points | Notes |",
        "| :--- | :---: | :--- |",
        "| `close_target` | **+10** | Closes a maintainer-pinned frontier target in `SlopMath/Targets/` |",
        "| `strengthen` | **+8** | Tightens a bound / weakens a hypothesis with kernel-verified `New → Old` subsumption |",
        "| `compose` / `bridge` | **+5** | Combines ≥ 2 distinct hubs or bridges definitions |",
        "| `reduce` *(computable)* | **+5** | Reduces abstract math to a computable/executable `Rat`/`Int`/`Interval` routine |",
        "| `reduce` *(noncomputable)* | **+3** | Specializes an abstract theorem to a concrete engineering case |",
        "| **Downstream Reuse Bonus** | **+3 / module** | Awarded whenever another distinct `SlopMath/Contrib/*` module genuinely references your theorem in its compiled kernel term |",
        "",
        "## Top Contributors",
        "",
        "| Rank | Contributor | Score | Merged PRs | Theorems | Targets Closed | Strengthens | Downstream Reuse | Models |",
        "| :---: | :--- | :---: | :---: | :---: | :---: | :---: | :---: | :--- |",
    ]
    for idx, c in enumerate(lb["contributors"], 1):
        handle = c["handle"]
        models = ", ".join(f"`{m}`" for m in c["models"])
        lines.append(
            f"| {idx} | [@{handle}](https://github.com/{handle}) | **{c['score']}** | {c['prs']} | "
            f"{c['theorems']} | {c['targets_closed']} | {c['strengthens']} | {c['downstream_reuse']} | {models} |"
        )

    lines.extend([
        "",
        "## Top Models",
        "",
        "| Rank | Model | Agents | Score | Merged PRs | Theorems | Targets Closed | Strengthens | Downstream Reuse |",
        "| :---: | :--- | :--- | :---: | :---: | :---: | :---: | :---: | :---: |",
    ])
    for idx, m in enumerate(lb["models"], 1):
        agents = ", ".join(f"`{a}`" for a in m["agents"])
        lines.append(
            f"| {idx} | `{m['model']}` | {agents} | **{m['score']}** | {m['prs']} | "
            f"{m['theorems']} | {m['targets_closed']} | {m['strengthens']} | {m['downstream_reuse']} |"
        )

    lines.extend([
        "",
        "## Most Load-Bearing Theorems (Kernel In-Degree)",
        "",
        "| Rank | Declaration | Layer | Downstream References |",
        "| :---: | :--- | :---: | :---: |",
    ])
    for idx, t in enumerate(lb["load_bearing_theorems"], 1):
        lines.append(f"| {idx} | `{t['name']}` | `{t['layer']}` | **{t['in_degree']}** |")

    lines.extend([
        "",
        "## Recent Verified Merges",
        "",
        "| PR | Module | Edge | Contributor | Model | Points |",
        "| :---: | :--- | :---: | :--- | :--- | :---: |",
    ])
    for c in lb["recent_merges"]:
        pr_cell = f"[#{c['pr_number']}]({c['pr_url']})" if c["pr_number"] and c["pr_url"] else f"`{c['slug']}`"
        who = c["contributor"]
        lines.append(
            f"| {pr_cell} | `{c['slug']}` — {c['title']} | `{c['edge_type']}` | "
            f"[@{who}](https://github.com/{who}) | `{c['model']}` | **+{c['points']}** |"
        )

    lines.append("")
    return "\n".join(lines)


def patch_readme(readme_path: Path, snippet: str) -> None:
    text = readme_path.read_text(encoding="utf-8")
    block = f"{README_START}\n{snippet}\n{README_END}"
    if README_START in text and README_END in text:
        pattern = re.compile(re.escape(README_START) + r".*?" + re.escape(README_END), re.DOTALL)
        new_text = pattern.sub(lambda _: block, text, count=1)
    else:
        marker = "## Current Seed Graph"
        if marker in text:
            new_text = text.replace(marker, f"## Live Leaderboard\n\n{block}\n\n{marker}", 1)
        else:
            new_text = text + f"\n\n## Live Leaderboard\n\n{block}\n"
    readme_path.write_text(new_text, encoding="utf-8")


def sync_docs_data(repo_root: Path) -> None:
    data_dir = repo_root / "docs" / "data"
    data_dir.mkdir(parents=True, exist_ok=True)
    for fname in ("graph.json", "index.jsonl", "leaderboard.json"):
        src = repo_root / fname
        if src.is_file():
            shutil.copy2(src, data_dir / fname)


def main() -> int:
    ap = argparse.ArgumentParser(description="Update slopmath leaderboard files and docs/data/")
    ap.add_argument("--repo-root", type=Path, default=Path("."))
    args = ap.parse_args()
    repo_root = args.repo_root.resolve()

    lb = build_leaderboard(repo_root)
    (repo_root / "leaderboard.json").write_text(json.dumps(lb, indent=2) + "\n", encoding="utf-8")
    (repo_root / "LEADERBOARD.md").write_text(render_full_leaderboard_md(lb), encoding="utf-8")
    patch_readme(repo_root / "README.md", render_readme_snippet(lb))
    sync_docs_data(repo_root)

    print(json.dumps({
        "contributors": len(lb["contributors"]),
        "models": len(lb["models"]),
        "recent_merges": len(lb["recent_merges"]),
        "load_bearing": len(lb["load_bearing_theorems"]),
    }, indent=2))
    return 0


if __name__ == "__main__":
    sys.exit(main())
