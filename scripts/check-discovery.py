"""Run from the repository root with Python 3 and Pandoc. See docs/contributing."""
import argparse
from collections import Counter
from functools import cache
import json
from pathlib import Path
import re
import subprocess
import sys


@cache
def source(path):
    return path.read_text().splitlines()


def check_link(label, fragment, lines):
    """A declaration head must be in the range, even if another proof mentions it."""
    first, last = fragment
    if not 1 <= first <= last <= len(lines):
        return "outside file"
    name = re.escape(label.rsplit(".", 1)[-1])
    pattern = r"\b(?:theorem|lemma|def|structure|instance|class|inductive|abbrev)\s+(?:\w+\.)*"
    if not any(re.search(pattern + name + r"(?![\w.])", s) for s in lines[first-1:last]):
        return f"expected declaration {label}"


def nodes(tree):
    if isinstance(tree, list):
        for child in tree:
            yield from nodes(child)
    elif isinstance(tree, dict):
        yield tree.get("t"), tree.get("c")
        yield from nodes(tree.get("c"))


def parse(text):
    return json.loads(subprocess.check_output(
        ["pandoc", "-f", "gfm+sourcepos", "-t", "json"], input=text, text=True))["blocks"]


def math_kind(kind, data):
    if kind == "Math":
        return data[0]["t"]
    if kind == "CodeBlock" and "math" in data[0][1]:
        return "FencedMath"


def dense(count):
    # Review growth beyond the dense comparison guides in #491. No client limit is known.
    return count >= 800


def check(doc, text, counts):
    # Source positions distinguish bare dollars from GitHub’s protected inline form.
    blocks = parse(text)
    lines = text.splitlines()
    previous_star = None
    for kind, data in nodes(blocks):
        if kind in ("Header", "Table", "Link"):
            counts[kind] += 1
        if kind == "Link":
            _, label, (href, _) = data
            match = re.fullmatch(r"([^:?#]+\.lean)#L(\d+)(?:-L?(\d+))?", href)
            if match and len(label) == 1 and label[0]["t"] == "Code":
                name = label[0]["c"][1]
                loc = (int(match[2]), int(match[3] or match[2]))
                counts["links"] += 1
                issue = check_link(name, loc, source(doc.parent / match[1]))
                if issue:
                    yield f"{href} {issue}"
        elif mode := math_kind(kind, data):
            counts[mode] += 1
            if re.search(r"\\(?:operatorname|[{}]|begin)|\^\*|\|", data[1]):
                counts["inspect"] += 1
            counts["formulas"] += 1
            if re.search(r"\\operatorname(?![a-zA-Z])", data[1]):
                yield f"unsupported macro in {data[1][:70]}"
        elif kind == "Span":
            attrs, children = data
            if len(children) != 1 or children[0]["t"] != "Math":
                continue
            mode, tex = children[0]["c"]
            if mode["t"] == "DisplayMath":
                pos = dict(attrs[2])["data-pos"]
                # Multiline expressions can have several semicolon-separated ranges.
                start = int(pos.split(":")[0])
                end = int(pos.rsplit("-", 1)[1].split(":")[0])
                if ((start > 1 and lines[start-2].strip()) or
                        (end < len(lines) and lines[end].strip())):
                    yield f"line {start} separate display math from prose with blank lines"
                continue
            row, col = map(int, dict(attrs[2])["data-pos"].split("-")[0].split(":"))
            if lines[row-1].startswith("$`", col-1):
                continue
            if r"\{" in tex or r"\}" in tex:
                yield f"line {row} protect literal braces with inline math backticks"
            if tex.endswith("^*"):
                if previous_star and all(s.strip() for s in lines[previous_star-1:row]):
                    yield f"lines {previous_star}–{row} protect adjacent adjoints from emphasis"
                previous_star = row


def controls():
    lines = ["/-- Useful context. -/", "theorem target := by", "  exact other", "theorem other := by"]
    assert check_link("N.other", (3, 3), lines)
    assert not check_link("N.other", (4, 4), lines)
    assert not check_link("N.target", (1, 2), lines)
    assert check_link("Block", (1, 1), ["theorem Block.rank := by"])
    bad = r"""$AA^*$ and $\ker A^*$ and $\{x\}$ and $\operatorname{rank}$

```math
\operatorname{rank}
```"""
    good = r"""$`AA^*`$ and $`\ker A^*`$ and $`\{x\}`$ and $\mathrm{rank}$

Literal `$\operatorname{rank}$` and `$AA^*$ $A^*$`.

```lean
-- $\operatorname{rank}$
```"""
    flags = list(check(Path("bad"), bad, Counter()))
    assert sum("unsupported macro" in flag for flag in flags) == 2
    assert any("braces" in flag for flag in flags)
    assert any("adjoints" in flag for flag in flags)
    counts = Counter()
    assert not list(check(Path("good"), good + "\n\n$$x$$\n\n```math\ny\n```", counts))
    assert (counts["InlineMath"], counts["DisplayMath"], counts["FencedMath"]) == (4, 1, 1)
    joined = "Budget\n$$\np(A)\n$$\nwith a hypothesis"
    assert any("separate display" in p for p in check(Path("bad"), joined, Counter()))
    assert not list(check(Path("code"), "```text\n" + joined + "\n```", Counter()))
    assert dense(1834) and dense(800) and not dense(732)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--inventory", action="store_true", help="list counts per tracked Markdown file")
    args = parser.parse_args()
    controls()
    fields = "formulas InlineMath DisplayMath FencedMath bytes Link Header Table inspect".split()
    if args.inventory:
        print(*fields, "path")
    totals = Counter()
    for file in subprocess.check_output(["git", "ls-files", "*.md"], text=True).splitlines():
        totals["files"] += 1
        text = Path(file).read_text()
        counts = Counter(bytes=len(text.encode()))
        for problem in check(Path(file), text, counts):
            totals["flags"] += 1
            print(file, problem)
        if args.inventory:
            print(*(counts[key] for key in fields), file)
        if dense(counts["formulas"]):
            print(file, counts["formulas"], "formulas, review full GitHub Preview", file=sys.stderr)
        totals.update(counts)
    print(dict(totals))
    sys.exit(bool(totals["flags"]))
