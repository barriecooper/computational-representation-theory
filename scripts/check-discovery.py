"""Run from the repository root with Python 3 and Pandoc. See docs/contributing."""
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


def check(doc, text, counts):
    # Source positions distinguish bare dollars from GitHub’s protected inline form.
    blocks = json.loads(subprocess.check_output(
        ["pandoc", "-f", "gfm+sourcepos", "-t", "json"], input=text, text=True))["blocks"]
    lines = text.splitlines()
    previous_star = None
    for kind, data in nodes(blocks):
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
        elif kind == "Math" or (kind == "CodeBlock" and "math" in data[0][1]):
            counts["formulas"] += 1
            if re.search(r"\\operatorname(?![a-zA-Z])", data[1]):
                yield f"unsupported macro in {data[1][:70]}"
        elif kind == "Span":
            attrs, children = data
            if len(children) != 1 or children[0]["t"] != "Math":
                continue
            mode, tex = children[0]["c"]
            if mode["t"] != "InlineMath":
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
    assert not list(check(Path("good"), good, Counter()))


if __name__ == "__main__":
    controls()
    totals = Counter()
    for file in subprocess.check_output(["git", "ls-files", "*.md"], text=True).splitlines():
        totals["files"] += 1
        for problem in check(Path(file), Path(file).read_text(), totals):
            totals["flags"] += 1
            print(file, problem)
    print(dict(totals))
    sys.exit(bool(totals["flags"]))
