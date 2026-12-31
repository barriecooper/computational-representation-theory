"""Replay the #492 split against the original guide. Run in a checkout with history."""
from collections import Counter
from pathlib import Path
import re
import runpy
import subprocess

discovery = runpy.run_path(str(Path(__file__).with_name("check-discovery.py")))
directory = Path("docs/mathematics/incidence")
entry = directory / "probe-reconstruction.md"
base = "fe44e2b94efa65e8e2291a2010d3eba9ed34f4fc"
chapters = ("probe-recovery.md", "observer-sharing.md", "monitor-coupling.md",
            "near-silent-directions.md")


def inventory(text):
    anchors, links, math = [], [], []
    for kind, data in discovery["nodes"](discovery["parse"](text)):
        if kind == "Header":
            anchors.append(data[1][0])
        elif kind in ("RawInline", "RawBlock"):
            anchors.extend(re.findall(r'<a (?:id|name)="([^"]+)"', data[1]))
        elif kind == "Link":
            links.append(data[2][0])
        elif mode := discovery["math_kind"](kind, data):
            math.append((mode, data[1]))
    return anchors, links, math


def legacy(anchors, links, owners):
    counts = Counter(anchors)
    return all(counts[key] == 1 and f"{file}#{key}" in links for key, file in owners.items())


def controls():
    ids, links, math = inventory('## Test\n\n## Test\n\n<a name="old"></a>[Next](a.md#old) $x$ $y$')
    assert ids == ["test", "test-1", "old"]
    assert legacy(ids, links, {"old": "a.md"})
    assert not legacy(ids, links, {"old": "b.md"})
    assert not legacy(ids[:-1], links, {"old": "a.md"})
    assert not legacy(ids + ["old"], links, {"old": "a.md"})
    assert math == inventory("$x$ $y$")[2]
    assert math != inventory("$x$")[2] and math != inventory("$y$ $x$")[2]


def compare(original):
    old_ids, old_links, old_math = inventory(original)
    page = entry.read_text()
    ids, links, math = inventory(page)
    assert page.startswith(original.split("## ", 1)[0]) and ids[0] == old_ids[0]
    owners, bodies = {}, []
    for name in chapters:
        text = (directory / name).read_text()
        keys, _, expressions = inventory(text)
        for key in keys[1:]:
            assert key not in owners, f"ambiguous section {key}"
            owners[key] = name
        print(name, len(keys) - 1, "sections,", len(expressions), "formulas")
        math.extend(expressions)
        bodies.append(text[text.index("## "):].rstrip())
    assert list(owners) == old_ids[1:], "section order or ID changed"
    assert legacy(ids, links, owners), "missing, duplicate or misdirected old fragment"
    assert math == old_math, "missing, changed or displaced formula"
    assert math[1708][1] == "p+q" and math[-1][1] == r"\mathfrak{sl}_3"

    # Rebuild the expected body from the pin, allowing only cross-file link routing.
    def route(match):
        target = owners[match[1]]
        return "](" + (target if target != owner else "") + "#" + match[1] + ")"

    sections = iter(old_ids[1:])
    pieces = []
    for line in original[original.index("## "):].splitlines(keepends=True):
        if line.startswith("#"):
            owner = owners[next(sections)]
        pieces.append(re.sub(r"\]\(#([\w-]+)\)", route, line))
    assert "".join(pieces).rstrip() == "\n\n".join(bodies), "body or link changed"
    print(base, len(old_ids), "original anchors,", len(old_links), "original links,",
          len(math), "ordered formulas and complete source matched")


if __name__ == "__main__":
    controls()
    compare(subprocess.check_output(["git", "show", f"{base}:{entry}"], text=True))
