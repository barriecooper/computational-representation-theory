"""Join statement questions to doc-gen4 declarations without guessing from namespaces."""
from html import escape
from pathlib import Path
import re


def add_owner(owners, module, info, expected):
    name = info["name"]
    page = module.replace(".", "/") + ".html"
    if module not in expected or info["docLink"] != f"./{page}#{name}":
        raise ValueError(f"Unexpected defining page for {name}")
    if name in owners:
        raise ValueError(f"Ambiguous owner for {name}")
    owners[name] = module


def questions(index, entries, library, expected):
    """Read the marked list in the existing question index. Keep partial builds partial."""
    _, tail = index.read_text().split("<!-- import-questions -->\n")
    block, _ = tail.split("\n<!-- end-import-questions -->")
    result = {}
    for row in block.split("\n"):
        match = re.fullmatch(
            r"- \[([^]]+)\]\(([\w-]+\.md)#([\w-]+)\) (.+) "
            r"\[`([\w.]+)`\]\(\.\./(CRT/[\w/]+)\.lean#L(\d+)-L(\d+)\)", row)
        if not match:
            raise ValueError(f"Broken import question: {row}")
        question, guide, anchor, hints, label, source, start, end = match.groups()
        path = index.parent / guide
        headings = re.findall(r"^#+ (.+)$", path.read_text(), re.M)
        if sum(h.lower().replace(" ", "-") == anchor for h in headings) != 1:
            raise ValueError(f"Missing or ambiguous question destination: {guide}#{anchor}")
        module = source.replace("/", ".")
        if module not in library:
            raise ValueError(f"Unknown question module: {module}")
        if module not in expected:
            continue
        candidates = [name for name, info in entries.items()
                      if info["docLink"] == f"./{source}.html#{name}"
                      and info["line"] == int(start) and name.endswith("." + label)]
        if len(candidates) != 1 or candidates[0] in result or int(end) < int(start):
            raise ValueError(f"Expected one declaration for {row}")
        result[candidates[0]] = (question, hints, f"{path}#{anchor}")
    return result


def moved_links(entries, root):
    """Keep bookmarks usable without scripting or duplicating a declaration."""
    links = []
    for suffix in ("first_use", "volume"):
        name = "Incidence.RootedPorts.Replay." + suffix
        link = entries[name]["docLink"]
        if link != f"./CRT/Execution/Observers/ReplayBounds.html#{name}":
            raise ValueError(f"Unexpected destination for {name}")
        links.append(f'<p id="{name}">Moved to <a href="{root}{escape(link)}">'
                     f'ReplayBounds · {name}</a></p>')
    return "".join(links)
