"""Check doc-gen4 output and link the authored journey to generated declarations."""
from html import escape, unescape
import json
import posixpath
from pathlib import Path
import re
import subprocess
import sys
import shutil

from reference_imports import add_owner, moved_links, questions

out = Path(sys.argv[1])
revision, mode = sys.argv[2:]
site = out / "doc"
repo = f"https://github.com/barriecooper/computational-representation-theory/blob/{revision}/"
library = set((out / "library").read_text().splitlines())
expected = set((out / "modules").read_text().splitlines())
modules = {}
entries = {}
owners = {}
signatures = {}
for file in sorted((out / "doc-data").glob("declaration-data-*.bmp")):
    data = json.loads(file.read_text())
    module = data["name"]
    path = module.replace(".", "/")
    html = (site / (path + ".html")).read_text()
    anchors = {unescape(i) for i in re.findall(r' id="([^"]+)"', html)}
    source = "lean/" + path + ".lean"
    lines = len(Path(source).read_text().splitlines())
    modules[module] = len(data["declarations"])
    for declaration in data["declarations"]:
        info = declaration["info"]
        name = info["name"]
        link = info["sourceLink"]
        if link.split("#")[0] != repo + source or not 1 <= info["line"] <= lines:
            raise ValueError(f"Unexpected source for {name}: {link}")
        if info["docLink"] != f"./{path}.html#{name}" or name not in anchors:
            raise ValueError(f"Missing anchor for {name}")
        add_owner(owners, module, info, expected)
        entries[name] = info
        signatures[name] = unescape(re.sub("<[^>]+>", "", declaration["header"]))
if set(modules) != expected or not expected <= library:
    raise ValueError(f"Module mismatch: {set(modules) ^ expected}, outside CRT: {expected - library}")
stock = json.loads((site / "declarations/declaration-data.bmp").read_text())["declarations"]
if set(stock) != set(entries):
    raise ValueError(f"Search index mismatch: {set(stock) ^ set(entries)}")
for name, item in stock.items():
    if item["docLink"] != entries[name]["docLink"]:
        raise ValueError(f"Name search disagrees on owner of {name}")
guides = questions(Path("lean/statements/README.md"), entries, library, expected)
inventory = {"revision": revision, "generated": modules, "omitted": sorted(library - expected)}

coverage = f"{len(modules)} of {len(library)} CRT modules · {len(entries)} indexed declarations"
print(coverage, flush=True)

# The stock template loads remote MathJax and a polyfill. Stay local.
style = site / "style.css"
css = re.sub(r"^@import .*https:.*$", "", style.read_text(), flags=re.M)
style.write_text("/* Adapted for CRT: local assets and narrow displays */\n" + css + Path("Explorations/mobile.css").read_text())
# Keep stock name lookup but use our own input scheduler.
script = site / "search.js"
js = script.read_text()
start = js.index("// https://www.joshwcomeau.com/")
end = js.index("// The debounce delay", start)
script.write_text(js[:start] + """// CRT adaptation for local search
function debounce(run, delay) {
  let sequence = 0;
  return event => {
    const current = ++sequence;
    setTimeout(() => { if (current === sequence) run(event); }, delay);
  };
}
""" + js[end:])
shutil.copyfile("LICENSE", site / "LICENSE.txt")
(site / "NOTICE.txt").write_text(Path("NOTICE").read_text() + """
Reference generated with https://github.com/leanprover/doc-gen4
b3ed25bf7905565f793c47f2a13737d742d96f14 (Apache 2.0).
CRT adapts the HTML, asset loading, search scheduler and responsive styles.
Copyright (c) 2021, 2022 Henrik Böving. All rights reserved.
Copyright (c) 2021 Wojciech Nawrocki. All rights reserved.
Copyright (c) 2023 Jeremy Salwen. All rights reserved.
Copyright (c) 2025 Anne Baanen. All rights reserved.
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
""")

# Guide, representative module and optional calculation. Fail on route drift.
routes = [
    ("Can a loop be solved?", "incidence/feedback", "Delayed", "Feedback"),
    ("Which events still count?", "execution/event-observer-laws", "EventObserver", "Sharing"),
    ("How much does a cycle cost to repair?", "incidence/folding-and-sections", "CycleHarmonic", "Cycle"),
    ("Can two paths cancel?", "incidence/diamond-column-homology", "PathAlgebra", "Diamond"),
    ("What fixes the number of copies?", "incidence/summands", "Multiplicity", None),
    ("When is restricted Yoneda faithful?", "incidence/probe-reconstruction", "Probes", None),
    ("What do probes reconstruct?", "incidence/probe-reconstruction", "Reconstruction", None),
    ("Which substitutions preserve order?", "incidence/port-rows", "PortAction", None),
    ("When does sign rank collapse?", "incidence/affine-tables", "AffineSigns", None),
    ("Which directions survive restriction?", "incidence/relative-hodge", "RelativeHodge", None),
    ("Do ties fix the price?", "incidence/repair-budget", "GainPremium", None),
    ("Does a limit give an exact program?", "incidence/escape-loci", "ProjectivePrograms", None),
    ("Can the visible rows recover hidden bits?", "boolean-sat/affine-boundary-summaries", "Witness", None),
    ("What does erasing an observer preserve?", "execution/native-post/README", "ChargedReduction", None),
    ("How do we restore an auxiliary block?", "transformations/presentation-contraction-composition", "PresentationContraction", None),
]
paths = []
related = {}
groups = {}
for name, (question, hints, guide, group) in guides.items():
    item = entries[name]
    filename = item["docLink"][2:].partition("#")[0]
    reading = f'<a href="{repo}{guide}">{escape(question)}</a>'
    related.setdefault(filename, []).append(reading)
    groups.setdefault(group, []).append(f'<li>{reading} {escape(hints)}<br>'
                 f'<a href="{escape(item["docLink"])}">{escape(name)}</a> · '
                 f'<code>import {escape(owners[name])}</code></li>')

for question, guide, short, chapter in routes:
    guide_file = f"docs/mathematics/{guide}.md"
    if not Path(guide_file).is_file():
        raise FileNotFoundError(guide_file)
    candidates = [m for m in library if m.endswith("." + short)]
    if len(candidates) != 1:
        raise ValueError(candidates)
    module, = candidates
    if module not in expected:
        continue
    filename = module.replace(".", "/") + ".html"
    reading = f'<a href="{repo}{guide_file}">Guide</a>'
    if chapter:
        reading += f' · <a href="{{root}}{chapter}.html">{chapter}</a>'
    related.setdefault(filename, []).append(reading)
    paths.append(f'<li>{question}<br>{reading.format(root="")} · <a href="{filename}">{short}</a></li>')
edit = f'<a href="{repo}Explorations/README.md#edit-one-calculation">Edit locally</a>'
pages = ["Sharing"] if mode == "sharing" else ["Feedback", "Sharing", "Cycle", "Diamond"]
for chapter in pages:
    for path in re.findall(r"\(../lean/(CRT/[^)]+)\.lean\)", Path(f"Explorations/{chapter}.md").read_text()):
        link = f'<a href="{{root}}{chapter}.html">{chapter}</a>'
        links = related.setdefault(path + ".html", [])
        if not any(link in row for row in links):
            links.append(link)
omissions = set()
html_files = {p.relative_to(site).as_posix() for p in site.rglob("*.html")}


# The chapters are written after the stock pages. The final crawl checks both.
available = html_files | {chapter + ".html" for chapter in pages}


def check_target(match, directory):
    target = match[1]
    relative = target.split("#")[0]
    if not relative.endswith(".html") or ":" in relative:
        return match[0]
    path = posixpath.normpath(posixpath.join(directory, relative))
    if path in available:
        return match[0]
    omissions.add(path)
    return 'title="Outside this build" aria-disabled="true"'


for filename in sorted(html_files):
    file = site / filename
    directory = posixpath.dirname(filename)
    text = re.sub(r'<script[^>]*src="https?://[^"]+"[^>]*></script>', '', file.read_text())
    root = "../" * len(file.relative_to(site).parent.parts)
    back = f'<a href="{root}index.html">CRT · {revision[:8]}</a>'
    text = text.replace("<span>Documentation</span>", back)
    text = text.replace('name="q"', 'aria-label="Search declarations" name="q"')
    text = text.replace("<body>", '<body id="top"><!-- CRT navigation and local assets -->')
    if filename.startswith("CRT"):
        links = " · ".join(related.get(filename, [])).format(root=root)
        text = text.replace("<main>", f'<main><p class="route">{links} {edit} · Dependency pages omitted</p>')
    if filename == "CRT/Examples/Representations/Unfolding/ReplayFrontier.html":
        text = text.replace("</main>", moved_links(entries, root) + "</main>")
    file.write_text(re.sub(r'href="([^"]+)"', lambda m: check_target(m, directory), text))
if mode == "full" and any(p.startswith("CRT/") for p in omissions):
    raise ValueError("Missing internal CRT pages in full build")
inventory["omittedPageTargets"] = sorted(omissions)
print(f"{len(omissions)} distinct unavailable page targets disabled")
(site / "inventory.json").write_text(json.dumps(inventory, indent=2))

nav = " · ".join(f'<a href="{p}.html">{p}</a>' for p in pages)


def write_page(name, article):
    flag = mode == "full" and name in {"index", "Sensors"}
    styles = '<link rel="stylesheet" href="sensors.css">' if flag else ""
    if name in pages:
        styles = '<link rel="stylesheet" href="investigate.css"><script defer src="investigate.js"></script>'
    title = "When would you pay for less information?" if name == "Sensors" else name
    menu = f'<a href="index.html">CRT reference</a> · {nav} · {edit}'
    if name in pages:
        menu = f'<a href="index.html">CRT reference</a><a href="index.html#query">Search</a>{nav}'
    if flag:
        menu = ('<a class="brand" href="index.html">Computational representation theory</a>'
                '<a href="index.html#query">Search</a><a href="index.html#chapters">Chapters</a>')
    (site / (name + ".html")).write_text(f"""<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{title} · CRT reference</title>
<style>
body{{font:1.12rem/1.62 system-ui;color:#182f40;margin:auto;max-width:44rem;padding:2rem 5%;overflow-wrap:anywhere}}
nav,footer{{font-size:.94rem;border-block:1px solid #ccd9dc;padding-block:1rem}}
h1,h2{{line-height:1.18;margin-top:1.4em}} h1{{font-family:Georgia,serif;font-size:2.4rem}}
a{{color:#00695e;text-underline-offset:.16em}} a:focus-visible{{outline:3px solid #df8522}}
table{{display:block;overflow:auto;border-collapse:collapse}} td,th{{padding:.45em;border-bottom:1px solid #ccd9dc}}
input{{font:inherit;width:100%;padding:.5em;box-sizing:border-box}} code{{background:#edf4f3}}
summary{{cursor:pointer;font-weight:bold;padding:.6rem 0;color:#215452}}
details{{border-top:1px solid #ccd9dc}} details code{{user-select:all}}
.lookup{{background:#edf4f3;padding:1rem}} #hits small,#hits code{{display:block}} #hits code{{user-select:all;overflow-wrap:anywhere}} li{{margin-bottom:1em}}
button{{font:inherit;padding:.3rem 1rem}} :focus-visible{{outline:3px solid #a84900}}
.eyebrow,label{{font-weight:bold;color:#215452}} #hits p{{margin:0;font-size:1rem}}
</style>{styles}<nav>{menu}</nav>
<main>{article}</main><footer>{coverage} · <a href="inventory.json">Inventory</a><br>
Revision {revision} · Dependency pages omitted<br>
<a href="LICENSE.txt">Apache 2.0</a> · <a href="NOTICE.txt">Notices</a></footer></html>""")


def resolve(match):
    path, label = match.groups()
    if path in {p + ".md" for p in pages}:
        return f'<a href="{path[:-3]}.html">{label}</a>'
    dest = (Path("Explorations") / path.split("#")[0]).resolve().relative_to(Path.cwd())
    if mode == "sharing" and path == "Cycle.md":
        return f'<a href="{repo}{dest}">{label} on GitHub</a>'
    if not dest.exists():
        raise FileNotFoundError(path)
    if path.endswith(".lean"):
        candidates = [v for n, v in entries.items() if n.endswith("." + label)
                      and v["sourceLink"].split("#")[0] == repo + str(dest)]
        if len(candidates) != 1:
            raise ValueError(f"Expected one declaration for {label} in {dest}")
        item = candidates[0]
        return (f'<a href="{escape(item["docLink"])}">{label}</a> '
                f'<small>(<a href="{escape(item["sourceLink"])}">source</a>)</small>')
    fragment = path[len(path.partition("#")[0]):]
    return f'<a href="{repo}{dest}{fragment}">{label}</a>'


for asset in ("investigate.css", "investigate.js"):
    shutil.copyfile("Explorations/" + asset, site / asset)

follow = {"Feedback": ("equilibrium_iff_one_tick", "close a loop"),
          "Sharing": ("quadratic_tuple_iff_shared_factors", "share multiplications"),
          "Cycle": ("harmonic_energy", "repair cost"),
          "Diamond": ("lifts_iff", "lift a solution")}
search = []
for page in pages:
    article = subprocess.check_output(["pandoc", "-f", "gfm", "-t", "html", "--wrap=none",
                                       f"Explorations/{page}.md"], text=True)
    launch = "https://codespaces.new/barriecooper/computational-representation-theory/tree/main?quickstart=1"
    editor = f"""<aside aria-label="Editable Lean lab">
<strong><a href="{launch}">Open in Codespaces</a></strong> · {edit}
<p>Sign in and choose whether to resume or create. Compute and stored files can cost money.
At <a href="https://github.com/codespaces">Your codespaces</a> use the ⋯ menu to stop. Export edits before deleting to end storage charges.</p>
<p>Choose <strong>{page}.lean</strong> in the editor tabs or under Explorations.
Compare its first line with <code>{revision}</code>. Main can move and resumed files can be older.
<a href="{repo}Explorations/README.md#match-a-revision">Recover this revision</a>.</p></aside>"""
    article = re.sub(r'<a href="([^"]+)">([^<]+)</a>', resolve, article)
    article = re.sub(r'<!-- try:([a-z]+) -->', r'<section id="\1" class="bench" hidden></section>', article)
    # Send the reader to the existing question index only for included declarations.
    suffix, phrase = follow[page]
    if any(name.endswith("." + suffix) for name in guides):
        article += f'<p>Find the defining import · <a href="index.html?q={phrase.replace(" ", "+")}#query">{phrase}</a></p>'
    note = ("<p class='limits'>The controls use local JavaScript to illustrate the calculations. "
            "Lean checks the linked mathematical statements. It does not check this display.</p>")
    write_page(page, f'<div class="series">Investigation · {page}</div>' + article + note + editor)
    search.append([page, page + ".html", unescape(re.sub("<[^>]+>", " ", article)), "Exploration", ""])
# The guided experiment needs neither a Lean template nor a Codespace.
start_page = Path("Explorations/start.html").read_text()
if mode == "full":
    def proof_link(match):
        label = match[1]
        item = entries["Incidence.Transcript.Parity." + label]
        return f'<a href="{escape(item["docLink"])}">{label}</a>'

    article = Path("Explorations/Sensors.html").read_text()
    article = re.sub(r"@proof\(([\w.]+)\)", proof_link, article)
    write_page("Sensors", article.replace("@repo/", repo))
    for asset in ("sensors.js", "sensors.css"):
        shutil.copyfile("Explorations/" + asset, site / asset)
    search.append(["When would you pay for less information?", "Sensors.html",
                   "Compare a noisy sensor with six signs. Try expected reads, a lottery and a change of law.",
                   "Guided experiment", ""])
    start_page = Path("Explorations/cover.html").read_text() + start_page[start_page.index('<section class="lookup"'):]

for name, item in entries.items():
    module = owners[name]
    route = guides.get(name)
    search.append([name, item["docLink"], item["doc"], f'{item["kind"]} · {module}', signatures[name],
                   module, [route[0], route[1], repo + route[2]] if route else None])
questions_html = "".join(
    f'<details><summary>{escape(group)} ({len(items)})</summary><ol>{"".join(items)}</ol></details>'
    for group, items in groups.items())
(site / "topics.json").write_text(json.dumps(search, ensure_ascii=False))
shutil.copyfile("Explorations/topics.js", site / "topics.js")
write_page("index", start_page + f"""
<h2 id="chapters">Read a calculation or change it</h2>
<p>Start with {nav}. Predict the outcome before reading each table.
The experiments work here without an editor. For lookup try short phrases such as
<strong>repair cost</strong> or <strong>share multiplications</strong> in the full reference.
Follow a theorem to its assumptions and use its source link to see the proof.
To run your own Lean example, check out <code>{revision}</code>
and follow <strong>{edit}</strong>. The chapters and updated commentary postdate v0.3.0.</p>
<h2>Choose a question</h2>{questions_html}
<h2>More reading paths</h2><ol>{"".join(paths)}</ol>
<p>Guides open at this revision on GitHub. Search covers questions, CRT and the chapters.
A defining import loads the module that owns the declaration. A guide may recommend
another entry point for companion results or notation.
Dimmed references lead outside this build and are disabled.</p>""")
# Pages can serve the error document at any nesting depth.
(site / "404.html").write_text('<!doctype html><html lang="en"><title>Page missing</title>'
    '<h1>Page missing</h1><a href="/computational-representation-theory/">Search CRT</a></html>')
preview = out / "preview"
preview.mkdir(exist_ok=True)
link = preview / "computational-representation-theory"
if not link.exists():
    link.symlink_to("../doc")
