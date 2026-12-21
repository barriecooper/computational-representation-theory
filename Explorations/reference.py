"""Check doc-gen4 output and link the authored journey to generated declarations."""
from html import escape, unescape
import json
import posixpath
from pathlib import Path
import re
import subprocess
import sys

out = Path(sys.argv[1])
revision, mode = sys.argv[2:]
site = out / "doc"
repo = f"https://github.com/barriecooper/computational-representation-theory/blob/{revision}/"
library = set((out / "library").read_text().splitlines())
expected = set((out / "modules").read_text().splitlines())
modules = {}
entries = {}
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
        entries[name] = info
if set(modules) != expected or not expected <= library:
    raise ValueError(f"Module mismatch: {set(modules) ^ expected}, outside CRT: {expected - library}")
stock = json.loads((site / "declarations/declaration-data.bmp").read_text())["declarations"]
if set(stock) != set(entries):
    raise ValueError(f"Search index mismatch: {set(stock) ^ set(entries)}")
inventory = {"revision": revision, "generated": modules, "omitted": sorted(library - expected)}

coverage = f"{len(modules)} of {len(library)} CRT modules · {len(entries)} indexed declarations"
print(coverage, flush=True)

# The stock template loads remote MathJax and a polyfill. Stay local.
style = site / "style.css"
css = re.sub(r"^@import .*https:.*$", "", style.read_text(), flags=re.M)
style.write_text(css + Path("Explorations/mobile.css").read_text())
omissions = set()
html_files = {p.relative_to(site).as_posix() for p in site.rglob("*.html")}


def check_target(match, directory):
    target = match[1]
    relative = target.split("#")[0]
    if not relative.endswith(".html") or ":" in relative:
        return match[0]
    path = posixpath.normpath(posixpath.join(directory, relative))
    if path in html_files:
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
    file.write_text(re.sub(r'href="([^"]+)"', lambda m: check_target(m, directory), text))
if mode == "full" and any(p.startswith("CRT/") for p in omissions):
    raise ValueError("Missing internal CRT pages in full build")
inventory["omittedPageTargets"] = sorted(omissions)
print(f"{len(omissions)} distinct unavailable page targets disabled")
(site / "inventory.json").write_text(json.dumps(inventory, indent=2))

pages = ["Sharing"] if mode == "sharing" else ["Sharing", "Cycle", "Diamond"]
nav = " · ".join(f'<a href="{p}.html">{p}</a>' for p in pages)


def write_page(name, article):
    (site / (name + ".html")).write_text(f"""<!doctype html>
<html lang="en"><meta charset="utf-8"><meta name="viewport" content="width=device-width, initial-scale=1">
<title>{name} · CRT reference</title>
<style>
body{{font:1.12rem/1.62 system-ui;color:#182f40;margin:auto;max-width:44rem;padding:2rem 5%;overflow-wrap:anywhere}}
nav,footer{{font-size:.94rem;border-block:1px solid #ccd9dc;padding-block:1rem}}
h1,h2{{line-height:1.18;margin-top:1.4em}} h1{{font-family:Georgia,serif;font-size:2.4rem}}
a{{color:#00695e;text-underline-offset:.16em}} a:focus-visible{{outline:3px solid #df8522}}
table{{display:block;overflow:auto;border-collapse:collapse}} td,th{{padding:.45em;border-bottom:1px solid #ccd9dc}}
input{{font:inherit;width:100%;padding:.5em;box-sizing:border-box}} code{{background:#edf4f3}}
</style><nav><a href="index.html">CRT reference</a> · {nav}</nav>
<main>{article}</main><footer>{coverage} · <a href="inventory.json">Inventory</a><br>
Revision {revision} · Dependency pages omitted</footer></html>""")


def resolve(match):
    path, label = match.groups()
    if path in {p + ".md" for p in pages}:
        return f'<a href="{path[:-3]}.html">{label}</a>'
    dest = (Path("Explorations") / path.split("#")[0]).resolve().relative_to(Path.cwd())
    if mode == "sharing" and path == "Cycle.md":
        return label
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


search = []
for page in pages:
    article = subprocess.check_output(["pandoc", "-f", "gfm", "-t", "html", "--wrap=none",
                                       f"Explorations/{page}.md"], text=True)
    write_page(page, re.sub(r'<a href="([^"]+)">([^<]+)</a>', resolve, article))
    search.append([page, page + ".html", re.sub("<[^>]+>", " ", article)])
search.extend([name, item["docLink"], item["doc"]] for name, item in entries.items())
(site / "topics.json").write_text(json.dumps(search))
write_page("index", Path("Explorations/start.html").read_text())
preview = out / "preview"
preview.mkdir(exist_ok=True)
link = preview / "computational-representation-theory"
if not link.exists():
    link.symlink_to("../doc")
