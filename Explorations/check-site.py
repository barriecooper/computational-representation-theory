"""Check a generated site from the corresponding checkout, including deep links."""
from functools import cache
from html import escape, unescape
import json
from pathlib import Path
import re
import sys
from urllib.parse import unquote, urlsplit

site = Path(sys.argv[1]).resolve()
inventory = json.loads((site / "inventory.json").read_text())
revision = inventory["revision"]
for omitted in inventory["omittedPageTargets"]:
    assert not (site / omitted).exists(), f"Disabled link to available page: {omitted}"
repo = f"https://github.com/barriecooper/computational-representation-theory/blob/{revision}/"


@cache
def lines(path):
    return len(path.read_text().splitlines())


pages = sorted(site.rglob("*.html"))
anchors = {p: set(map(unescape, re.findall(r' id="([^"]+)"', p.read_text()))) for p in pages}
sources = set()


def check(page, url):
    parts = urlsplit(url)
    if parts.scheme or parts.netloc:
        if "/lean/CRT" in url:
            assert url.startswith(repo), url
            source = Path(unquote(url[len(repo):].partition("#")[0]))
            assert source.is_file(), source
            if parts.fragment:
                match = re.fullmatch(r"L(\d+)(?:-L(\d+))?", parts.fragment)
                assert match and 1 <= int(match[1]) <= int(match[2] or match[1]) <= lines(source), url
                sources.add(url)
        return
    if parts.path == "/computational-representation-theory/":
        assert (site / "index.html").is_file()
        return
    target = (page.parent / unquote(parts.path)).resolve() if parts.path else page
    if target.is_dir():
        target = target / "index.html"
    assert target.is_relative_to(site) and target.is_file(), (page, url)
    if parts.fragment:
        assert unquote(parts.fragment) in anchors[target], (page, url)


for page in pages:
    text = page.read_text()
    assert not re.search(r'<(?:script|img|iframe|link) [^>]*(?:src|href)="(?:https?:)?//', text), page
    for url in re.findall(r' (?:href|src)="([^"]+)"', text):
        check(page, unescape(url))
# Independently compare every offered import with the stock name index.
stock = json.loads((site / "declarations/declaration-data.bmp").read_text())["declarations"]
seen = set()
routes = set()
home = (site / "index.html").read_text()
index = Path("lean/statements/README.md").read_text().split("<!-- import-questions -->")[1]
index = index.split("<!-- end-import-questions -->")[0]
questions = re.findall(r"^- \[([^]]+)\].+\(\.\./(CRT/[^)]+)\.lean#", index, re.M)
available = {q for q, path in questions if path.replace("/", ".") in inventory["generated"]}
shown = set()
for row in json.loads((site / "topics.json").read_text()):
    name, url = row[:2]
    check(site / "index.html", url)
    if name not in stock:
        assert len(row) == 5 and not url.startswith("./CRT/"), row
        continue
    owner, guide = row[5:]
    assert name not in seen and owner in inventory["generated"], name
    seen.add(name)
    assert url == stock[name]["docLink"] == f"./{owner.replace('.', '/')}.html#{name}", name
    if guide:
        routes.add(name)
        assert guide[2].startswith(repo + "lean/statements/"), guide
        shown.add(guide[0])
        link = f'<a href="{guide[2]}">{escape(guide[0])}</a>'
        assert link in home and link in (site / url.split("#")[0]).read_text(), guide
        assert f'<a href="{url}">{escape(name)}</a>' in home, name
assert shown == available and len(shown) == len(routes)
assert home.count("<code>import ") == len(routes)
assert seen == stock.keys()
print(f"{len(seen)} defining imports, {len(routes)} question routes")
print(f"{len(pages)} HTML pages, {len(sources)} distinct source ranges at {revision}")

# The sensor article depends on proofs outside both smaller module sets.
full = not inventory["omitted"]
for asset in ("Sensors.html", "sensors.js", "sensors.css"):
    assert (site / asset).is_file() == full, asset
assert ('href="Sensors.html"' in (site / "index.html").read_text()) == full
if full:
    assert len(routes) == len(questions) >= 22
    for suffix in ("first_use", "volume"):
        name = "Incidence.RootedPorts.Replay." + suffix
        old = "CRT/Examples/Representations/Unfolding/ReplayFrontier.html"
        check(site / "index.html", old + "#" + name)
        assert stock[name]["docLink"] == "./CRT/Execution/Observers/ReplayBounds.html#" + name
    article = (site / "Sensors.html").read_text()
    assert "codespaces.new" not in article and "@proof(" not in article and "@repo/" not in article
    for route in re.findall(r'href="([^"]+/blob/[^"]+)"', article):
        assert route.startswith(repo) and Path(route[len(repo):].split("#")[0]).is_file(), route

# Old chapter bookmarks and edit routes also work on a direct, script-free visit.
bookmarks = {
    "Feedback": ["can-a-loop-be-solved"],
    "Sharing": ["1--does-the-answer-count-the-work", "two-machines-for-the-fourth-power",
                "predict-then-edit", "build-a-sixth-power", "can-a-cleverer-witness-use-one-product"],
    "Cycle": ["2--do-three-rises-make-a-height", "change-the-mark",
              "a-second-closing-test", "change-the-price-instead"],
    "Diamond": ["3--what-did-a-zero-path-sum-forget", "test-a-smaller-coefficient",
                "follow-the-lost-coordinate", "back-to-computation"],
}
for name, ids in bookmarks.items():
    path = site / (name + ".html")
    assert path.exists() == (name == "Sharing" or "CRT.Execution.Feedback.Delayed" in inventory["generated"])
    if not path.exists():
        continue
    assert set(ids) <= anchors[path], name
    article = path.read_text()
    assert article.index("<h1") < article.index('class="bench"') < article.index("codespaces.new")
    assert article.count("codespaces.new") == 1
    assert "can cost money" in article and "Main can move" in article
    assert f"<code>{revision}</code>" in article and "Recover this revision" in article
    assert "<!-- try:" not in article
    for neighbor in {"Feedback": ["Sharing"], "Sharing": ["Cycle"],
                     "Cycle": ["Sharing", "Diamond"], "Diamond": ["Cycle"]}[name]:
        target = neighbor + ".html"
        if not (site / target).exists():
            target = repo + "Explorations/" + neighbor + ".md"
        assert f'href="{target}"' in article.split("<main>")[1], (name, target)
    for route in re.findall(r'href="([^"]+/blob/[^"]+)"', article):
        assert route.startswith(repo) and Path(route[len(repo):].split("#")[0]).is_file(), route
