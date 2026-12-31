"""Playwright smoke test for a full build. Pass the preview parent or extracted archive directory."""
from fractions import Fraction
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from itertools import product
import json
from math import prod
from pathlib import Path
import re
from runpy import run_path
from shutil import which
import sys
from threading import Thread
from playwright.sync_api import sync_playwright


class Quiet(SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


server = ThreadingHTTPServer(("127.0.0.1", 0), partial(Quiet, directory=sys.argv[1]))
Thread(target=server.serve_forever, daemon=True).start()
url = f"http://127.0.0.1:{server.server_port}/computational-representation-theory/"
inventory = Path(sys.argv[1]) / "computational-representation-theory" / "inventory.json"
revision = json.loads(inventory.read_text())["revision"]


def check(browser, width):
    tab = browser.new_page(viewport={"width": width, "height": 844})
    errors = []
    tab.on("pageerror", lambda e: errors.append(str(e)))
    tab.on("response", lambda r: errors.append(r.url) if r.status >= 400 else None)
    tab.route("**/*", lambda r: r.continue_() if r.request.url.startswith(url) else r.abort())
    tab.goto(url)
    tab.wait_for_function('document.querySelector("#status").textContent.includes("Search by")')
    query = tab.locator("#query")
    hits = tab.locator("#hits li > a:first-child")
    for phrase, end in [("blank event", "fold_project"), ("cycle defect", "harmonic_energy"),
                        ("arrow cancellation", "actual_sum_relation_iff"),
                        ("multiplicity spaces", "count"), ("tied gains", "adjacent_price")]:
        query.fill(phrase)
        match = hits.all_text_contents()
        print(phrase, match)
        assert any(name.endswith("." + end) for name in match)
    query.fill("indistinguishable")
    expected = {"Incidence.Instrumentation.EventObserver.fold_project",
                "Incidence.TimeExpansion.Slice.Request.causal_iff"}
    assert expected <= set(hits.all_text_contents())
    print(width, "indistinguishable", hits.all_text_contents())
    query.fill("negation")
    assert "Feedback" in hits.all_text_contents()
    query.fill("‖a‖")
    assert hits.count()
    query.fill("nonexistentzx")
    assert "No results" in tab.inner_text("#status")
    query.fill("")
    assert not hits.count()
    query.fill("degree")
    assert hits.count() == 30
    tab.focus("#next")
    tab.keyboard.press("Enter")
    assert hits.first.evaluate("a => a === document.activeElement")
    dest = hits.first.evaluate("a => a.href")
    tab.keyboard.press("Enter")
    tab.wait_for_url(dest)
    tab.reload()
    tab.wait_for_selector(":target")
    tab.go_back()
    tab.wait_for_function('document.activeElement.href === ' + repr(dest))
    print(tab.inner_text("#status"), dest)
    tab.go_back()
    tab.wait_for_function('document.querySelector("#previous").disabled')
    name = "Incidence.Transcript.Parity.Tilt.switch"
    query.fill(name)
    assert hits.all_text_contents() == [name]
    hits.first.focus()
    tab.keyboard.press("Enter")
    target = tab.locator(":target")
    target.wait_for()
    assert target.get_attribute("id") == name
    assert re.search(r"7\s*/\s*17", target.inner_text())
    link = target.locator(".gh_link a").get_attribute("href")
    source = (f"https://github.com/barriecooper/computational-representation-theory/blob/{revision}"
              "/lean/CRT/Algebraic/Observation/TiltDecision.lean")
    assert re.fullmatch(re.escape(source) + r"#L\d+-L\d+", link), link
    assert tab.evaluate("document.documentElement.scrollWidth") == width
    print(width, name, link)

    for chapter, theorem, cell in [("Feedback", "equilibrium_iff_one_tick", "0 → 1"),
                                   ("Sharing", "output_degree_le", "27"),
                                   ("Cycle", "harmonic_energy", "2/3"),
                                   ("Diamond", "terminal_preimage_size", "−a")]:
        tab.goto(url + chapter + ".html")
        launch = tab.get_by_role("link", name="Open in Codespaces")
        assert launch.get_attribute("href") == (
            "https://codespaces.new/barriecooper/computational-representation-theory/tree/main?quickstart=1")
        assert chapter + ".lean" in tab.inner_text("aside")
        for label in ("Edit locally", "Recover this revision"):
            href = tab.locator("aside").get_by_role("link", name=label).get_attribute("href")
            assert tab.inner_text("aside code") in href
        assert cell in str(tab.locator("table").all_inner_texts())
        assert tab.evaluate("document.documentElement.scrollWidth") == width
        target = tab.get_by_role("link", name=theorem, exact=True)
        target.focus()
        tab.keyboard.press("Enter")
        tab.wait_for_selector(":target")
        assert tab.evaluate("document.documentElement.scrollWidth") == width
        print(width, tab.url)
        tab.locator(".route").get_by_role("link", name=chapter, exact=True).click()
        tab.wait_for_url(url + chapter + ".html")
    tab.goto(url + "search.html?q=sharedSquare_output")
    tab.wait_for_selector('#search_results a[href*="sharedSquare_output"]')
    assert not errors, errors
    tab.route("**/topics.json", lambda route: route.abort())
    tab.goto(url)
    tab.wait_for_selector("#query:disabled")
    assert "could not load" in tab.inner_text("#status")
    tab.close()


def check_imports(browser, width):
    tab = browser.new_page(viewport={"width": width, "height": 844})
    errors = []
    tab.on("pageerror", lambda e: errors.append(str(e)))
    tab.route("**/*", lambda r: r.continue_() if r.request.url.startswith(url) else r.abort())
    tab.context.grant_permissions(["clipboard-read", "clipboard-write"])
    tab.goto(url + "?q=pebbling")
    tab.wait_for_selector("#hits code")
    assert tab.input_value("#query") == "pebbling"
    # Probe the model distinctions independently of the displayed question titles.
    for phrase, suffix in [
        ("diagram map", "RootedPorts.image_iff"), ("group character", "Spectrum.multiplicity"),
        ("same character", "Parity.separation"), ("count copies", "Summands.count"),
        ("exact products", "BilinearTensor.truncated_exact_minimum"),
        ("approximate products", "BilinearTensor.truncated_border_minimum"),
        ("share multiplications", "ProductWitnessTangent.quadratic_tuple_iff_shared_factors"),
        ("matrix slices", "BilinearTensor.regular_exact_pencil"),
        ("lift a solution", "Presentation.lifts_iff"), ("uniform rate", "Cycle.weighted_repair_iff"),
        ("quadratic repair", "Cycle.harmonic_energy"), ("lower gain", "Linearized.reconstruction_stable"),
        ("first variation", "ProductWitnessTangent.J_eq_dual"), ("finite step", "Design.centred"),
        ("close a loop", "Step.equilibrium_iff_one_tick"), ("choose a chart", "AtlasDispatch.dispatch_hit_cost"),
        ("what survives erasure", "Program.compile_factorised"), ("shortest plan", "Replay.shortest_spec"),
        ("storage lower bound", "Replay.first_use"), ("purchase seed", "Tilt.decision"),
    ]:
        tab.fill("#query", phrase)
        first = tab.locator("#hits li").first
        name = first.locator("a").first.inner_text()
        assert name.endswith("." + suffix), (phrase, name)
        assert first.locator("p").first.inner_text() and first.locator("code").count() == 1
        tab.fill("#query", name)
        assert tab.locator("#hits li").count() == 1 and first.locator("a").first.inner_text() == name
    # Keep the original question through a keyboard round trip to each declaration.
    repair = "How much does repair cost?"
    sharing = "Can two outputs share multiplications?"
    for probe, rank, suffix, owner, hypothesis, section in [
        (repair, 0, "Cycle.harmonic_energy", "Affine.CycleHarmonic",
         "positive lengths", "quadratic-overlap-energy-and-relation-limits"),
        (repair, 1, "Cycle.weighted_repair_iff", "Affine.WeightedRepair",
         "positive lengths", "restricted-overlap-and-weighted-subdivision"),
        (sharing, 0, "ProductWitnessTangent.quadratic_tuple_iff_shared_factors",
         "Deformation.Lifting.QuadraticRank", "products of linear forms",
         "bounded-height-shared-quadratic-forms-and-slice-equations"),
    ]:
        tab.fill("#query", probe)
        row = tab.locator("#hits li").nth(rank)
        result = row.locator("a").first
        name = result.inner_text(timeout=3000)
        assert name.endswith("." + suffix), (probe, name)
        assert hypothesis in row.locator("p").first.inner_text()
        assert row.locator("code").inner_text() == "import CRT.Algebraic." + owner
        guide = row.locator("a").last.get_attribute("href")
        assert guide.endswith(f"/blob/{revision}/lean/statements/incidence.md#{section}")
        assert tab.evaluate("document.documentElement.scrollWidth") == width
        result.press("Enter")
        tab.wait_for_selector(":target")
        assert tab.locator(":target").get_attribute("id") == name
        assert tab.locator(f'.route a[href="{guide}"]').count() == 1
        tab.go_back()
        tab.wait_for_selector("#hits code")
        assert tab.input_value("#query") == probe
        print(width, probe, name)
    tab.fill("#query", "repair cost")
    prices = tab.locator("#hits li > a:first-child").all_text_contents()[:2]
    assert {p.split(".")[-1] for p in prices} == {"weighted_repair_iff", "harmonic_energy"}, prices

    for queries, name, module in [
        (["pebbling", "recomputation", "how much work and storage does replay require?"],
         "Incidence.RootedPorts.Replay.first_use", "CRT.Execution.Observers.ReplayBounds"),
        (["worst path", "worst-path"],
         "Incidence.Transcript.Parity.wins_iff", "CRT.Algebraic.Observation.SensorChoice"),
        (["expected reads", "which sensor can I afford?"],
         "Incidence.Transcript.Parity.Tilt.decision", "CRT.Algebraic.Observation.TiltDecision"),
        (["bag size", "bag-size", "treewidth", "what does a supplied tree decomposition cost?"],
         "Incidence.BoundedSAT.Tree.work_bounds", "CRT.SAT.Bounded.Cost"),
    ]:
        first = tab.locator("#hits li").first
        for phrase in queries + [name]:
            tab.fill("#query", phrase)
            assert first.locator("a").first.inner_text() == name, phrase
            assert first.locator("code").inner_text() == "import " + module
            assert tab.evaluate("document.documentElement.scrollWidth") == width, phrase
        assert tab.locator("#hits li").count() == 1
        guide = first.locator("a").last.get_attribute("href")
        assert f"/blob/{revision}/lean/statements/" in guide
        first.get_by_role("button").focus()
        tab.keyboard.press("Enter")
        status = first.get_by_role("status")
        status.wait_for()
        if status.inner_text() == "Copied":
            assert tab.evaluate("navigator.clipboard.readText()") == "import " + module
        else:
            assert tab.evaluate("getSelection().toString()") == "import " + module
        first.locator("a").first.focus()
        tab.keyboard.press("Enter")
        target = tab.locator(":target")
        target.wait_for()
        assert target.get_attribute("id") == name
        source = target.locator(".gh_link a").get_attribute("href")
        assert f"/blob/{revision}/lean/{module.replace('.', '/')}.lean#L" in source
        assert tab.locator(f'.route a[href="{guide}"]').count() == 1
        assert tab.evaluate("document.documentElement.scrollWidth") == width
        tab.go_back()
        tab.wait_for_selector("#hits code")
    tab.fill("#query", "negation")
    chapter = tab.locator("#hits li").filter(has=tab.get_by_role("link", name="Feedback", exact=True))
    assert chapter.count() == 1 and not chapter.locator("code").count()
    tab.evaluate("Object.defineProperty(navigator, 'clipboard', {value: undefined})")
    tab.fill("#query", "expected reads")
    first.get_by_role("button").click()
    assert "Selected" in first.get_by_role("status").inner_text()
    assert tab.evaluate("getSelection().toString()") == first.locator("code").inner_text()
    assert not errors, errors
    tab.close()

    # Static routes, including both old inbound bookmarks, require no script.
    tab = browser.new_page(viewport={"width": width, "height": 844}, java_script_enabled=False)
    tab.goto(url)
    assert tab.locator("details li code").count() >= 22
    summary = tab.locator("summary").filter(has_text="Exact and approximate")
    summary.focus()
    tab.keyboard.press("Enter")
    link = tab.locator('details[open] a[href$=".truncated_exact_minimum"]')
    assert link.is_visible() and tab.evaluate("document.documentElement.scrollWidth") == width
    link.focus()
    tab.keyboard.press("Enter")
    assert tab.locator(":target").get_attribute("id").endswith(".truncated_exact_minimum")
    assert tab.locator('.route a[href*="#truncated-multiplication"]').count() == 2
    for suffix in ("first_use", "volume"):
        name = "Incidence.RootedPorts.Replay." + suffix
        tab.goto(url + "CRT/Examples/Representations/Unfolding/ReplayFrontier.html#" + name)
        tab.locator(":target a").focus()
        tab.keyboard.press("Enter")
        tab.wait_for_url(url + "CRT/Execution/Observers/ReplayBounds.html#" + name)
        assert tab.locator(":target").get_attribute("id") == name
        assert tab.locator(":target .gh_link a").count()
    print(width, "questions, defining imports, keyboard copy and old bookmarks passed")
    tab.close()


def sensor_cases():
    """Compute the reference answers from the existing finite optimizers."""
    folder = Path(__file__).resolve().parents[1] / "docs/mathematics/incidence"
    sensor = run_path(str(folder / "sensor-check.py"))
    stopping = run_path(str(folder / "stopping-check.py"))
    signs = list(product((-1, 1), repeat=7))
    queries = [[lambda x, i=i: x[i] for i in range(7)], [prod]]
    states = [(x, 3 if x[-1] == 1 else 1) for x in signs]
    yield "worst", "1/3", False, [
        sensor["optimizer"](states, qs, lambda x: prod(x[:-1]))(1) for qs in queries]
    yield "free", "1/3", False, [sensor["free_loss"](states, qs) for qs in queries]
    for weight in ("1/3", "7/17", "5/11", "1/1"):
        q = Fraction(weight)
        fixed, lottery = [], []
        for qs in queries:
            rows = [(tuple(f(x) for f in qs), prod(x[:-1]),
                     q.numerator if x[-1] == -1 else q.denominator) for x in signs]
            points, hull = stopping["frontier"](rows)
            fixed.append(min(loss for cost, loss in points if cost <= 1))
            lottery.append(stopping["mixed"](hull, 1))
        yield "mean", weight, True, lottery
        yield "mean", weight, False, fixed


def check_sensors(browser, width, cases, scripts):
    tab = browser.new_page(viewport={"width": width, "height": 844}, java_script_enabled=scripts)
    errors = []
    tab.on("pageerror", lambda error: errors.append(str(error)))
    tab.on("response", lambda r: errors.append(r.url) if r.status >= 400 else None)

    def local(route):
        if route.request.url.startswith(url):
            route.continue_()
        else:
            errors.append(route.request.url)
            route.abort()

    def fits():
        assert tab.evaluate("document.documentElement.scrollWidth") == width
        # A word broken across lines can fit the viewport but be hard to read.
        for link in tab.locator("nav a:not(.brand)").all():
            assert link.evaluate("e => e.offsetHeight <= Math.ceil(parseFloat(getComputedStyle(e).lineHeight))")

    def choose(group, value):
        tab.check(f'input[name="{group}"][value="{value}"]')

    def focused(selector):
        assert tab.locator(selector + ":focus-visible").evaluate(
            "e => parseFloat(getComputedStyle(e).outlineWidth) >= 2")

    tab.route("**/*", local)
    tab.goto(url)
    fits()
    if scripts:
        tab.wait_for_function('document.querySelector("#status").textContent.includes("Search by")')
        tab.fill("#query", "noisy sensor")
        assert tab.locator('#hits a[href="Sensors.html"]').count() == 1
    tab.click(".launch")
    tab.wait_for_url(url + "Sensors.html")
    assert tab.is_hidden("#experiment")
    fits()
    for summary in tab.locator("summary").all():
        summary.click()
    fits()
    source = f"https://github.com/barriecooper/computational-representation-theory/blob/{revision}/"
    for script in ("sensor-check.py", "stopping-check.py"):
        assert tab.get_by_text(script, exact=True).get_attribute("href") == (
            source + "docs/mathematics/incidence/" + script)
    assert tab.get_by_text("Tilt.switch", exact=True).get_attribute("href").endswith(
        "#Incidence.Transcript.Parity.Tilt.switch")
    assert revision in tab.inner_text("footer")
    odds = Fraction(7, 17)
    mean = (1 - odds) / (1 + odds)
    unrestricted = 1 - mean**2
    assert unrestricted == Fraction(119, 144) < Fraction(5, 4) - mean == Fraction(5, 6)
    article = tab.inner_text(".sensors")
    assert "0, ±½ and ±1" in article and str(unrestricted) in article
    expected = []
    for rule, weight, seed, (fine, noisy) in cases:
        if seed:
            q = Fraction(weight)
            expected.append([str(q), str(q/(1+q)), str(fine), str(noisy),
                             "Tie" if fine == noisy else "Fine" if fine < noisy else "Noisy"])
    assert [row.locator("th,td").all_inner_texts()
            for row in tab.locator("#outcomes tbody tr").all()] == expected
    tab.focus("[data-pick=fine]")
    tab.keyboard.press("Enter")
    if not scripts:
        tab.wait_for_url(url + "Sensors.html#proof")
        assert tab.is_hidden("#experiment") and not tab.locator(".try:visible").count()
        assert not errors, errors
        tab.close()
        return

    tab.keyboard.press("Tab")
    focused("#reset")
    tab.keyboard.press("Tab")
    focused('[name="rule"]:checked')
    tab.keyboard.press("ArrowLeft")
    assert tab.inner_text("#winner") == "Fine wins"
    tab.keyboard.press("ArrowRight")
    for i in range(7):
        tab.locator("#addresses button").nth(i).click()
        assert tab.locator(".read").count() == 1
        assert tab.locator("#addresses button").nth(i).get_attribute("class") == "read"
        assert tab.locator(".unread").count() == 6
        assert tab.inner_text(".out") == "C\n×"
        assert tab.inner_text("#bill").endswith("= 5 units.")
        assert tab.inner_text("#observation").endswith("Return 0.")
    for rule, weight, seed, pair in cases:
        choose("rule", rule)
        if rule == "mean":
            choose("weight", weight)
            tab.set_checked("#seed", seed)
        q = Fraction(weight)
        assert f"Error probability {q/(1+q)}" in tab.inner_text("#terms")
        losses = pair + [1]
        best = [name for name, loss in zip(["Fine", "Noisy", "Abstain"], losses) if loss == min(losses)]
        title = {1: best[0] + " wins", 2: "Fine and noisy tie", 3: "All three choices tie"}
        assert tab.inner_text("#winner") == title[len(best)]
        assert tab.locator(".score b").all_inner_texts() == list(map(str, losses))
        fits()
        choose("inspect", "noisy")
        assert tab.inner_text(".read") == "C\n+1" and tab.locator(".out").count() == 7
        assert tab.inner_text("#observation").endswith("Return 0." if q == 1 else "Return +1/2.")
        choose("inspect", "fine")
        if rule == "free":
            assert tab.locator(".read").count() == 6
            assert "included" in tab.inner_text("#bill")
    tab.click("[data-rule=switch]")
    assert tab.inner_text("#winner") == "Fine wins"
    assert not tab.locator(".read").count() and "= 4 this run" in tab.inner_text("#bill")
    choose("branch", "scan")
    assert tab.locator(".read").count() == 6 and tab.inner_text(".unread") == "N\n?"
    assert "= 10 this run. Mean bill 5." in tab.inner_text("#bill")
    assert tab.inner_text("#observation").endswith("Return +1.")
    tab.uncheck("#seed")
    assert tab.inner_text("#winner") == "Noisy wins" and tab.is_hidden("#branches")
    choose("inspect", "none")
    assert tab.locator(".out").count() == 8 and tab.inner_text("#bill").startswith("0 units")
    tab.click("#reset")
    assert tab.is_hidden("#experiment")
    tab.keyboard.press("Enter")
    assert tab.is_checked('[value="worst"]') and tab.inner_text(".read") == "X1\n+1"
    tab.click(".sensors a[href='index.html']")
    tab.wait_for_url(url + "index.html")
    tab.wait_for_function('document.querySelector("#status").textContent.includes("Search by")')
    assert not errors, errors
    print(width, "sensor choices checked against both optimizers, static and interactive")
    tab.close()


cases = list(sensor_cases())
with sync_playwright() as playwright:
    browser = playwright.chromium.launch(executable_path=which("chromium"))
    for width in [320, 390, 1280]:
        check_imports(browser, width)
        for scripts in (False, True):
            check_sensors(browser, width, cases, scripts)
        if width >= 390:
            check(browser, width)
    browser.close()
