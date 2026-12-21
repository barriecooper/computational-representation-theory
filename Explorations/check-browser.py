"""Optional Playwright smoke test. Pass the served preview parent or extracted archive directory."""
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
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
with sync_playwright() as playwright:
    browser = playwright.chromium.launch(executable_path=which("chromium"))
    tab = browser.new_page()
    errors = []
    tab.on("pageerror", lambda e: errors.append(str(e)))
    tab.on("response", lambda r: errors.append(r.url) if r.status >= 400 else None)
    tab.route("**/*", lambda r: r.continue_() if r.request.url.startswith(url) else r.abort())
    tab.goto(url)
    tab.wait_for_function('document.querySelector("#status").textContent.includes("Search by")')
    query = tab.locator("#query")
    hits = tab.locator("#hits a")
    for phrase, end in [("blank event", "fold_project"), ("cycle defect", "harmonic_energy"),
                        ("arrow cancellation", "actual_sum_relation_iff"),
                        ("multiplicity spaces", "count"), ("tied gains", "adjacent_price"),
                        ("indistinguishable", "fold_project")]:
        query.fill(phrase)
        match = hits.all_text_contents()
        print(phrase, match)
        assert any(name.endswith("." + end) for name in match)
    assert hits.count() == 1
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
    for width in [390, 1280]:
        tab.set_viewport_size(dict(width=width, height=844))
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
    browser.close()
