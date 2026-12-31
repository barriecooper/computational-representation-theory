"""Exercise the authored chapters in any generated preview. Run with assertions enabled."""
from fractions import Fraction as F
from functools import partial
from http.server import SimpleHTTPRequestHandler, ThreadingHTTPServer
from itertools import product
from pathlib import Path
from shutil import which
import sys
from threading import Thread

from playwright.sync_api import sync_playwright


def cancellation():
    # Compare the chronological gates, the expanded answers and the parallel bank.
    for x, y, z, a, b, c in product(range(2), repeat=6):
        u, v, w = x*(y ^ z), (x ^ a)*z, a*y
        left, right = u ^ v ^ b, u ^ w ^ c
        anchor = left*right
        first = (left ^ z ^ a)*(right ^ x ^ y ^ z ^ a) ^ anchor
        second = (left ^ x ^ a)*(right ^ x) ^ anchor
        common = u ^ v ^ (y ^ z)*(x ^ a) ^ b*c
        assert first == common ^ (x ^ y ^ b ^ c)*(z ^ a ^ b) ^ z ^ a ^ b
        assert second == common ^ (x ^ a ^ b)*(x ^ c)
        assert first == y*z ^ x*a ^ b*(x ^ y ^ z ^ a) ^ c*(z ^ a) ^ z ^ a
        assert second == x*z ^ x*a ^ y*a ^ b*x ^ c*(x ^ a) ^ x


def fits(tab):
    assert tab.evaluate("document.documentElement.scrollWidth <= innerWidth")
    assert tab.evaluate("""Array.from(document.querySelectorAll('table, pre, .bench, select'))
        .every(e => e.scrollWidth <= e.clientWidth + 1)""")
    assert tab.evaluate("""Array.from(document.querySelectorAll('.bench svg text')).every(t => {
        const b = t.getBBox(), v = t.ownerSVGElement.viewBox.baseVal;
        return b.x >= 0 && b.y >= 0 && b.x+b.width <= v.width && b.y+b.height <= v.height;
    })""")


def feedback(tab):
    for gate, bit in product(("flip", "hold", "one"), range(2)):
        tab.select_option("#gate", gate)
        tab.select_option("#bit", str(bit))
        step = {"flip": lambda v: 1-v, "hold": lambda v: v, "one": lambda v: 1}[gate]
        assert ("agree" in tab.inner_text("#ticks")) == (step(bit) == bit)
        tab.click("#tick")
        tab.click("#tick")
        assert f"{bit} → {step(bit)} → {step(step(bit))}" in tab.inner_text("#ticks")
    tab.click("#loop .reset")
    assert "0 → 1" in tab.inner_text("#ticks")
    # Try both completions after the same commitment, including both endpoints.
    for n, k, choice, oppose in [(5, 2, 0, True), (5, 2, 0, False), (5, 1, 0, True),
                                  (6, 0, 1, True), (5, 5, 1, False), (0, 0, 0, True)]:
        tab.click("#preview .reset")
        tab.select_option("#length", str(n))
        tab.select_option("#seen", str(k))
        assert tab.locator("#word button").count() == k
        assert tab.inner_text("#word").count("?") == n-k
        assert tab.is_hidden("#finish") and "Regret" not in tab.inner_text("#score")
        tab.click("#one" if choice else "#zero")
        assert tab.is_disabled("#zero") and tab.is_disabled("#one")
        assert tab.is_disabled("#seen") and tab.is_disabled("#length")
        assert not tab.locator("#word button").count()
        if k < n:
            assert tab.inner_text("#word").count("?") == n-k
            tab.click("#oppose" if oppose else "#match")
        bits = [i % 2 for i in range(k)] + [choice ^ int(oppose)]*(n-k)
        assert tab.locator("#word span").all_text_contents() == list(map(str, bits))
        bills = [n + 1 + sum(1 if bit == default else 2 for bit in bits) for default in (0, 1)]
        score = tab.inner_text("#score")
        assert f"= {bills[choice]}." in score and f"Best fixed bill {min(bills)}." in score
        assert f"Regret {bills[choice]-min(bills)}." in score
    tab.click("#preview .reset")
    tab.locator("#word button").first.press("Enter")
    tab.click("#one")
    tab.click("#oppose")
    assert "Regret 1." in tab.inner_text("#score")


def sharing(tab):
    for kind, mode in product(("reuse", "copy", "cube", "fourth"), ("keep", "blank", "drop")):
        tab.select_option("#recipe", kind)
        tab.select_option("#observe", mode)
        x = 3 if mode == "keep" else 2
        tab.select_option("#input", str(x))
        powers = {"reuse": [2,4], "copy": [2,2,4], "cube": [2,3,6], "fourth": [2,4,6]}
        second = {"reuse":"copy", "copy":"reuse", "cube":"fourth", "fourth":"cube"}[kind]
        for i, recipe in enumerate((kind, second)):
            packets = [str(x**k) for k in powers[recipe]]
            order = tab.locator("#machines .result").nth(i).inner_text()
            assert [line.split(" = ")[1] for line in order.splitlines() if " × " in line] == packets
            n = len(packets)
            assert f"Stored {n} · Dense {sum(4*j+1 for j in range(1,n+1))}" in order
            slips = {"keep":packets, "blank":["□"]*n, "drop":[]}[mode]
            assert f"Receipts {', '.join(slips) or 'none'}" in order and order.endswith(f"Count {len(slips)}")
    tab.click("#recipes .reset")
    assert "Receipts 4, 16" in tab.inner_text("#machines")


def number(x):
    return str(x).replace("-", "−")


def cycle(tab):
    tab.select_option("#origin", "5")
    tab.select_option("#rise", "-3")
    tab.select_option("#extra", "4")
    assert "5 → 6 → 8 → 5. Triangle closes" in tab.inner_text("#closure")
    assert "Direct test fails" in tab.inner_text("#closure")
    tab.select_option("#extra", "3")
    assert "Direct test passes" in tab.inner_text("#closure")
    tab.select_option("#rise", "-2")
    assert "Triangle fails" in tab.inner_text("#closure")
    tab.click("#rises .reset")
    assert "Direct" not in tab.inner_text("#closure")
    for b, s in product((1,2,3,4), (-1,0,1,2,3)):
        tab.select_option("#lengthB", str(b))
        tab.select_option("#defect", str(s))
        text = tab.inner_text("#prices")
        # Reconstruct errors from the displayed heights and the original marks.
        h = [F(x) for x in text.split("heights ")[1].rstrip(".").replace("−","-").split(", ")]
        residual = [y-h[(i+1)%3]+h[i] for i,y in enumerate((1,2,s-3))]
        assert sum(residual) == s
        assert tab.locator("#allocation svg").get_attribute("aria-label") == (
            "Signed residuals " + ", ".join(map(number, residual)))
        rates = [abs(e)/l for e,l in zip(residual, (1,1,b))]
        energy = sum(e*e/l for e,l in zip(residual, (1,1,b)))
        assert max(rates) == F(abs(s), b+2) and energy == F(s*s, b+2)
        assert f"Rate {max(rates)} · Energy {energy}" in text
    tab.select_option("#lengthB", "0")
    assert "positive" in tab.inner_text("#prices") and not tab.locator("#allocation svg").count()
    tab.click("#repair .reset")
    assert "Rate 1/3 · Energy 1/3" in tab.inner_text("#prices")


def diamond(tab):
    for code, which_edge in product((1,0,2,4,8,-4), ("last","first")):
        tab.select_option("#parameter", str(code))
        tab.select_option("#position", which_edge)
        a = F(1,code) if code else 0
        first, last = (1,-a) if which_edge == "last" else (-a,1)
        text = tab.inner_text("#signals")
        assert f"Equal sum {number(1+first*last)} · Weighted sum 0" in text
        assert f"Last arrow {number(last)} · Accessible positions {7+bool(first)+bool(last)}" in text
        for u in [0, int(1/last) if last else 8]:
            tab.select_option("#coefficient", str(u))
            message = tab.inner_text("#lift")
            assert f"= {number(last*u)}." in message
            assert ("Unit reached" in message) == (last*u == 1)
            assert ("No coefficient" in message) == (last == 0)
    tab.click("#paths .reset")
    assert "Last arrow −1" in tab.inner_text("#signals")


class Quiet(SimpleHTTPRequestHandler):
    def log_message(self, *args):
        pass


def check(browser, url, chapters, width, scripts):
    tab = browser.new_page(viewport={"width":width, "height":844}, java_script_enabled=scripts)
    errors = []
    tab.on("pageerror", lambda e: errors.append(str(e)))
    tab.on("response", lambda r: errors.append(r.url) if r.status >= 400 else None)
    tab.route("**/*", lambda r: r.continue_() if r.request.url.startswith(url) else r.abort())
    for name, (action, count, text) in chapters.items():
        tab.goto(url + name + ".html")
        assert text in tab.inner_text("main"), name
        assert tab.locator(".bench:visible").count() == (count if scripts else 0)
        for summary in tab.locator("summary").all():
            summary.press("Enter")
        fits(tab)
        if scripts:
            reset = tab.locator(".reset").first
            reset.press("Enter")
            assert reset.evaluate("e => e === document.activeElement && getComputedStyle(e).outlineStyle === 'solid'")
            tab.keyboard.press("Tab")
            assert tab.evaluate("document.activeElement.tagName === 'SELECT'")
            action(tab)
            fits(tab)
        assert not errors, errors
    print(width, "interactive" if scripts else "static", *chapters)
    tab.close()


if __name__ == "__main__":
    cancellation()
    chapters = {"Feedback": (feedback, 2, "15."), "Sharing": (sharing, 1, "4, 16, 64"),
                "Cycle": (cycle, 2, "5/6, 8/3"), "Diamond": (diamond, 1, "−1/a")}
    root = Path(sys.argv[1]) / "computational-representation-theory"
    if not (root / "Feedback.html").exists():
        chapters = {"Sharing": chapters["Sharing"]}
    with ThreadingHTTPServer(("127.0.0.1", 0), partial(Quiet, directory=sys.argv[1])) as server:
        Thread(target=server.serve_forever, daemon=True).start()
        url = f"http://127.0.0.1:{server.server_port}/{root.name}/"
        with sync_playwright() as pw:
            browser = pw.chromium.launch(executable_path=which("chromium"))
            for width in (320, 390, 1280):
                for scripts in (False, True):
                    check(browser, url, chapters, width, scripts)
            browser.close()
        server.shutdown()
