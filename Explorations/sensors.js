// All decisions compare integer ratios. Only the width of a bar uses a decimal.
(() => {
  const get = id => document.getElementById(id);
  const radio = name => document.querySelector('input[name="' + name + '"]:checked').value;
  const select = (name, value) => {
    document.querySelector('input[name="' + name + '"][value="' + value + '"]').checked = true;
  };
  const names = {fine: "Fine", noisy: "Noisy", none: "Abstain"};
  const gcd = (a, b) => b ? gcd(b, a % b) : a;
  function fraction(n, d) {
    const g = gcd(n, d);
    return d === g ? String(n / g) : (n / g) + "/" + (d / g);
  }

  // Given a positive reading, try all five answers in half units.
  function compare(rule, lottery, weight) {
    const [wrong, right] = weight.split("/").map(Number);
    const total = wrong + right;
    const costs = [-2, -1, 0, 1, 2].map(z =>
      right * (2 - z) ** 2 + wrong * (-2 - z) ** 2);
    const least = Math.min(...costs);
    const code = costs.indexOf(least) - 2;
    const losses = {
      fine: rule === "free" ? [0, 1] : lottery ? [5, 6] : [1, 1],
      noisy: [least, 4 * total],
      none: [1, 1]
    };
    const winners = Object.keys(losses).filter(id => {
      const [a, b] = losses[id];
      return Object.values(losses).every(([c, d]) => a * d <= c * b);
    });
    return {losses, winners, code, error: fraction(wrong, total)};
  }

  let prediction;
  let key = 0;
  const buttons = Array.from({length: 8}, (_, i) => {
    const button = document.createElement("button");
    button.type = "button";
    button.addEventListener("click", () => {
      key = i;
      render();
    });
    get("addresses").append(button);
    return button;
  });

  function inspect(rule, lottery, code) {
    const plan = radio("inspect");
    const fine = plan === "fine";
    const ticket = fine && lottery;
    get("branches").hidden = !ticket;
    const scan = fine && (rule === "free" || ticket && radio("branch") === "scan");
    const single = fine && rule !== "free" && !ticket;
    // One illustrative state. Each plan receives only its own paid answers.
    const sign = i => i === 1 || i === 3 ? -1 : 1;
    const paid = scan ? [0, 1, 2, 3, 4, 5] : single ? [key] : plan === "noisy" ? [7] : [];
    const values = paid.map(sign);
    buttons.forEach((button, i) => {
      const label = i < 6 ? "X" + (i + 1) : i === 6 ? "N" : "C";
      const available = fine ? i < 7 : plan === "noisy" && i === 7;
      const j = paid.indexOf(i);
      const token = j >= 0 ? (values[j] > 0 ? "+1" : "−1") : available ? "?" : "×";
      button.className = j >= 0 ? "read" : available ? "unread" : "out";
      button.disabled = !single || i === 7;
      button.textContent = label + "\n" + token;
      button.setAttribute("aria-label", label + (j >= 0 ? " observed " + token :
        available ? " unread" : " unavailable"));
    });
    get("hint").textContent = single ? "Choose a key for a fresh one-read plan. The other answers stay hidden." :
      scan ? "Read all six coin signs. The noise key stays closed." :
      ticket ? "Keep the fine package. This ticket reads nothing." :
      plan === "none" ? "No package bought." : "Only the supplied product can be read.";
    const answer = scan ? values.reduce((x, y) => x * y, 1) :
      plan === "noisy" ? code * values[0] / 2 : 0;
    const output = answer === 0 ? "0" : answer === 0.5 ? "+1/2" : "+1";
    get("observation").textContent = (single ?
      "Read " + (key === 6 ? "N" : "X" + (key + 1)) + " = " +
        (values[0] > 0 ? "+1" : "−1") + ". Flip unread X" +
        (key === 5 ? 5 : 6) + " and the target changes sign. " :
      scan ? "Two minus signs cancel. " : plan === "noisy" ? "Read C = +1. " : "") + "Return " + output + ".";
    const bill = rule === "free" ? "3 to buy. Decoding and return included." :
      "3 to buy + " + paid.length + " to read + 1 to answer = " + (4 + paid.length) +
      (ticket ? " this run. Mean bill 5." : " units.");
    get("bill").textContent = plan === "none" ? "0 units. No read or emission charge." : bill;
  }

  function render() {
    const rule = radio("rule");
    const mean = rule === "mean";
    const lottery = mean && get("seed").checked;
    const weight = mean ? radio("weight") : "1/3";
    const {losses, winners, code, error} = compare(rule, lottery, weight);
    get("options").hidden = !mean;
    get("terms").textContent = (mean ? "At most one executed read on average. " :
      rule === "free" ? "All decoding and return included. " : "At most one read on any path. ") +
      "Error probability " + error + (mean ? "." : " (original law).");
    get("winner").textContent = winners.length === 3 ? "All three choices tie" :
      winners.length === 2 ? "Fine and noisy tie" : names[winners[0]] + " wins";
    for (const row of document.querySelectorAll(".score")) {
      const [n, d] = losses[row.dataset.id];
      row.classList.toggle("best", winners.includes(row.dataset.id));
      row.querySelector("b").textContent = fraction(n, d);
      row.querySelector("span").style.setProperty("--fill", (100 * n / d) + "%");
    }
    get("reason").textContent = (rule === "free" ? "Fine can compute the product exactly." :
      lottery ? "Buy fine every time and scan on one ticket in six for loss 5/6." :
      mean ? "Without a seed, a first read on every run leaves nothing for a second." :
      "One fine read always leaves a coin hidden.") + " " +
      (code === 0 ? "At equal odds the best noisy answer is zero." :
        "The best noisy answer is half the observed sign.") +
      (winners.length === 2 ? " Choose either package, not both." : "");
    inspect(rule, lottery, code);
  }

  function open(rule, seed, weight, plan) {
    select("rule", rule);
    select("weight", weight);
    select("branch", "skip");
    select("inspect", plan);
    get("seed").checked = seed;
    key = 0;
    get("prediction").textContent = prediction ?
      "Your original one-read prediction was “" + names[prediction] + "”." :
      "Compare the three plans under the same rule.";
    get("experiment").hidden = false;
    render();
    get("experiment-title").focus({preventScroll: true});
    get("experiment").scrollIntoView();
  }

  document.querySelectorAll("[data-pick]").forEach(link => {
    link.addEventListener("click", e => {
      e.preventDefault();
      prediction = link.dataset.pick;
      open("worst", false, "1/3", prediction);
    });
  });
  document.querySelectorAll("[data-rule]").forEach(link => {
    link.hidden = false;
    link.addEventListener("click", e => {
      e.preventDefault();
      const next = link.dataset.rule;
      open(next === "free" ? "free" : "mean", next !== "free", next === "switch" ? "5/11" : "1/3", "fine");
    });
  });
  get("experiment").addEventListener("change", render);
  get("reset").addEventListener("click", () => {
    prediction = null;
    get("experiment").hidden = true;
    document.querySelector("[data-pick]").focus({preventScroll: true});
    get("choice").scrollIntoView();
  });
})();
