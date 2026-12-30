// Small finite illustrations. Inputs come from the controls below, never the URL.
"use strict";
const range = n => Array.from({length:n}, (_, i) => i);

function select(id, label, items, initial) {
  return `<label>${label}<select id="${id}">${items.map(item => {
    const [value, name] = Array.isArray(item) ? item : [item, item];
    return `<option value="${value}" ${initial === value ? "selected" : ""}>${name}</option>`;
  }).join("")}</select></label>`;
}

function panel(id, title, setup) {
  const root = document.getElementById(id);
  if (!root) return;
  function start() {
    root.innerHTML = `<header><span class="caption">${title}</span>
      <button class="reset" aria-label="Reset ${title}">Reset</button></header><div></div>`;
    const reset = root.querySelector("button");
    reset.onclick = () => { start(); root.querySelector("button").focus(); };
    setup(root.lastElementChild, key => root.querySelector("#" + key));
  }
  start();
  root.hidden = false;
}

function diagram(height, label, drawing) {
  return `<div class="diagram"><svg viewBox="0 0 280 ${height}" role="img" aria-label="${label}"
    text-anchor="middle" fill="white">${drawing}</svg></div>`;
}

panel("loop", "Test a wire", (box, get) => {
  box.innerHTML = `<div class="controls">
    ${select("gate", "Gate", [["flip","Flip"],["hold","Copy"],["one","Always 1"]])}
    ${select("bit", "Proposed bit", [0,1])}</div>
    <div id="wire"></div><div class="controls"><button id="tick">Add memory</button></div>
    <div class="result" role="status" id="ticks"></div>`;
  let history;
  function step(x) {
    return get("gate").value === "one" ? 1 : get("gate").value === "flip" ? 1-x : x;
  }
  function paint() {
    const x = history.at(-1), y = step(x), ticks = history.length-1;
    get("wire").innerHTML = diagram(126, `Input ${x}, output ${y}. ${ticks ? "Delayed" : "Direct"} loop.`, `
      <path d="M38 39H242V100H38Z" fill="none" stroke="#bfe6d5" stroke-width="2"/>
      <path d="M218 33l10 6-10 6M32 70l6-10 6 10"/>
      <circle cx="38" cy="39" r="18"/><circle cx="242" cy="39" r="18"/>
      <rect x="90" y="19" width="100" height="40" rx="8" fill="#ffda78"/>
      <g fill="#133936"><text x="38" y="44">${x}</text><text x="242" y="44">${y}</text>
      <text x="140" y="44">${get("gate").selectedOptions[0].text}</text></g>
      <rect x="68" y="82" width="144" height="35" fill="#0c4641"/>
      <text x="140" y="105">${ticks ? "Store next bit" : "Same wire?"}</text>`);
    get("tick").textContent = ticks ? "Tick again" : "Add memory & tick";
    get("ticks").textContent = ticks
      ? `Tick ${ticks} · ${history.join(" → ")}. ${x === y ? "Stable now." :
         x === history[0] ? "Back at the start, but the next tick changes it." : "Still changing."}`
      : `${x} → ${y}. ${x === y ? "Both ends agree." : "One wire cannot carry both labels."}`;
  }
  box.onchange = () => { history = [Number(get("bit").value)]; paint(); };
  get("tick").onclick = () => { history.push(step(history.at(-1))); paint(); };
  box.onchange();
});

panel("preview", "Lock one default", (box, get) => {
  box.innerHTML = `<div class="controls">
    ${select("length", "Requests", range(8), 5)}
    ${select("seen", "Preview length", range(6), 2)}</div>
    Tap a visible bit to change it. A ? is still hidden.
    <div class="bits" id="word"></div>
    <div class="controls"><button id="zero">Lock 0</button><button id="one">Lock 1</button></div>
    <div class="controls" id="finish" hidden><button id="oppose">Oppose every time</button>
    <button id="match">Match every time</button></div>
    <div class="result" id="score" role="status"></div>`;
  let prefix, n, chosen;
  function draw(bits) {
    get("word").innerHTML = range(n).map(i => {
      if (chosen === undefined && i < prefix.length)
        return `<button aria-label="Request ${i+1}, ${bits[i]}">${bits[i]}</button>`;
      return `<span>${bits[i] ?? "?"}</span>`;
    }).join("");
    get("word").querySelectorAll("button").forEach((button, i) => {
      button.onclick = () => {
        prefix[i] ^= 1;
        button.textContent = prefix[i];
        button.setAttribute("aria-label", `Request ${i+1}, ${prefix[i]}`);
      };
    });
  }
  function begin() {
    n = Number(get("length").value);
    const k = Math.min(n, Number(get("seen").value));
    get("seen").replaceChildren(...range(n+1).map(i => new Option(i, i, false, i === k)));
    prefix = range(k).map(i => i%2);
    get("score").textContent = `${k} visible, ${n-k} hidden. Pick a default before completing the word.`;
    draw(prefix);
  }
  function finish(bit) {
    const word = prefix.concat(Array(n-prefix.length).fill(bit));
    draw(word);
    const misses = word.filter(b => b !== chosen).length;
    const base = 2*n+1, best = base + Math.min(misses, n-misses);
    get("score").innerHTML = `Locked ${chosen} · ${n+1} banks + ${n} default instructions + ${misses} corrections
      = <b>${base+misses}</b>. Best fixed bill ${best}. <b>Regret ${base+misses-best}.</b>`;
    get("finish").hidden = true;
    get("score").tabIndex = -1;
    get("score").focus();
  }
  function lock(bit) {
    chosen = bit;
    box.querySelectorAll("select, #one, #zero").forEach(el => el.disabled = true);
    draw(prefix);
    if (prefix.length === n) return finish(bit);
    get("score").textContent = `Locked ${bit}. Complete the last ${n-prefix.length} requests.`;
    get("finish").hidden = false;
    get("oppose").focus();
  }
  get("zero").onclick = () => lock(0);
  get("one").onclick = () => lock(1);
  get("oppose").onclick = () => finish(1-chosen);
  get("match").onclick = () => finish(chosen);
  box.onchange = begin;
  begin();
});

panel("recipes", "Follow the products", (box, get) => {
  box.innerHTML = `<div class="controls">
    ${select("recipe","First machine",[["reuse","Reuse x²"],["copy","Copy x²"],["cube","Via x³"],["fourth","Via x⁴"]])}
    ${select("input","Input x",[0,1,2,3],2)}
    ${select("observe","Receipts",[["keep","Keep numbers"],["blank","Blank slips"],["drop","Discard"]])}
    </div><div class="pair" id="machines" role="status"></div>`;
  function machine(kind) {
    const x = Number(get("input").value);
    // Each pair indexes the input (0) or an already computed product.
    const [title, ...pairs] = {
      reuse: ["Reuse x²", [0,0],[1,1]],
      copy: ["Copy x²", [0,0],[0,0],[1,2]],
      cube: ["Via x³", [0,0],[1,0],[2,2]],
      fourth: ["Via x⁴", [0,0],[1,1],[1,2]]
    }[kind];
    const points = kind === "copy" ? [[140,23],[70,96],[210,96],[140,169]]
      : [[140,23],[140,96],[140,169],[140,242]];
    const values = [x], steps = [];
    let wires = "", nodes = "";
    pairs.forEach(([a,b], i) => {
      const [cx,cy] = points[i+1];
      [a,b].forEach((source, side) => {
        const [sx,sy] = points[source];
        const offset = side ? 14 : -14;
        const bend = cy-sy > 80 ? (side ? 259 : 21) : sx+offset;
        wires += `<path d="M${sx+offset} ${sy+16} Q${bend} ${(sy+cy)/2} ${cx+offset} ${cy-17}"
          fill="none" stroke="#bfe6d5" stroke-width="2.5"/>`;
      });
      const product = values[a]*values[b];
      steps.push(`${values[a]} × ${values[b]} = ${product}`);
      values.push(product);
      nodes += `<rect x="${cx-55}" y="${cy-17}" width="110" height="34" rx="7" fill="#ffda78"/>
        <text x="${cx}" y="${cy+5}" fill="#133936">${i+1} · ${product}</text>`;
    });
    const mode = get("observe").value;
    const slips = mode === "drop" ? [] : values.slice(1).map(v => mode === "blank" ? "□" : v);
    return `<div><strong>${title}</strong>
      ${diagram(points[pairs.length][1]+25, title + ". " + steps.join(". "),
        wires + '<text x="140" y="28">x = ' + x + '</text>' + nodes)}
      <div class="result"><b>Order</b><br>${steps.join("<br>")}<br>
      <b>Stored</b> ${pairs.length} · <b>Dense</b> ${pairs.length === 2 ? 14 : 27}<br>
      <b>Receipts</b> ${slips.join(", ") || "none"}<br><b>Count</b> ${slips.length}</div></div>`;
  }
  box.onchange = () => {
    const first = get("recipe").value;
    const other = {reuse:"copy", copy:"reuse", cube:"fourth", fourth:"cube"}[first];
    get("machines").innerHTML = machine(first) + machine(other);
  };
  box.onchange();
});
