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
    root.setAttribute("aria-label", title);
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

// All operands in these controls are small integers.
function fraction(n, d=1) {
  if (d <= 0) throw new RangeError("Use a positive denominator");
  let a = Math.abs(n), b = d;
  while (b) [a,b] = [b,a%b];
  return (n < 0 ? "−" : "") + Math.abs(n)/a + (d === a ? "" : "/" + d/a);
}

function vertex(x, y, name) {
  return `<circle cx="${x}" cy="${y}" r="16" fill="#ffda78"/>
    <text x="${x}" y="${y+5}" fill="#133936">${name}</text>`;
}

panel("rises", "Walk the triangle", (box, get) => {
  box.innerHTML = `<div class="controls">
    ${select("origin","Height at 0",[-2,0,5],0)}
    ${select("rise","Rise 2 → 0",[-4,-3,-2,-1,0,1],-2)}
    ${select("extra","Test 0 → 2",[["off","No edge"],3,4])}</div>
    <div id="triangle"></div><div class="result" id="closure" role="status"></div>`;
  box.onchange = () => {
    const h = Number(get("origin").value), c = Number(get("rise").value), d = get("extra").value;
    const test = d === "off" ? "" : `<path d="M38 160 Q140 248 242 160" stroke="#ffda78"
      stroke-width="2" stroke-dasharray="5 4" fill="none"/><path d="M222 169l14-4-6 13"/>
      <text x="140" y="191">Test +${d}</text>`;
    get("triangle").innerHTML = diagram(d === "off" ? 178 : 218,
      `0 to 1 rise 1, 1 to 2 rise 2, 2 to 0 rise ${c}. Test edge ${d}.`, `
      <path d="M38 144L140 42L242 144Z" stroke="#bfe6d5" stroke-width="2" fill="none"/>
      <path d="M113 61l14-6-6 14M158 68l-6-14 14 6M77 138l-12 6 12 6"/>
      <text x="70" y="85">+1</text><text x="210" y="85">+2</text>
      <text x="140" y="133">${fraction(c)}</text>${test}
      ${vertex(38,144,0)}${vertex(140,42,1)}${vertex(242,144,2)}
      <text x="38" y="117">h=${h}</text><text x="140" y="18">h=${h+1}</text>
      <text x="242" y="117">h=${h+3}</text>`);
    get("closure").textContent = `Walk ${h} → ${h+1} → ${h+3} → ${h+3+c}. Triangle ${c === -3 ? "closes" : "fails"}.
      Defect ${fraction(3+c)}.` + (d === "off" ? "" : ` Direct test ${d === "3" ? "passes" : "fails"} (need 3).`);
  };
  box.onchange();
});

panel("repair", "Spread the defect", (box, get) => {
  box.innerHTML = `<div class="controls">
    ${select("lengthB","Closing length b",[1,2,3,4,[0,"0 · test"]])}
    ${select("defect","Total defect s",[-1,0,1,2,3],1)}</div>
    <div id="allocation"></div><div class="result" id="prices" role="status"></div>`;
  box.onchange = () => {
    const b = Number(get("lengthB").value), s = Number(get("defect").value), total = b+2;
    if (!b) {
      get("allocation").replaceChildren();
      get("prices").textContent = "Stop. Lengths must be positive. A zero length makes the energy division undefined.";
      return;
    }
    const values = [1,1,b].map(length => fraction(length*s,total));
    const labels = ["0 → 1","1 → 2","2 → 0"];
    const bars = values.map((value,i) => {
      const y = 47+35*i;
      return `<text x="30" y="${y}">${labels[i]}</text>
        <rect x="68" y="${y-12}" width="${158*Math.abs(s)*(i===2?b:1)/total/2}" height="12" rx="3" fill="#ffda78"/>
        <text x="251" y="${y}">${value}</text>`;
    });
    get("allocation").innerHTML = diagram(133, "Signed residuals " + values.join(", "), `
      <text x="140" y="18">Residuals · bars show size</text>${bars.join("")}`);
    get("prices").innerHTML = `Rises 1, 2, ${fraction(s-3)}. Total length ${total}.<br>
      <b>Rate ${fraction(Math.abs(s),total)} · Energy ${fraction(s*s,total)}</b><br>
      Attaining heights 0, ${fraction(total-s,total)}, ${fraction(3*total-2*s,total)}.`;
  };
  box.onchange();
});

panel("paths", "Send a signal", (box, get) => {
  box.innerHTML = `<div class="controls">
    ${select("parameter","Parameter a",[[1,"1"],[0,"0"],[2,"1/2"],[4,"1/4"],[8,"1/8"],[-4,"−1/4"]])}
    ${select("position","Put −a on",[["last","2 → 3"],["first","0 → 2"]])}</div>
    <div id="diamond"></div><div class="result" id="signals" role="status"></div>
    <div class="controls">${select("coefficient","Send coefficient u along 2 → 3",[-8,-4,-2,-1,0,1,2,4,8],1)}</div>
    <div class="result" id="lift" role="status"></div>`;
  box.onchange = () => {
    // Signed reciprocal codes with a separate zero. Never take a reciprocal of zero.
    const code = Number(get("parameter").value), d = Math.abs(code) || 1, p = Math.sign(code);
    const moved = get("position").value === "first";
    const first = moved ? fraction(-p,d) : "1", last = moved ? "1" : fraction(-p,d);
    const u = Number(get("coefficient").value);
    get("diamond").innerHTML = diagram(192, `Top weights 1, 1. Bottom weights ${first}, ${last}.`, `
      <path d="M26 96L140 24L254 96L140 168Z" stroke="#bfe6d5" stroke-width="2" fill="none"/>
      <path d="M101 42l14-2-8 12M168 35l8 13-14-3M101 150l14 2-8-12M168 157l8-13-14 3"/>
      ${vertex(26,96,0)}${vertex(140,24,1)}${vertex(254,96,3)}${vertex(140,168,2)}
      <text x="68" y="46">1</text><text x="212" y="46">1</text>
      <text x="68" y="164">${first}</text><text x="212" y="164">${last}</text>
      <text x="140" y="88">Upper · 1</text><text x="140" y="113">Lower · ${fraction(-p,d)}</text>`);
    get("signals").innerHTML = `Equal sum <b>${fraction(d-p,d)}</b> · Weighted sum <b>0</b><br>
      Last arrow <b>${last}</b> · Accessible positions <b>${p ? 9 : 8}</b>`;
    const numerator = moved ? u*d : -u*p;
    get("lift").textContent = `Entry (3,2) = ${fraction(numerator,d)}. ` +
      (numerator === d ? "Unit reached." : !p && !moved ? "No coefficient can make 1." : "Can you make exactly 1?");
  };
  box.onchange();
});
