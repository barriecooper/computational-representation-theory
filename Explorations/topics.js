// Keep the page in the query string so refresh and Back work without a server router.
const query = document.querySelector("#query");
const hits = document.querySelector("#hits");
const statusLine = document.querySelector("#status");
const pager = document.querySelector("#pager");
const previous = document.querySelector("#previous");
const next = document.querySelector("#next");
const size = 30;
let page = 1;
let rows;

function element(tag, text) {
  const item = document.createElement(tag);
  item.textContent = text;
  return item;
}

function definingImport(li, owner, name) {
  const line = element("code", "import " + owner);
  const copy = element("button", "Copy import");
  copy.type = "button";
  copy.setAttribute("aria-label", "Copy import for " + name);
  const feedback = element("small", "");
  feedback.setAttribute("role", "status");
  copy.onclick = async () => {
    try {
      await navigator.clipboard.writeText(line.textContent);
      feedback.textContent = "Copied";
    } catch {
      const range = document.createRange();
      range.selectNodeContents(line);
      const selection = window.getSelection();
      selection.removeAllRanges();
      selection.addRange(range);
      feedback.textContent = "Selected. Use your device’s copy command.";
    }
  };
  li.append(element("small", "Defining import"), line, copy, feedback);
}

function words(text) {
  return text.match(/[\p{L}\p{N}_]+/gu) || [];
}

// Match these questions to the existing ranked searches, including both cycle prices.
const aliases = new Map([
  ["how much does repair cost", "repair cost"],
  ["can two outputs share multiplications", "share multiplications"]
]);

function render() {
  hits.replaceChildren();
  pager.hidden = true;
  const input = query.value.trim().toLowerCase();
  const text = aliases.get(input.replace(/\?$/, "")) ?? input;
  if (!text) {
    statusLine.textContent = "Search by a phenomenon or browse the reading paths below.";
    return;
  }
  const terms = text.split(/\s+/);
  // A full name is unambiguous. Rank only the words the guide actually covers.
  const exact = rows.filter(row => row.owner && row.name === query.value.trim());
  const tokens = words(text);
  const direct = [];
  const other = [];
  const covers = key => terms.every(term =>
    key.includes(term) || key.includes(term.replaceAll("-", " ")));
  if (!exact.length) {
    for (const row of rows) {
      if (row.question && tokens.length && tokens.every(word => row.question.has(word))) direct.push(row);
      else if (covers(row.key)) other.push(row);
    }
  }
  const matches = exact.length ? exact : direct.concat(other);
  const count = matches.length;
  if (!count) {
    statusLine.textContent = "No results. Try fewer words or use the name search below.";
    return;
  }
  const pages = Math.ceil(count / size);
  page = Math.min(page, pages);
  const start = (page - 1) * size;
  const end = Math.min(start + size, count);
  statusLine.textContent = `${start+1}–${end} of ${count} results · Page ${page} of ${pages}`;
  hits.start = start + 1;
  for (const row of matches.slice(start, end)) {
    const li = element("li", "");
    const link = element("a", row.name);
    link.href = row.url;
    li.append(link, element("small", row.context));
    if (row.route) {
      const guide = element("a", row.route[0]);
      guide.href = row.route[2];
      li.append(guide, element("p", row.route[1]));
    }
    if (row.summary) li.append(element("p", row.summary));
    if (row.owner) definingImport(li, row.owner, row.name);
    hits.append(li);
  }
  previous.disabled = page === 1;
  next.disabled = page === pages;
  pager.hidden = pages === 1;
}

function restore() {
  const params = new URLSearchParams(location.search);
  query.value = params.get("q") || "";
  page = Math.max(1, parseInt(params.get("page"), 10) || 1);
  render();
  if (history.state?.result) {
    const link = [...hits.querySelectorAll("a")].find(a => a.href === history.state.result);
    link?.focus();
  }
}

function save(method) {
  const url = new URL(location.href);
  if (query.value.trim()) url.searchParams.set("q", query.value);
  else url.searchParams.delete("q");
  if (page > 1) url.searchParams.set("page", page);
  else url.searchParams.delete("page");
  history[method](null, "", url);
}

function turn(step) {
  page += step;
  render();
  save("pushState");
  hits.querySelector("a").focus();
}

async function start() {
  try {
    const response = await fetch("topics.json");
    if (!response.ok) throw Error(response.status);
    const data = await response.json();
    rows = data.map(([name, url, doc, context, signature, owner, route]) => ({
      name, url, context, owner, route, summary: (doc || signature).slice(0, 260),
      question: route && new Set(words(route.slice(0, 2).join(" ").toLowerCase())),
      key: [name, doc, context, signature, ...(route || []).slice(0, 2)].join(" ").toLowerCase()
    }));
  } catch {
    statusLine.textContent = "The index could not load. Reload over HTTP or browse the module links below.";
    query.disabled = true;
    return;
  }
  query.addEventListener("input", () => {
    page = 1;
    render();
    save("replaceState");
  });
  hits.addEventListener("click", event => {
    if (event.target.href) history.replaceState({result: event.target.href}, "");
  });
  previous.onclick = () => turn(-1);
  next.onclick = () => turn(1);
  window.addEventListener("popstate", restore);
  window.addEventListener("pageshow", e => { if (e.persisted) restore(); });
  if (query.value && !location.search) query.dispatchEvent(new Event("input"));
  else restore();
}
start();
