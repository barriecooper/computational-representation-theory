"""CRT module census. Run from a Git checkout. No third-party dependencies."""
import argparse
from collections import Counter, defaultdict
from functools import lru_cache
import json
from pathlib import Path
import re
import subprocess
import tarfile

ROOT = "CRT"
EX = "CRT.Examples."
CTRL = "CRT.Controls."
HEADER = re.compile(r"(public )?(meta )?import (all )?([\w.]+)")


def require(ok, message):
    if not ok:
        raise ValueError(message)


def imports(text):
    """Restricted to the module headers in this tree. Reject exotic import syntax."""
    depth = 0
    module = False
    for row in text.splitlines():
        clean = ""
        while row:
            if depth:
                mark = re.search(r"/-|-/", row)
                if not mark:
                    break
                depth += 1 if mark[0] == "/-" else -1
                row = row[mark.end():]
            else:
                mark = re.search(r"/-|--", row)
                if not mark:
                    clean += row
                    break
                clean += row[:mark.start()] + " "
                if mark[0] == "--":
                    break
                depth = 1
                row = row[mark.end():]
        line = " ".join(clean.split())
        if not line:
            continue
        if line == "module" and not module:
            module = True
            continue
        match = HEADER.fullmatch(line)
        if not match:
            require("import" not in line.split() and line != "prelude", line)
            break
        public, meta, all_data, name = match.groups()
        yield name, (bool(public) or not module, bool(meta), bool(all_data))
    require(depth == 0, "open header comment")


def census(sources):
    graph = {}
    for name, source in sources.items():
        graph[name] = set(imports(source))
    names = set(graph)
    require(ROOT in names, "missing aggregate")
    for m, edges in graph.items():
        for n, flags in edges:
            if n == ROOT or n.startswith(ROOT + "."):
                require(n in names, f"{m} imports missing {n}")
    return graph


def sources(revision):
    root = subprocess.check_output(["git", "rev-parse", "--show-toplevel"], text=True).strip()
    def git(*args):
        return subprocess.check_output(["git", "-C", root, *args])
    sha = git("rev-parse", "--verify", revision + "^{commit}").decode().strip()
    src = {}
    args = ["git", "-C", root, "archive", sha, "lean/CRT.lean", "lean/CRT"]
    with subprocess.Popen(args, stdout=subprocess.PIPE) as process:
        with tarfile.open(fileobj=process.stdout, mode="r|") as archive:
            for f in archive:
                if f.isfile() and f.name.endswith(".lean"):
                    name = f.name[5:-5].replace("/", ".")
                    require(name not in src, name)
                    src[name] = archive.extractfile(f).read().decode()
        require(process.wait() == 0, "git archive failed")
    tracked = git("ls-tree", "-r", "--name-only", sha, "lean/CRT.lean", "lean/CRT")
    expected = {p[5:-5].replace("/", ".") for p in tracked.decode().splitlines()
                if p.endswith(".lean")}
    require(set(src) == expected, "archive and tracked files differ")
    return sha, src


def closure(adj):
    active = set()

    @lru_cache(None)
    def visit(m):
        require(m not in active, f"cycle at {m}")
        active.add(m)
        result = {m}
        for n in adj[m]:
            result.update(visit(n))
        active.remove(m)
        return frozenset(result)
    return visit


def reverse(adj):
    result = {m: set() for m in adj}
    for m, deps in adj.items():
        for n in deps:
            result[n].add(m)
    return result


def graphs(graph):
    def edges(public):
        return {m: {n for n, f in deps if n in graph and (not public or f[0])}
                for m, deps in graph.items()}
    all_edges, exported = edges(False), edges(True)
    reach = closure(all_edges)
    require(reach(ROOT) == graph.keys(), f"unreachable {graph.keys() - reach(ROOT)}")
    return all_edges, exported, reach


def inventory(path, graph, sha):
    data = json.loads(path.read_text())
    require(data["revision"] == sha, "inventory revision mismatch")
    require(not data["omitted"] and set(data["generated"]) == graph.keys(),
            "incomplete or extra inventory")
    return sum(data["generated"].values())


def metadata(path, graph):
    compiled = {}
    counts = Counter()
    references = Counter()
    with path.open() as stream:
        for row in stream:
            tag, *fields = row.rstrip("\n").split("\t")
            if tag == "M":
                m, = fields
                require(m not in compiled, m)
                compiled[m] = set()
            elif tag == "I":
                m, n, *bits = fields
                require(len(bits) == 3 and set(bits) <= {"true", "false"}, row)
                compiled[m].add((n, tuple(b == "true" for b in bits)))
            elif tag == "D":
                m, _, private = fields
                counts[m] += 1
            elif tag == "R":
                m, _, n, _ = fields
                references[m, n] += 1
            else:
                raise ValueError(row[:200])
    owners = {n for n in compiled if n == ROOT or n.startswith(ROOT + ".")}
    require(owners == graph.keys(), "compiled CRT inventory mismatch")
    for m in graph:
        got = {(n, f) for n, f in compiled[m] if n != "Init"}
        require(got == graph[m], f"{m}: {got ^ graph[m]}")
    return compiled, counts, references


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rev", default="HEAD")
    parser.add_argument("--metadata", type=Path)
    parser.add_argument("--inventory", type=Path)
    parser.add_argument("--json", type=Path, help="all entries and edges")
    parser.add_argument("entries", nargs="*")
    args = parser.parse_args()
    sha, src = sources(args.rev)
    graph = census(src)
    adj, exported, reach = graphs(graph)
    public = closure(exported)
    rev = reverse(adj)
    users = closure(rev)
    body = sorted(graph.keys() - {ROOT})
    print(sha, "including root", len(graph), "direct root", len(adj[ROOT]),
          "publicly reachable", len(public(ROOT)), "body edges", sum(len(adj[m]) for m in body))
    print("examples, controls, leaves", sum(m.startswith(EX) for m in body),
          sum(m.startswith(CTRL) for m in body), sum(not rev[m] - {ROOT} for m in body))
    print("body import modes", Counter(f for m in body for _, f in graph[m]))
    if args.inventory:
        print("indexed", inventory(args.inventory, graph, sha))
    if args.metadata:
        compiled, counts, refs = metadata(args.metadata, graph)
        upstream = closure({m: {n for n, _ in deps if n in compiled}
                            for m, deps in compiled.items()})
        print("headers agree, CRT constants", sum(counts.values()))
    rows = {}
    for m in sorted(graph):
        row = dict(imports=sorted(graph[m]), direct=sorted(adj[m]), clients=sorted(rev[m]),
                   closure=sorted(reach(m)), public=sorted(public(m)), users=sorted(users(m)),
                   external=sorted({n for k in reach(m) for n, _ in graph[k] if n not in graph}))
        if args.metadata:
            row.update(upstream=sorted(upstream(m) - graph.keys()), constants=counts[m],
                       references={n: refs[m, n] for n in sorted(reach(m)) if refs[m, n]})
        rows[m] = row
        if m.startswith((EX, CTRL)) or m == ROOT:
            continue
        for n in sorted(adj[m]):
            if n.startswith((EX, CTRL)):
                print("crossing", m, "->", n)
    for key in ("closure", "users", "clients", "direct"):
        print(key, [(m, len(rows[m][key])) for m in
                    sorted(body, key=lambda m: -len(rows[m][key]))[:5]])
    for m in args.entries:
        print(m, {k: len(v) for k, v in rows[m].items() if isinstance(v, list)})
        print("imports", rows[m]["imports"])
    if args.json:
        args.json.write_text(json.dumps(dict(revision=sha, modules=rows), indent=1) + "\n")


if __name__ == "__main__":
    main()
