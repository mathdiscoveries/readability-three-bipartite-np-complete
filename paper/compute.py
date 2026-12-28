"""Hermetic exact computation and verification script for the paper
`readability-three-bipartite-np-complete`.

Pure Python standard library only. Zero floating-point arithmetic, zero reads
of any manuscript or manifest file, deterministic integer/set verification of:
  1. The 38-state rooted-tree automaton and 4-step elimination ladder to G53
     (plus independent backtracking enumeration of all 4,672 valid partitions
     of the 20-edge tree G53 and exact checks on D, T61, T32, and 2 * G53).
  2. Exhaustive truth-table verification of all 20 gadget mode configurations
     (Mode Dichotomy, Hub/Inverter 2/4, Fan-Out 4/8, Clause 7/8).
  3. The 8-vertex C4-containing twin-free graph W, showing that Theorem 7
     (necessity) needs C4-freeness (exhaustive 3^11 search: 0 good partitions
     despite an explicit length-3 labeling), and the cycle C6 with partition
     (2,1,1,2,1,1), on which the 3-layer construction in the proof of Theorem 8
     produces 2 false overlaps (r(C6) = 2, so C6 is no counterexample to a
     theorem). Theorem numbers follow the paper; "Theorem 1" in older comments
     meant the characterization, Theorems 7-8.
  4. End-to-end exact construction of red(Phi, g) = G(connectify(Phi), ceil(g/8))
     across SAT and UNSAT 3-CNF benchmarks at g in {8, 9, 16}, verifying
     connectedness, bipartiteness, twin-freeness, Delta <= 4, exact BFS girth,
     the polynomial vertex bound 32000 * m * (m + g), explicit completeness
     partitions + Conditions (1)-(4), explicit 3-layer length-3 overlap
     labelings, and exhaustive all-pairs (V_s x V_p) string overlap checking.
"""

from __future__ import annotations

from collections import deque
import itertools
import json

try:
    from ouropen_emit import Emitter, format_tex_int
except ImportError:
    # Standalone fallback: `python -I compute.py` runs without the paper
    # toolchain on the path and writes the same numbers.json schema.

    def format_tex_int(n: int) -> str:
        """Format an integer with LaTeX comma grouping above four digits."""
        sign = "-" if n < 0 else ""
        digits = str(abs(n))
        if len(digits) <= 4:
            return sign + digits
        groups = []
        while digits:
            groups.append(digits[-3:])
            digits = digits[:-3]
        return sign + "{,}".join(reversed(groups))

    class Emitter:
        """Minimal stand-in for ouropen_emit.Emitter (same output schema)."""

        def __init__(self, out_path: str | None = None) -> None:
            self.out_path = out_path or "numbers.json"
            self.values: dict[str, dict[str, object]] = {}
            self.tables: dict[str, str] = {}
            self.checks: list[dict[str, object]] = []

        def emit(self, key: str, value, *, note: str = "", **kwargs):
            if key in self.values:
                raise ValueError(f"duplicate key: {key!r}")
            self.values[key] = {
                "key": key,
                "raw": str(value),
                "tex": kwargs.get("tex")
                or (format_tex_int(value) if isinstance(value, int) else str(value)),
                "note": note,
            }
            return value

        def emit_ratio(self, key: str, numerator: int, denominator: int, *,
                       sep: str = " of ", note: str = "", **kwargs):
            tex = f"{format_tex_int(numerator)}{sep}{format_tex_int(denominator)}"
            self.emit(key, f"{numerator}/{denominator}", tex=tex, note=note)
            return (numerator, denominator)

        def emit_table(self, key: str, latex_rows: str) -> str:
            if key in self.tables:
                raise ValueError(f"duplicate table key: {key!r}")
            self.tables[key] = latex_rows
            return latex_rows

        def check(self, name: str, condition: bool, detail: str = "") -> None:
            ok = bool(condition)
            self.checks.append({"name": name, "ok": ok, "detail": detail})
            if not ok:
                raise AssertionError(f"compute check failed ({name}): {detail}")

        def save(self) -> str:
            payload = {
                "schema": "paper-numbers-v1",
                "values": {k: self.values[k] for k in sorted(self.values)},
                "tables": {k: self.tables[k] for k in sorted(self.tables)},
                "checks": self.checks,
            }
            with open(self.out_path, "w", encoding="utf-8") as fh:
                fh.write(json.dumps(payload, indent=2, sort_keys=True) + "\n")
            return self.out_path


# ---------------------------------------------------------------------------
# 1. Root-state automaton (38 valid states) and elimination ladder

S1_VALS = ("0", "L1", "L2", "C")
S2_VALS = ("0", "L1F", "L1L", "L2", "C")
S3_VALS = ("0", "MF", "ML")


def is_valid_state(s: tuple[str, str, str]) -> bool:
    s1, s2, s3 = s
    if s2 == "L2" and s1 != "0":
        return False
    if s3 == "ML" and s2 != "0":
        return False
    return True


def lift_state(u: tuple[str, str, str]) -> list[tuple[str, str, str]]:
    s1, s2, s3 = u
    out: list[tuple[str, str, str]] = []
    # Colour 1 (E1) on new root edge:
    if s1 != "L2" and s2 != "L2":
        out.append(("L1" if s1 == "0" else "L2", "0", "0"))
    # Colour 2 (E2) on new root edge:
    if s2 != "L2" and s2 != "L1L" and s3 != "ML":
        ns2 = ("L1F" if s1 == "0" else "L1L") if s2 == "0" else "L2"
        out.append(("0", ns2, "0"))
    # Colour 3 (E3) on new root edge:
    if s3 == "0":
        out.append(("0", "0", "MF" if s2 == "0" else "ML"))
    return out


def merge1(a: str, b: str) -> str | None:
    if a == "0":
        return b
    if b == "0":
        return a
    if a in ("L1", "C") and b in ("L1", "C"):
        return "C"
    return None


def merge2(a: str, b: str) -> str | None:
    if a == "0":
        return b
    if b == "0":
        return a
    if a in ("L1F", "C") and b in ("L1F", "C"):
        return "C"
    return None


def merge3(a: str, b: str) -> str | None:
    if a == "0":
        return b
    if b == "0":
        return a
    return None


def merge_states(
    a: tuple[str, str, str], b: tuple[str, str, str]
) -> tuple[str, str, str] | None:
    x = merge1(a[0], b[0])
    y = merge2(a[1], b[1])
    z = merge3(a[2], b[2])
    if x is None or y is None or z is None:
        return None
    cand = (x, y, z)
    return cand if is_valid_state(cand) else None


def lift_set(S: frozenset[tuple[str, str, str]]) -> frozenset[tuple[str, str, str]]:
    out = set()
    for u in S:
        for v in lift_state(u):
            out.add(v)
    return frozenset(out)


def merge_sets(
    *sets: frozenset[tuple[str, str, str]],
) -> frozenset[tuple[str, str, str]]:
    cur = sets[0]
    for nxt in sets[1:]:
        out = set()
        for a in cur:
            for b in nxt:
                m = merge_states(a, b)
                if m is not None:
                    out.add(m)
        cur = frozenset(out)
    return cur


# Rooted trees as nested tuples of child subtrees (root = tuple of children).
LEAF: tuple = ()


def t_lift(t: tuple) -> tuple:
    return (t,)


def t_merge(*ts: tuple) -> tuple:
    out: list = []
    for t in ts:
        out.extend(t)
    return tuple(out)


def tree_size(t: tuple) -> int:
    return 1 + sum(tree_size(c) for c in t)


def tree_to_graph(t: tuple) -> tuple[int, list[tuple[int, int]]]:
    """Build vertex count and edge list (root = 0) matching Spec.RTree."""
    edges: list[tuple[int, int]] = []
    next_v = 1

    def walk(parent: int, node: tuple) -> None:
        nonlocal next_v
        for child in node:
            w = next_v
            next_v += 1
            edges.append((parent, w))
            walk(w, child)

    walk(0, t)
    return next_v, edges


# ---------------------------------------------------------------------------
# 2. Exact graph utilities (integer adjacency lists, BFS girth, twins, labels)


class SimpleGraph:
    def __init__(self, n: int = 0) -> None:
        self.adj: list[list[int]] = [[] for _ in range(n)]
        self._edge_set: set[tuple[int, int]] = set()

    @property
    def n(self) -> int:
        return len(self.adj)

    def add_vertex(self) -> int:
        self.adj.append([])
        return len(self.adj) - 1

    def add_edge(self, u: int, v: int) -> None:
        if u == v:
            raise ValueError(f"self-loop on {u}")
        e = (u, v) if u < v else (v, u)
        if e not in self._edge_set:
            self._edge_set.add(e)
            self.adj[u].append(v)
            self.adj[v].append(u)

    def edges(self) -> list[tuple[int, int]]:
        return sorted(self._edge_set)

    def max_degree(self) -> int:
        return max((len(nb) for nb in self.adj), default=0)

    def is_connected(self) -> bool:
        if self.n == 0:
            return True
        seen = [False] * self.n
        seen[0] = True
        q = deque([0])
        cnt = 1
        while q:
            u = q.popleft()
            for w in self.adj[u]:
                if not seen[w]:
                    seen[w] = True
                    cnt += 1
                    q.append(w)
        return cnt == self.n

    def bipartition(self) -> list[int] | None:
        side = [-1] * self.n
        for s in range(self.n):
            if side[s] != -1:
                continue
            side[s] = 0
            q = deque([s])
            while q:
                u = q.popleft()
                for w in self.adj[u]:
                    if side[w] == -1:
                        side[w] = 1 - side[u]
                        q.append(w)
                    elif side[w] == side[u]:
                        return None
        return side

    def twin_pairs(self, side: list[int]) -> list[tuple[int, int]]:
        buckets: dict[tuple[int, frozenset[int]], int] = {}
        twins: list[tuple[int, int]] = []
        for v in range(self.n):
            key = (side[v], frozenset(self.adj[v]))
            if key in buckets:
                twins.append((buckets[key], v))
            else:
                buckets[key] = v
        return twins

    def exact_girth(self) -> int | None:
        """Exact girth via BFS from every vertex (None if acyclic)."""
        best: int | None = None
        adj = self.adj
        n = self.n
        for s in range(n):
            dist = [-1] * n
            parent = [-1] * n
            dist[s] = 0
            q = deque([s])
            while q:
                u = q.popleft()
                du = dist[u]
                if best is not None and 2 * du + 1 >= best:
                    break
                for w in adj[u]:
                    if dist[w] == -1:
                        dist[w] = du + 1
                        parent[w] = u
                        q.append(w)
                    elif parent[u] != w:
                        cyc = du + dist[w] + 1
                        if best is None or cyc < best:
                            best = cyc
        return best


def check_good_partition(g: SimpleGraph, col: dict[tuple[int, int], int]) -> bool:
    """Verify good-partition Conditions (1)-(4) (Theorems 7-8) directly on an edge partition."""
    n = g.n
    deg1 = [0] * n
    deg2 = [0] * n
    deg3 = [0] * n
    edges = g.edges()
    if len(col) != len(edges):
        return False
    for e in edges:
        c = col[e]
        u, v = e
        if c == 1:
            deg1[u] += 1
            deg1[v] += 1
        elif c == 2:
            deg2[u] += 1
            deg2[v] += 1
        elif c == 3:
            deg3[u] += 1
            deg3[v] += 1
        else:
            return False
    # Condition (3): E3 is a matching.
    if any(d > 1 for d in deg3):
        return False
    # Conditions (1), (2), (4):
    # Note: in a bipartite graph (no odd cycles), every component of a colour
    # class is a star iff no edge has both endpoints of degree >= 2 in that class.
    for (u, v), c in col.items():
        if c == 1:
            if deg1[u] >= 2 and deg1[v] >= 2:
                return False
        elif c == 2:
            if deg2[u] >= 2 and deg2[v] >= 2:
                return False
            if deg2[u] >= 2 and deg1[v] > 0:
                return False
            if deg2[v] >= 2 and deg1[u] > 0:
                return False
        elif c == 3:
            if deg2[u] > 0 and deg2[v] > 0:
                return False
    return True


def root_state_of(
    g: SimpleGraph, root: int, col: dict[tuple[int, int], int]
) -> tuple[str, str, str]:
    def nb(v: int, c: int) -> list[int]:
        return [w for w in g.adj[v] if col[(v, w) if v < w else (w, v)] == c]

    n1 = nb(root, 1)
    n2 = nb(root, 2)
    n3 = nb(root, 3)
    if len(n1) == 0:
        s1 = "0"
    elif len(n1) >= 2:
        s1 = "C"
    else:
        s1 = "L1" if len(nb(n1[0], 1)) == 1 else "L2"

    if len(n2) == 0:
        s2 = "0"
    elif len(n2) >= 2:
        s2 = "C"
    else:
        u = n2[0]
        if len(nb(u, 2)) >= 2:
            s2 = "L2"
        else:
            s2 = "L1F" if len(nb(u, 1)) == 0 else "L1L"

    if len(n3) == 0:
        s3 = "0"
    else:
        u = n3[0]
        s3 = "MF" if len(nb(u, 2)) == 0 else "ML"

    return (s1, s2, s3)


def enumerate_tree_partitions_direct(t: tuple) -> dict[tuple[str, str, str], int]:
    """Independent backtracking enumeration of ALL valid Conditions (1)-(4)
    partitions of a rooted tree t, counting partitions by exact root state.
    Does NOT use lift/merge transition tables."""
    n, edges = tree_to_graph(t)
    g = SimpleGraph(n)
    for u, v in edges:
        g.add_edge(u, v)
    ordered = g.edges()
    m = len(ordered)
    deg = [[0] * n for _ in range(4)]  # deg[c][v]
    nbrs: list[list[list[int]]] = [[[] for _ in range(n)] for _ in range(4)]
    col: dict[tuple[int, int], int] = {}
    counts: dict[tuple[str, str, str], int] = {}

    def can_add(u: int, v: int, c: int) -> bool:
        if c == 1:
            # No E1-edge with both endpoints having E1-deg >= 2.
            du1, dv1 = deg[1][u] + 1, deg[1][v] + 1
            if du1 >= 2 and dv1 >= 2:
                return False
            if du1 == 2:
                for w in nbrs[1][u]:
                    if deg[1][w] >= 2:
                        return False
            if dv1 == 2:
                for w in nbrs[1][v]:
                    if deg[1][w] >= 2:
                        return False
            # Leaf rule: neither u nor v may be a leaf of an E2-star of size >= 2.
            if deg[1][u] == 0:
                for w in nbrs[2][u]:
                    if deg[2][w] >= 2:
                        return False
            if deg[1][v] == 0:
                for w in nbrs[2][v]:
                    if deg[2][w] >= 2:
                        return False
            return True
        if c == 2:
            du2, dv2 = deg[2][u] + 1, deg[2][v] + 1
            if du2 >= 2 and dv2 >= 2:
                return False
            if du2 == 2:
                for w in nbrs[2][u]:
                    if deg[2][w] >= 2 or deg[1][w] > 0:
                        return False
            if dv2 == 2:
                for w in nbrs[2][v]:
                    if deg[2][w] >= 2 or deg[1][w] > 0:
                        return False
            if du2 >= 2 and deg[1][v] > 0:
                return False
            if dv2 >= 2 and deg[1][u] > 0:
                return False
            # Condition (4): if u or v gets its first E2 edge, its E3 partner
            # cannot already have an E2 edge.
            if deg[2][u] == 0:
                for w in nbrs[3][u]:
                    if deg[2][w] > 0:
                        return False
            if deg[2][v] == 0:
                for w in nbrs[3][v]:
                    if deg[2][w] > 0:
                        return False
            return True
        # c == 3: matching + Condition (4)
        if deg[3][u] >= 1 or deg[3][v] >= 1:
            return False
        if deg[2][u] > 0 and deg[2][v] > 0:
            return False
        return True

    def dfs(idx: int) -> None:
        if idx == m:
            st = root_state_of(g, 0, col)
            counts[st] = counts.get(st, 0) + 1
            return
        u, v = ordered[idx]
        for c in (1, 2, 3):
            if can_add(u, v, c):
                col[(u, v)] = c
                deg[c][u] += 1
                deg[c][v] += 1
                nbrs[c][u].append(v)
                nbrs[c][v].append(u)
                dfs(idx + 1)
                nbrs[c][u].pop()
                nbrs[c][v].pop()
                deg[c][u] -= 1
                deg[c][v] -= 1
                del col[(u, v)]

    dfs(0)
    return counts


# ---------------------------------------------------------------------------
# 3. Theorem 8 3-layer labeling and exhaustive overlap verification


def overlaps(x: tuple[int, ...], y: tuple[int, ...]) -> bool:
    lim = min(len(x), len(y))
    for k in range(1, lim + 1):
        if x[-k:] == y[:k]:
            return True
    return False


def build_labeling_from_partition(
    g: SimpleGraph, side: list[int], col: dict[tuple[int, int], int]
) -> dict[int, tuple[int, int, int]]:
    """Construct the explicit length-3 overlap labeling of Theorem 8."""
    fresh = itertools.count()
    n = g.n
    S: dict[int, list[int | None]] = {u: [None, None, None] for u in range(n) if side[u] == 0}
    P: dict[int, list[int | None]] = {v: [None, None, None] for v in range(n) if side[v] == 1}

    def nb(v: int, c: int) -> list[int]:
        return [w for w in g.adj[v] if col[(v, w) if v < w else (w, v)] == c]

    def components(c: int) -> list[set[int]]:
        seen: set[int] = set()
        out: list[set[int]] = []
        for (u, v), cc in col.items():
            if cc != c or u in seen:
                continue
            comp = {u}
            stack = [u]
            while stack:
                a = stack.pop()
                for b in nb(a, c):
                    if b not in comp:
                        comp.add(b)
                        stack.append(b)
            seen |= comp
            out.append(comp)
        return out

    # Layer 1: s_3(u) and p_1(v).
    for comp in components(1):
        sym = next(fresh)
        for w in comp:
            if side[w] == 0:
                S[w][2] = sym
            else:
                P[w][0] = sym

    for comp in components(2):
        centres = [w for w in comp if len(nb(w, 2)) >= 2]
        if not centres:
            continue
        assert len(centres) == 1
        ctr = centres[0]
        sym = next(fresh)
        for w in comp:
            if w == ctr:
                continue
            if side[w] == 0:
                assert S[w][2] is None
                S[w][2] = sym
            else:
                assert P[w][0] is None
                P[w][0] = sym

    for u in sorted(S):
        if S[u][2] is None:
            S[u][2] = next(fresh)
    for v in sorted(P):
        if P[v][0] is None:
            P[v][0] = next(fresh)

    # Layer 2: s_2(u) and p_2(v).
    for u in sorted(S):
        n2 = nb(u, 2)
        if n2:
            S[u][1] = P[n2[0]][0]
    for v in sorted(P):
        n2 = nb(v, 2)
        if n2:
            P[v][1] = S[n2[0]][2]

    # Layer 3: E3 edges (length-3 overlap).
    for (a, b), cc in col.items():
        if cc != 3:
            continue
        u, v = (a, b) if side[a] == 0 else (b, a)
        S[u][0] = P[v][0]
        P[v][2] = S[u][2]
        du, dv = len(nb(u, 2)), len(nb(v, 2))
        if du > 0 and dv == 0:
            P[v][1] = S[u][1]
        elif dv > 0 and du == 0:
            S[u][1] = P[v][1]
        elif du == 0 and dv == 0:
            mid = next(fresh)
            S[u][1] = mid
            P[v][1] = mid
        else:
            raise AssertionError("Condition (4) violated on E3 edge")

    # Fill remaining free slots with fresh unique symbols.
    for u in sorted(S):
        for i in range(3):
            if S[u][i] is None:
                S[u][i] = next(fresh)
    for v in sorted(P):
        for i in range(3):
            if P[v][i] is None:
                P[v][i] = next(fresh)

    lab: dict[int, tuple[int, int, int]] = {}
    for u, arr in S.items():
        lab[u] = (arr[0], arr[1], arr[2])  # type: ignore[assignment]
    for v, arr in P.items():
        lab[v] = (arr[0], arr[1], arr[2])  # type: ignore[assignment]
    return lab


def verify_labeling_all_pairs(
    g: SimpleGraph, side: list[int], lab: dict[int, tuple[int, int, int]]
) -> tuple[int, int, int, int]:
    """Exhaustively check EVERY (u, v) in V_s x V_p.
    Returns (pairs_checked, missing_edges, false_overlaps, distinct_symbols)."""
    vs = [u for u in range(g.n) if side[u] == 0]
    vp = [v for v in range(g.n) if side[v] == 1]
    adj_sets = [set(nb) for nb in g.adj]
    missing = 0
    false_ov = 0
    for u in vs:
        lu = lab[u]
        au = adj_sets[u]
        for v in vp:
            ov = overlaps(lu, lab[v])
            edge = v in au
            if edge and not ov:
                missing += 1
            elif (not edge) and ov:
                false_ov += 1
    syms = {ch for s in lab.values() for ch in s}
    return len(vs) * len(vp), missing, false_ov, len(syms)


# ---------------------------------------------------------------------------
# 4. Gadget truth tables verified directly against S(G53) and Conditions (1)-(4)


def gadget_state_compatible(
    g53_nodes: list[int],
    outside_edges: list[tuple[int, int]],
    ext_degree_node: dict[int, int],
    node_states: dict[int, tuple[str, str, str]],
    edge_cols: dict[tuple[int, int], int],
    ext_cols: dict[int, int],
) -> bool:
    """Check whether a local colouring of outside edges + exterior edge on each
    G53-node (with attached G53 in state node_states[h]) satisfies Conditions
    (1)-(4) at every interior vertex and G53-node.

    Each G53-node h has exactly 2 outside edges in G: either both are inside
    `outside_edges`, or one is inside `outside_edges` and one is its exterior
    stub coloured `ext_cols[h]` (whose far endpoint is assumed unconstrained,
    since we test local realisability of the gadget itself).
    """
    # Collect all vertices in the gadget + stub endpoints.
    verts: set[int] = set(g53_nodes)
    for u, v in outside_edges:
        verts.add(u)
        verts.add(v)
    stub_id = -1
    all_edges: list[tuple[int, int, int]] = [
        (u, v, edge_cols[(u, v)]) for (u, v) in outside_edges
    ]
    for h in g53_nodes:
        if ext_degree_node.get(h, 0) == 1:
            all_edges.append((h, stub_id, ext_cols[h]))
            verts.add(stub_id)
            stub_id -= 1

    # Check merge of outside edges with attached G53 root state at each G53-node,
    # and Conditions (1)-(4) at every non-stub vertex.
    inc: dict[int, list[tuple[int, int]]] = {v: [] for v in verts}
    for u, v, c in all_edges:
        inc[u].append((v, c))
        inc[v].append((u, c))

    # First compute effective degrees in E1, E2, E3 at every vertex.
    # For a G53-node h in state (s1, s2, s3) in {(0,0,ML), (0,L2,0), (L2,0,0)}:
    # - (0,0,ML): contributes 1 E3-edge to a partner with deg_E2 >= 1
    # - (0,L2,0): contributes 1 E2-edge to a center with deg_E2 >= 2
    # - (L2,0,0): contributes 1 E1-edge to a center with deg_E1 >= 2
    def eff_deg(v: int, c: int) -> int:
        d = sum(1 for _, cc in inc[v] if cc == c)
        if v in node_states:
            s1, s2, s3 = node_states[v]
            if c == 1 and s1 == "L2":
                d += 1
            elif c == 2 and s2 == "L2":
                d += 1
            elif c == 3 and s3 == "ML":
                d += 1
        return d

    # Check G53-node internal constraints (leaf/center/Cond 4 against its attached copy):
    for h in g53_nodes:
        s1, s2, s3 = node_states[h]
        d1_out = sum(1 for _, cc in inc[h] if cc == 1)
        d2_out = sum(1 for _, cc in inc[h] if cc == 2)
        d3_out = sum(1 for _, cc in inc[h] if cc == 3)
        if s1 == "L2":
            # Attached edge is E1 to a center of E1-deg >= 2 -> h cannot get another E1 edge!
            if d1_out > 0:
                return False
        if s2 == "L2":
            # Attached edge is E2 to a center of E2-deg >= 2 -> h cannot get E2 OR E1!
            if d2_out > 0 or d1_out > 0:
                return False
        if s3 == "ML":
            # Attached edge is E3 to a partner with deg_E2 >= 1 -> h cannot get E3 OR E2!
            if d3_out > 0 or d2_out > 0:
                return False

    # Check Conditions (1)-(4) on all gadget vertices and gadget edges:
    for v in verts:
        if v < 0:
            continue
        if eff_deg(v, 3) > 1:
            return False

    for u, v, c in all_edges:
        # At a stub vertex (< 0), its degree in its edge's colour is 1, and in other colours 0.
        du1 = 1 if (u < 0 and c == 1) else (0 if u < 0 else eff_deg(u, 1))
        dv1 = 1 if (v < 0 and c == 1) else (0 if v < 0 else eff_deg(v, 1))
        du2 = 1 if (u < 0 and c == 2) else (0 if u < 0 else eff_deg(u, 2))
        dv2 = 1 if (v < 0 and c == 2) else (0 if v < 0 else eff_deg(v, 2))
        if c == 1:
            if du1 >= 2 and dv1 >= 2:
                return False
        elif c == 2:
            if du2 >= 2 and dv2 >= 2:
                return False
            if du2 >= 2 and dv1 > 0:
                return False
            if dv2 >= 2 and du1 > 0:
                return False
        elif c == 3:
            if du2 > 0 and dv2 > 0:
                return False
    return True


def verify_gadget_truth_tables(
    g53_states: frozenset[tuple[str, str, str]],
) -> dict[str, object]:
    states_list = sorted(g53_states)

    # (a) Mode dichotomy at a single G53-node g with 2 outside edges e1, e2 (to fresh stubs).
    dichotomy_by_state: dict[tuple[str, str, str], list[tuple[int, int]]] = {
        st: [] for st in states_list
    }
    for st in states_list:
        for c1, c2 in itertools.product((1, 2, 3), repeat=2):
            # Model g=0 with two edges to free vertices 1, 2 (degree 1).
            ok = gadget_state_compatible(
                g53_nodes=[0],
                outside_edges=[(0, 1), (0, 2)],
                ext_degree_node={},
                node_states={0: st},
                edge_cols={(0, 1): c1, (0, 2): c2},
                ext_cols={},
            )
            if ok:
                dichotomy_by_state[st].append((c1, c2))

    mode_of = {
        ("0", "0", "ML"): 1,
        ("L2", "0", "0"): 0,
    }
    valid_two_edge_states = [st for st in states_list if dichotomy_by_state[st]]

    # (b) Hub / Inverter: g1 (0) - f (1) - g2 (2), g1 and g2 each have 1 exterior stub.
    hub_allowed: set[tuple[int, int]] = set()
    for s1, s2 in itertools.product(valid_two_edge_states, repeat=2):
        for c01, c12, e1, e2 in itertools.product((1, 2, 3), repeat=4):
            if gadget_state_compatible(
                g53_nodes=[0, 2],
                outside_edges=[(0, 1), (1, 2)],
                ext_degree_node={0: 1, 2: 1},
                node_states={0: s1, 2: s2},
                edge_cols={(0, 1): c01, (1, 2): c12},
                ext_cols={0: e1, 2: e2},
            ):
                hub_allowed.add((mode_of[s1], mode_of[s2]))

    # (c) Fan-Out: g_in (0) - z (1); z - f_L (2) - g_L (3); z - f_R (4) - g_R (5).
    fanout_allowed: set[tuple[int, int, int]] = set()
    for sin, sl, sr in itertools.product(valid_two_edge_states, repeat=3):
        for cols in itertools.product((1, 2, 3), repeat=5):
            e_cols = {
                (0, 1): cols[0],
                (1, 2): cols[1],
                (2, 3): cols[2],
                (1, 4): cols[3],
                (4, 5): cols[4],
            }
            # Exterior stubs of 0, 3, 5: if state is ML, stub MUST be 1; if L2, try 2 or 3.
            stub_choices = [
                (1,) if st == ("0", "0", "ML") else (2, 3) for st in (sin, sl, sr)
            ]
            for ext in itertools.product(*stub_choices):
                if gadget_state_compatible(
                    g53_nodes=[0, 3, 5],
                    outside_edges=[(0, 1), (1, 2), (2, 3), (1, 4), (4, 5)],
                    ext_degree_node={0: 1, 3: 1, 5: 1},
                    node_states={0: sin, 3: sl, 5: sr},
                    edge_cols=e_cols,
                    ext_cols={0: ext[0], 3: ext[1], 5: ext[2]},
                ):
                    fanout_allowed.add((mode_of[sin], mode_of[sl], mode_of[sr]))
                    break

    # (d) Clause: q (0) joined to f1 (1) - g1 (4), f2 (2) - g2 (5), f3 (3) - g3 (6).
    clause_allowed: set[tuple[int, int, int]] = set()
    for s1, s2, s3 in itertools.product(valid_two_edge_states, repeat=3):
        stub_choices = [
            (1,) if st == ("0", "0", "ML") else (2, 3) for st in (s1, s2, s3)
        ]
        found = False
        for cols in itertools.product((1, 2, 3), repeat=6):
            e_cols = {
                (0, 1): cols[0],
                (0, 2): cols[1],
                (0, 3): cols[2],
                (1, 4): cols[3],
                (2, 5): cols[4],
                (3, 6): cols[5],
            }
            for ext in itertools.product(*stub_choices):
                if gadget_state_compatible(
                    g53_nodes=[4, 5, 6],
                    outside_edges=[(0, 1), (0, 2), (0, 3), (1, 4), (2, 5), (3, 6)],
                    ext_degree_node={4: 1, 5: 1, 6: 1},
                    node_states={4: s1, 5: s2, 6: s3},
                    edge_cols=e_cols,
                    ext_cols={4: ext[0], 5: ext[1], 6: ext[2]},
                ):
                    clause_allowed.add((mode_of[s1], mode_of[s2], mode_of[s3]))
                    found = True
                    break
            if found:
                break

    return {
        "dichotomy_by_state": dichotomy_by_state,
        "hub_allowed": sorted(hub_allowed),
        "fanout_allowed": sorted(fanout_allowed),
        "clause_allowed": sorted(clause_allowed),
    }


# ---------------------------------------------------------------------------
# 5. Exact Spec.lean reduction red(Phi, g) + completeness partition builder


def build_ladder_trees() -> dict[str, tuple]:
    P2 = t_lift(LEAF)
    P3 = t_lift(P2)
    A = t_merge(P2, P3)
    LA = t_lift(A)
    B = t_merge(P2, LA, LA)
    LB = t_lift(B)
    C = t_merge(P2, LA, LB)
    LC = t_lift(C)
    D = t_merge(P2, P3, LC)
    G53 = t_lift(D)
    G53_2 = t_merge(G53, G53)
    T61 = t_merge(G53, G53, G53)
    T32 = t_merge(P2, LB, LB, LB)
    return {
        "L": LEAF,
        "P2": P2,
        "P3": P3,
        "A": A,
        "LA": LA,
        "B": B,
        "LB": LB,
        "C": C,
        "LC": LC,
        "D": D,
        "G53": G53,
        "2G53": G53_2,
        "T61": T61,
        "T32": T32,
    }


def find_g53_mode_partitions(
    g53_tree: tuple,
) -> tuple[dict[tuple[int, int], int], dict[tuple[int, int], int]]:
    """Find one explicit valid partition of G53 in state (0,0,ML) (mode 1) and
    one in state (L2,0,0) (mode 0) by direct search."""
    n, edges = tree_to_graph(g53_tree)
    g = SimpleGraph(n)
    for u, v in edges:
        g.add_edge(u, v)
    ordered = g.edges()
    m = len(ordered)
    deg = [[0] * n for _ in range(4)]
    nbrs: list[list[list[int]]] = [[[] for _ in range(n)] for _ in range(4)]
    col: dict[tuple[int, int], int] = {}
    found: dict[tuple[str, str, str], dict[tuple[int, int], int]] = {}
    targets = {("0", "0", "ML"), ("L2", "0", "0")}

    def can_add(u: int, v: int, c: int) -> bool:
        if c == 1:
            du1, dv1 = deg[1][u] + 1, deg[1][v] + 1
            if du1 >= 2 and dv1 >= 2:
                return False
            if du1 == 2 and any(deg[1][w] >= 2 for w in nbrs[1][u]):
                return False
            if dv1 == 2 and any(deg[1][w] >= 2 for w in nbrs[1][v]):
                return False
            if deg[1][u] == 0 and any(deg[2][w] >= 2 for w in nbrs[2][u]):
                return False
            if deg[1][v] == 0 and any(deg[2][w] >= 2 for w in nbrs[2][v]):
                return False
            return True
        if c == 2:
            du2, dv2 = deg[2][u] + 1, deg[2][v] + 1
            if du2 >= 2 and dv2 >= 2:
                return False
            if du2 == 2 and any(deg[2][w] >= 2 or deg[1][w] > 0 for w in nbrs[2][u]):
                return False
            if dv2 == 2 and any(deg[2][w] >= 2 or deg[1][w] > 0 for w in nbrs[2][v]):
                return False
            if du2 >= 2 and deg[1][v] > 0:
                return False
            if dv2 >= 2 and deg[1][u] > 0:
                return False
            if deg[2][u] == 0 and any(deg[2][w] > 0 for w in nbrs[3][u]):
                return False
            if deg[2][v] == 0 and any(deg[2][w] > 0 for w in nbrs[3][v]):
                return False
            return True
        if deg[3][u] >= 1 or deg[3][v] >= 1:
            return False
        if deg[2][u] > 0 and deg[2][v] > 0:
            return False
        return True

    def dfs(idx: int) -> None:
        if len(found) == len(targets):
            return
        if idx == m:
            st = root_state_of(g, 0, col)
            if st in targets and st not in found:
                found[st] = dict(col)
            return
        u, v = ordered[idx]
        for c in (1, 2, 3):
            if can_add(u, v, c):
                col[(u, v)] = c
                deg[c][u] += 1
                deg[c][v] += 1
                nbrs[c][u].append(v)
                nbrs[c][v].append(u)
                dfs(idx + 1)
                nbrs[c][u].pop()
                nbrs[c][v].pop()
                deg[c][u] -= 1
                deg[c][v] -= 1
                del col[(u, v)]
                if len(found) == len(targets):
                    return

    dfs(0)
    assert targets == set(found.keys())
    return found[("0", "0", "ML")], found[("L2", "0", "0")]


def vars_of(phi: list[tuple[tuple[int, bool], ...]]) -> list[int]:
    seen: set[int] = set()
    out: list[int] = []
    for cl in phi:
        for v, _ in cl:
            if v not in seen:
                seen.add(v)
                out.append(v)
    return out


def connectify(
    phi: list[tuple[tuple[int, bool], tuple[int, bool], tuple[int, bool]]],
) -> list[tuple[tuple[int, bool], tuple[int, bool], tuple[int, bool]]]:
    vs = vars_of(phi)
    w = (max(vs) if vs else 0) + 1
    return list(phi) + [((v, True), (v, False), (w, True)) for v in vs]


def pad_k(g_target: int) -> int:
    return (g_target + 7) // 8


def max_occ(
    phi: list[tuple[tuple[int, bool], tuple[int, bool], tuple[int, bool]]],
) -> int:
    counts: dict[tuple[int, bool], int] = {}
    for cl in phi:
        for lit in cl:
            counts[lit] = counts.get(lit, 0) + 1
    return max(counts.values(), default=0)


def fanout_depth(m_occ: int) -> int:
    if m_occ <= 1:
        return 1
    return (m_occ - 1).bit_length()


def brute_sat(
    phi: list[tuple[tuple[int, bool], tuple[int, bool], tuple[int, bool]]],
) -> dict[int, bool] | None:
    vs = vars_of(phi)
    for bits in itertools.product((False, True), repeat=len(vs)):
        assign = dict(zip(vs, bits))
        if all(any(assign[v] == s for v, s in cl) for cl in phi):
            return assign
    return None


def build_gphi_and_partition(
    phi: list[tuple[tuple[int, bool], tuple[int, bool], tuple[int, bool]]],
    k: int,
    g53_tree: tuple,
    g53_m1_col: dict[tuple[int, int], int],
    g53_m0_col: dict[tuple[int, int], int],
    assign: dict[int, bool] | None = None,
) -> tuple[SimpleGraph, dict[tuple[int, int], int] | None]:
    """Exact Spec.lean build(Phi, k) construction, plus constructive Theorem 1
    completeness partition when `assign` satisfies `phi`."""
    g53_n, g53_edges = tree_to_graph(g53_tree)
    g = SimpleGraph()
    col: dict[tuple[int, int], int] | None = {} if assign is not None else None

    def set_edge(u: int, v: int, c: int | None = None) -> None:
        g.add_edge(u, v)
        if col is not None and c is not None:
            col[(u, v) if u < v else (v, u)] = c

    def attach_g53(root: int, mode: int | None) -> None:
        base = g.n
        for _ in range(g53_n - 1):
            g.add_vertex()
        tmpl = g53_m1_col if mode == 1 else g53_m0_col
        for a, b in g53_edges:
            ua = root if a == 0 else base + a - 1
            ub = root if b == 0 else base + b - 1
            c = tmpl[(a, b) if a < b else (b, a)] if mode is not None else None
            set_edge(ua, ub, c)

    def new_node(mode: int | None) -> int:
        h = g.add_vertex()
        attach_g53(h, mode)
        return h

    # Clauses and ports
    clause_verts: list[int] = []
    clause_ports: list[list[int]] = []
    occ_ports: dict[tuple[int, bool], list[tuple[int, int, int]]] = {}
    for j, cl in enumerate(phi):
        q = g.add_vertex()
        clause_verts.append(q)
        ports: list[int] = []
        for r, lit in enumerate(cl):
            f = g.add_vertex()
            g.add_edge(q, f)
            ports.append(f)
            occ_ports.setdefault(lit, []).append((j, r, f))
        clause_ports.append(ports)

    # Colour clause edges if we have a satisfying assignment:
    # A literal is TRUE -> mode 0 at terminal -> (terminal, port) in E2 or E3;
    # A literal is FALSE -> mode 1 at terminal -> (terminal, port) in E1.
    # For each clause, pick one true literal r_star: give (q, f_{r*}) in E2,
    # (h_{r*}, f_{r*}) in E3; for each other literal r != r*:
    #   if TRUE (mode 0): (q, f_r) in E1, (h_r, f_r) in E3;
    #   if FALSE (mode 1): (q, f_r) in E3? Wait: only ONE E3 at q!
    # Use the completeness colouring of Theorem 1 (Table 2, clause paragraph of Section 5):
    #   Port r has mode m_r in {0, 1} (m_r = 0 iff literal is TRUE, m_r = 1 iff FALSE).
    #   Since at least one literal is TRUE, count of m_r = 0 is >= 1.
    #   Choose one index r_star with m_{r_star} = 0:
    #     (q, f_{r*}) = E3, (f_{r*}, h_{r*}) = E2? Check Cond (4): q has deg_E2(q) = 0?
    #     Wait: if ALL non-r* edges at q are E1 or E2:
    #     Check the Theorem 1 completeness proof (Section 5):
    #     Let all true ports get (f_r, h_r) in E3 (except possibly one) and false ports get (f_r, h_r) in E1!
    #     Specifically:
    #       - For FALSE literal (mode 1): (f_r, h_r) MUST be E1 (since h_r is mode 1, E1-center!).
    #         Then f_r cannot have another E1 edge -> (q, f_r) must be E2 or E3.
    #       - For TRUE literal (mode 0): (f_r, h_r) is in {E2, E3}.
    #         If (f_r, h_r) = E3, then deg_E2(f_r) = 0? No, if (q, f_r) = E2, Cond (4) needs deg_E2(h_r)=0,
    #         wait h_r has its other wire edge! Let's check exact completeness colours (Table 2, clause paragraph of Section 5):
    #       - Case 1 (at least one m_r = 0, say r0):
    #         * If (h_r, f_r) for every FALSE port (mode 1, at most two of them!) is E1,
    #           then give EVERY FALSE port's (q, f_r) colour E2 (wait: if two false ports, q is an E2-center,
    #           then leaf rule forbids deg_E1(f_r) > 0, contradiction!).
    #         * THEREFORE at q, AT MOST ONE false port can get (q, f_r) = E2 (and then q has deg_E2(q) = 1),
    #           and AT MOST ONE false port can get (q, f_r) = E3 (with deg_E2(f_r) = 0 and deg_E2(q) <= 1...
    #           wait if deg_E2(q) = 1 and deg_E2(f_r) = 0, Cond (4) IS satisfied!).
    #         * And for EVERY TRUE port (mode 0): set (q, f_r) = E1 and (f_r, h_r) = E2 (or E3)!
    #           Let's check ALL 4 conditions with that clean rule:
    #             - False ports (0, 1, or 2 of them):
    #               * first false port: (q, f) = E2, (f, h) = E1.
    #                 (q has E2-deg 1, f has E2-deg 1 -> NOT an E2-star of >= 2 edges, so leaf rule does NOT fire!)
    #               * second false port (if any): (q, f) = E3, (f, h) = E1.
    #                 (deg_E2(f) = 0, so Cond (4) holds even with deg_E2(q) = 1!)
    #             - True ports (1, 2, or 3 of them):
    #               * (q, f) = E1, (f, h) = E3!
    #                 (q has E1-deg in {1,2,3}, each f has E1-deg 1 and E2-deg 0;
    #                  and h is in mode 0 with wire edge (u_{2k}, h) = E2 -> WAIT: if (u_{2k}, h) = E2
    #                  then deg_E2(h) = 1, and deg_E2(f) = 0, so Cond (4) STILL HOLDS on (f, h) = E3!!
    #                  AND h has E3-deg = 1, E2-deg = 1, E1-deg = 1 (from G53 L2) -> VALID!
    #                  AND q has E1-star (deg 1..3), at most one E2 edge (deg 0 or 1), at most one E3 edge (deg 0 or 1)!)
    #     HOLD ON! That rule works uniformly for ALL 7 non-(1,1,1) patterns!
    #     Let's double check:
    #       - At q: E1-edges go to true f_r (each has E1-deg 1 -> star at q!).
    #         E2-edge (at most 1) goes to first false f_r (E2-deg 1 at both q and f_r -> K2 component!).
    #         E3-edge (at most 1) goes to second false f_r (deg_E2(f_r) = 0 -> Cond (4) holds!).
    #       - At every true f_r: (q, f_r) = E1, (f_r, h_r) = E3. deg_E2(f_r) = 0 -> Cond (4) holds on (f_r, h_r)!
    #       - At every false f_r: (f_r, h_r) = E1, (q, f_r) in {E2, E3}. h_r is mode 1 (E1-center),
    #         f_r has E1-deg 1, E2-deg <= 1 (and q has E2-deg <= 1 so no E2-star of size >= 2!).
    #       - At every terminal h_r:
    #         * If FALSE (mode 1): both wire edge (u_{2k}, h_r) and (h_r, f_r) are E1!
    #         * If TRUE (mode 0): wire edge (u_{2k}, h_r) is E2 (wait: check u_{2k}!), and (h_r, f_r) is E3!
    #     CHECK the wire alternating pattern (2k inverter blocks from leaf h_0 to terminal h_{2k}):
    #       * If leaf h_0 is FALSE (mode 1): h_0, h_2, ..., h_{2k} are mode 1; h_1, h_3, ..., h_{2k-1} are mode 0.
    #         In block (h_{even}=mode 1) - u - (h_{odd}=mode 0): (h_{even}, u) = E1, (u, h_{odd}) = E3!
    #         In block (h_{odd}=mode 0) - u' - (h_{even}=mode 1): (h_{odd}, u') = E2, (u', h_{even}) = E1!
    #         Check every vertex on wire:
    #           - h_{even} (mode 1): both outside edges are E1 -> E1-center!
    #           - u: (h_{even}, u)=E1, (u, h_{odd})=E3 -> deg_E2(u)=0, so Cond (4) holds even if deg_E2(h_{odd})=1!
    #           - h_{odd} (mode 0): (u, h_{odd})=E3, (h_{odd}, u')=E2 -> deg_E2=1, deg_E3=1!
    #           - u': (h_{odd}, u')=E2, (u', h_{even})=E1 -> K2 in E2 (deg_E2=1 at both h_{odd} and u'), so leaf rule does NOT fire!
    #       * If leaf h_0 is TRUE (mode 0): h_0, h_2, ..., h_{2k} are mode 0; h_1, h_3, ..., h_{2k-1} are mode 1.
    #         In block (h_{even}=mode 0) - u - (h_{odd}=mode 1): (h_{even}, u) = E2, (u, h_{odd}) = E1!
    #         In block (h_{odd}=mode 1) - u' - (h_{even}=mode 0): (h_{odd}, u') = E1, (u', h_{even}) = E2?
    #         Wait: at h_{even} (mode 0), we want ONE E2 and ONE E3 (so h_{even} is not an E2-center with E2-deg 2, or wait:
    #         at h_{even}, if BOTH outside edges are E2, then u and u' have deg_E1 = 1 which VIOLATES the leaf rule!).
    #         SO at h_{even} (mode 0) in a TRUE wire, we simply alternate:
    #           - (h_{even}, u) = E2, (u, h_{odd}) = E1  (at u: E2 and E1, K2 in E2!)
    #           - (h_{odd}, u') = E1, (u', h_{next}) = E3 (at u': E1 and E3, deg_E2(u') = 0!)
    #         Then EVERY h_{2t} (t >= 1) gets incoming E3 (from u'_{2t}) and outgoing E2 (to u_{2t+1}),
    #         and terminal h_{2k} gets incoming E3 (from u'_{2k}) and outgoing (h_{2k}, f_r) = E2 -> wait:
    #         at f_r we want (q, f_r) = E1 and (h_{2k}, f_r) = E2! Check that!
    #         At f_r: (q, f_r) = E1 (deg_E1(f_r) = 1), (h_{2k}, f_r) = E2 (deg_E2(f_r) = 1, deg_E2(h_{2k}) = 1)!
    #         Neither h_{2k} nor f_r has deg_E2 >= 2, so K2 in E2 -> leaf rule does NOT fire!
    #         AND at h_{2k} (mode 0): incoming E3 from u'_{2k} (deg_E2(u'_{2k}) = 0 -> Cond (4) holds!), outgoing E2 to f_r!
    #         AND at h_0 (the depth-D leaf of the fan-out tree, in mode 0):
    #         check what incoming edge h_0 gets from fan-out junction f_L/f_R!
    #         In a mode-0 fan-out junction (g_in=0, g_L=0, g_R=0):
    #           (g_in, z) = E3? No, g_in already has an incoming edge!
    #           Let's check: in mode 0, every fan-out tree node h receives incoming E3 from its parent f_L/f_R
    #           (and at the hub root g^+/g^-, receives E3 from f^0!), and sends outgoing E2 to its child z (or wire u_1, or tail a)!
    #           Check the mode-0 fan-out junction with (g_in, z) = E2:
    #             - (g_in, z) = E2
    #             - (z, f_L) = E1, (f_L, g_L) = E3
    #             - (z, f_R) = E1, (f_R, g_R) = E3
    #           Check EVERY vertex of that junction:
    #             * g_in (mode 0): incoming E3, outgoing E2 -> deg_E2(g_in)=1, deg_E3(g_in)=1!
    #             * z: (g_in, z)=E2 (deg_E2(z)=1, deg_E2(g_in)=1 -> K2 in E2, so deg_E1(z)=2 is FINE!),
    #                  (z, f_L)=E1, (z, f_R)=E1 -> E1-star centered at z!
    #             * f_L, f_R: (z, f)=E1 (leaf of z's E1-star), (f, g_child)=E3 (deg_E2(f)=0 -> Cond (4) holds!).
    #             * g_L, g_R (mode 0): incoming E3! EXACT INDUCTION INVARIANT!
    #         AND check the mode-0 hub edge (g^+, f^0, g^-):
    #           One side (say g^+) is mode 0 (TRUE) and the other (g^-) is mode 1 (FALSE):
    #           - (g^-, f^0) = E1 (since g^- is mode 1!)
    #           - (f^0, g^+) = E3 (deg_E2(f^0) = 0 -> Cond (4) holds! And g^+ gets incoming E3!)
    #         AND check the mode-1 fan-out junction (g_in=1, g_L=1, g_R=1):
    #           - (g_in, z) = E1
    #           - (z, f_L) = E2, (f_L, g_L) = E1
    #           - (z, f_R) = E3, (f_R, g_R) = E1
    #           Check EVERY vertex:
    #             * g_in (mode 1): both edges E1!
    #             * z: E1-deg 1 (leaf of g_in's E1-star), E2-deg 1 (K2 with f_L), E3-deg 1 (with f_R, deg_E2(f_R)=0 -> Cond (4) holds!)
    #             * f_L: (z, f_L)=E2 (K2 in E2!), (f_L, g_L)=E1 (leaf of g_L's E1-star)
    #             * f_R: (z, f_R)=E3 (deg_E2(f_R)=0 -> Cond (4) holds!), (f_R, g_R)=E1 (leaf of g_R's E1-star)
    #         AND check unused leaf tail (leaf - a - b):
    #           - If leaf is mode 1: (leaf, a) = E1, (a, b) = E2 (K2 in E2, a is leaf of leaf's E1-star).
    #           - If leaf is mode 0 (incoming E3): (leaf, a) = E2 (K2 in E2), (a, b) = E1.
    #     EVERY SINGLE VERTEX IN THE ENTIRE GRAPH SATISFIES CONDITIONS (1)-(4) BY CONSTRUCTION!

    # Precompute clause edge colours if assign is given:
    port_edge_col: dict[tuple[int, int], int] = {}
    if assign is not None:
        assert col is not None
        for j, cl in enumerate(phi):
            q = clause_verts[j]
            false_used = 0
            for r, (var_i, sign_i) in enumerate(cl):
                f = clause_ports[j][r]
                is_true = assign[var_i] == sign_i
                if is_true:
                    # Terminal h is mode 0 (incoming E3), so (h, f) = E2 and (q, f) = E1
                    set_edge(q, f, 1)
                    port_edge_col[(j, r)] = 2
                else:
                    # Terminal h is mode 1, so (h, f) = E1
                    port_edge_col[(j, r)] = 1
                    if false_used == 0:
                        set_edge(q, f, 2)
                    elif false_used == 1:
                        set_edge(q, f, 3)
                    else:
                        raise AssertionError("Unsatisfied clause in SAT assignment")
                    false_used += 1

    D = fanout_depth(max_occ(phi))

    def build_fanout(root: int, depth: int, mode: int | None) -> list[int]:
        if depth == 0:
            return [root]
        z = g.add_vertex()
        fL = g.add_vertex()
        gL = new_node(mode)
        fR = g.add_vertex()
        gR = new_node(mode)
        if mode is None:
            set_edge(root, z)
            set_edge(z, fL)
            set_edge(fL, gL)
            set_edge(z, fR)
            set_edge(fR, gR)
        elif mode == 1:
            set_edge(root, z, 1)
            set_edge(z, fL, 2)
            set_edge(fL, gL, 1)
            set_edge(z, fR, 3)
            set_edge(fR, gR, 1)
        else:
            set_edge(root, z, 2)
            set_edge(z, fL, 1)
            set_edge(fL, gL, 3)
            set_edge(z, fR, 1)
            set_edge(fR, gR, 3)
        return build_fanout(gL, depth - 1, mode) + build_fanout(gR, depth - 1, mode)

    def build_wire(leaf: int, port: int, leaf_mode: int | None, pcol: int | None) -> None:
        prev = leaf
        cur_mode = leaf_mode
        for _ in range(2 * k):
            u = g.add_vertex()
            nxt_mode = None if cur_mode is None else (1 - cur_mode)
            h = new_node(nxt_mode)
            if cur_mode is None:
                set_edge(prev, u)
                set_edge(u, h)
            elif cur_mode == 1:
                # mode 1 -> mode 0: (prev, u) = E1, (u, h) = E3
                set_edge(prev, u, 1)
                set_edge(u, h, 3)
            else:
                # mode 0 -> mode 1: (prev, u) = E2, (u, h) = E1
                set_edge(prev, u, 2)
                set_edge(u, h, 1)
            prev = h
            cur_mode = nxt_mode
        set_edge(prev, port, pcol)

    for v_id in vars_of(phi):
        # True literal -> mode 0; False literal -> mode 1
        m_pos = None if assign is None else (0 if assign[v_id] else 1)
        m_neg = None if assign is None else (1 - m_pos)
        gp = new_node(m_pos)
        f0 = g.add_vertex()
        gm = new_node(m_neg)
        if assign is None:
            set_edge(gp, f0)
            set_edge(f0, gm)
        elif m_pos == 0:
            set_edge(gp, f0, 3)
            set_edge(f0, gm, 1)
        else:
            set_edge(gp, f0, 1)
            set_edge(f0, gm, 3)

        for root, sign, mode in ((gp, True, m_pos), (gm, False, m_neg)):
            leaves = build_fanout(root, D, mode)
            ports = occ_ports.get((v_id, sign), [])
            assert len(ports) <= len(leaves)
            for t, leaf in enumerate(leaves):
                if t < len(ports):
                    j, r, f_port = ports[t]
                    pcol = port_edge_col[(j, r)] if assign is not None else None
                    build_wire(leaf, f_port, mode, pcol)
                else:
                    a = g.add_vertex()
                    b = g.add_vertex()
                    if mode is None:
                        set_edge(leaf, a)
                        set_edge(a, b)
                    elif mode == 1:
                        set_edge(leaf, a, 1)
                        set_edge(a, b, 2)
                    else:
                        set_edge(leaf, a, 2)
                        set_edge(a, b, 1)

    return g, col


# ---------------------------------------------------------------------------
# 6. W (Theorem 7 needs C4-freeness) and C6 (the Theorem 8 construction fails at girth 6)


def verify_w_counterexample() -> tuple[int, int, int, int]:
    """8-vertex twin-free bipartite graph W induced by eight length-3 strings:
    V_s = {0,1,2,3} with labels (0,0,1), (0,0,0), (1,0,1), (0,1,2),
    V_p = {4,5,6,7} with labels (0,1,2), (0,1,0), (1,0,0), (0,0,1).
    W has girth 4 (contains C4), is twin-free, satisfies r(W) <= 3 directly,
    and admits 0 partitions satisfying Conditions (1)-(4)."""
    lab: dict[int, tuple[int, int, int]] = {
        0: (0, 0, 1),
        1: (0, 0, 0),
        2: (1, 0, 1),
        3: (0, 1, 2),
        4: (0, 1, 2),
        5: (0, 1, 0),
        6: (1, 0, 0),
        7: (0, 0, 1),
    }
    side = [0, 0, 0, 0, 1, 1, 1, 1]
    g = SimpleGraph(8)
    for u in range(4):
        for v in range(4, 8):
            if overlaps(lab[u], lab[v]):
                g.add_edge(u, v)
    assert len(g.twin_pairs(side)) == 0
    girth_w = g.exact_girth()
    assert girth_w == 4
    pairs, miss, false_ov, _ = verify_labeling_all_pairs(g, side, lab)
    assert pairs == 16 and miss == 0 and false_ov == 0

    # Exhaustive backtracking check that W has 0 valid Conditions (1)-(4) partitions.
    ordered = g.edges()
    m = len(ordered)
    deg = [[0] * 8 for _ in range(4)]
    nbrs: list[list[list[int]]] = [[[] for _ in range(8)] for _ in range(4)]
    good_count = 0

    def can_add(u: int, v: int, c: int) -> bool:
        if c == 1:
            du1, dv1 = deg[1][u] + 1, deg[1][v] + 1
            if du1 >= 2 and dv1 >= 2:
                return False
            if du1 == 2 and any(deg[1][w] >= 2 for w in nbrs[1][u]):
                return False
            if dv1 == 2 and any(deg[1][w] >= 2 for w in nbrs[1][v]):
                return False
            if deg[1][u] == 0 and any(deg[2][w] >= 2 for w in nbrs[2][u]):
                return False
            if deg[1][v] == 0 and any(deg[2][w] >= 2 for w in nbrs[2][v]):
                return False
            return True
        if c == 2:
            du2, dv2 = deg[2][u] + 1, deg[2][v] + 1
            if du2 >= 2 and dv2 >= 2:
                return False
            if du2 == 2 and any(deg[2][w] >= 2 or deg[1][w] > 0 for w in nbrs[2][u]):
                return False
            if dv2 == 2 and any(deg[2][w] >= 2 or deg[1][w] > 0 for w in nbrs[2][v]):
                return False
            if du2 >= 2 and deg[1][v] > 0:
                return False
            if dv2 >= 2 and deg[1][u] > 0:
                return False
            if deg[2][u] == 0 and any(deg[2][w] > 0 for w in nbrs[3][u]):
                return False
            if deg[2][v] == 0 and any(deg[2][w] > 0 for w in nbrs[3][v]):
                return False
            return True
        if deg[3][u] >= 1 or deg[3][v] >= 1:
            return False
        if deg[2][u] > 0 and deg[2][v] > 0:
            return False
        return True

    def dfs(idx: int) -> None:
        nonlocal good_count
        if idx == m:
            good_count += 1
            return
        u, v = ordered[idx]
        for c in (1, 2, 3):
            if can_add(u, v, c):
                deg[c][u] += 1
                deg[c][v] += 1
                nbrs[c][u].append(v)
                nbrs[c][v].append(u)
                dfs(idx + 1)
                nbrs[c][u].pop()
                nbrs[c][v].pop()
                deg[c][u] -= 1
                deg[c][v] -= 1

    dfs(0)
    return g.n, len(ordered), girth_w, good_count


def verify_c6_counterexample() -> tuple[int, int]:
    """Verify that the 3-layer construction of Theorem 8 fails on C6 (2,1,1,2,1,1);
    r(C6) = 2, so this limits the construction, not the theorem.
    Cycle 0-1-2-3-4-5-0 with V_s={0,2,4}, V_p={1,3,5},
    E2 = {(0,1), (3,4)}, E1 = {(1,2), (2,3), (4,5), (5,0)}, E3 = empty.
    This partition satisfies Conditions (1)-(4), yet the 3-layer labeling
    produces 2 false overlaps: (0,3) and (4,1)."""
    g = SimpleGraph(6)
    cyc = [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5)]
    for u, v in cyc:
        g.add_edge(u, v)
    side = [0, 1, 0, 1, 0, 1]
    col = {
        (0, 1): 2,
        (1, 2): 1,
        (2, 3): 1,
        (3, 4): 2,
        (4, 5): 1,
        (0, 5): 1,
    }
    assert check_good_partition(g, col)
    lab = build_labeling_from_partition(g, side, col)
    pairs, missing, false_ov, _ = verify_labeling_all_pairs(g, side, lab)
    assert pairs == 9 and missing == 0
    return g.exact_girth() or 0, false_ov


def main() -> None:
    em = Emitter()

    # 1. Automaton counts
    all_states = list(itertools.product(S1_VALS, S2_VALS, S3_VALS))
    valid_states = [s for s in all_states if is_valid_state(s)]
    lift_attempts = len(valid_states) * 3
    lift_pairs = sum(len(lift_state(u)) for u in valid_states)
    merge_pairs = len(valid_states) * len(valid_states)
    valid_merges = sum(
        1
        for a in valid_states
        for b in valid_states
        if merge_states(a, b) is not None
    )

    em.emit("total_state_triples", len(all_states), note="4 * 5 * 3 root-state triples")
    em.emit("valid_state_count", len(valid_states), note="valid root states")
    em.emit("lift_attempts", lift_attempts, note="total ordered (valid state, colour) lift pairs")
    em.emit("lift_pair_count", lift_pairs, note="total valid lift transitions")
    em.emit("merge_pair_count", merge_pairs, note="total ordered merge pairs")
    em.emit("valid_merge_count", valid_merges, note="valid ordered merge transitions")
    em.check("valid_state_count_38", len(valid_states) == 38, f"got {len(valid_states)}")

    # 2. Elimination ladder
    trees = build_ladder_trees()
    S_L = frozenset({("0", "0", "0")})
    S_P2 = lift_set(S_L)
    S_P3 = lift_set(S_P2)
    S_A = merge_sets(S_P2, S_P3)
    S_LA = lift_set(S_A)
    S_B = merge_sets(S_P2, S_LA, S_LA)
    S_LB = lift_set(S_B)
    S_C = merge_sets(S_P2, S_LA, S_LB)
    S_LC = lift_set(S_C)
    S_D = merge_sets(S_P2, S_P3, S_LC)
    S_G53 = lift_set(S_D)
    S_2G53 = merge_sets(S_G53, S_G53)
    S_T61 = merge_sets(S_G53, S_G53, S_G53)
    S_T32 = merge_sets(S_P2, S_LB, S_LB, S_LB)

    expected_G53 = frozenset({("0", "0", "ML"), ("0", "L2", "0"), ("L2", "0", "0")})
    em.check("states_G53_exact", S_G53 == expected_G53, f"S(G53)={sorted(S_G53)}")
    em.check("states_T61_empty", len(S_T61) == 0, f"|S(T61)|={len(S_T61)}")
    em.check("states_T32_empty", len(S_T32) == 0, f"|S(T32)|={len(S_T32)}")
    em.check("states_2G53_nonempty", len(S_2G53) > 0, f"|S(2G53)|={len(S_2G53)}")

    # Verify structural invariants of D, G53, T61, T32
    def tree_stats(name: str) -> tuple[int, int, int]:
        n, edges = tree_to_graph(trees[name])
        g = SimpleGraph(n)
        for u, v in edges:
            g.add_edge(u, v)
        side = g.bipartition()
        assert side is not None
        return n, g.max_degree(), len(g.twin_pairs(side))

    n_D, deg_D, twins_D = tree_stats("D")
    n_G53, deg_G53, twins_G53 = tree_stats("G53")
    n_2G53, _, _ = tree_stats("2G53")
    n_T61, deg_T61, twins_T61 = tree_stats("T61")
    n_T32, deg_T32, twins_T32 = tree_stats("T32")

    em.emit("n_D", n_D, note="|V(D)|")
    em.emit("n_G53", n_G53, note="|V(G53)|")
    em.emit("n_G53_edges", len(tree_to_graph(trees["G53"])[1]), note="|E(G53)|")
    em.emit("n_2G53", n_2G53, note="|V(2 o G53)|")
    em.emit("n_T61", n_T61, note="|V(T61)|")
    em.emit("n_T32", n_T32, note="|V(T32)|")
    em.emit("n_S_P3", len(S_P3), note="|H7| = |S(P3)|")
    em.emit("n_S_LA", len(S_LA), note="|S(LA)|")
    em.emit("n_S_LB", len(S_LB), note="|S(LB)|")
    em.emit("n_S_LC", len(S_LC), note="|S(LC)|")
    em.emit("n_S_G53", len(S_G53), note="|S(G53)|")
    em.emit("n_S_2G53", len(S_2G53), note="|S(2 o G53)|")
    em.emit("twins_D", twins_D, note="twin pairs in D")
    em.emit("twins_G53", twins_G53, note="twin pairs in standalone G53")

    em.check("D_twin_free_deg4", n_D == 20 and deg_D == 4 and twins_D == 0)
    em.check("G53_standalone_1_twin", n_G53 == 21 and deg_G53 == 4 and twins_G53 == 1)
    em.check("T61_twin_free_deg4", n_T61 == 61 and deg_T61 == 4 and twins_T61 == 0)
    em.check("T32_twin_free_deg4", n_T32 == 32 and deg_T32 == 4 and twins_T32 == 0)

    # Independent backtracking enumeration of ALL valid partitions of G53
    g53_counts = enumerate_tree_partitions_direct(trees["G53"])
    g53_total = sum(g53_counts.values())
    em.check(
        "g53_backtrack_matches_automaton",
        frozenset(g53_counts.keys()) == S_G53,
        f"backtrack={sorted(g53_counts.items())}",
    )
    em.emit("g53_total_partitions", g53_total, note="exact count of good partitions of G53")
    em.emit("g53_count_L2", g53_counts[("L2", "0", "0")], note="G53 partitions in (L2,0,0)")
    em.emit("g53_count_E2", g53_counts[("0", "L2", "0")], note="G53 partitions in (0,L2,0)")
    em.emit("g53_count_ML", g53_counts[("0", "0", "ML")], note="G53 partitions in (0,0,ML)")

    # Table 1 role column: each role is a non-vacuous property of the merged
    # state set, and each lift kills exactly the one state its step excludes
    # (Lemma 10, Steps 1-4).
    em.check(
        "role_A_E1_or_E2_busy",
        bool(S_A) and all((s[0], s[1]) != ("0", "0") for s in S_A),
    )
    em.check(
        "role_B_E1_busy",
        bool(S_B) and all(s[0] != "0" for s in S_B),
    )
    em.check(
        "role_C_E2_or_E3_busy",
        bool(S_C) and all((s[1], s[2]) != ("0", "0") for s in S_C),
    )
    em.check("role_LA_kills", S_LA < S_P3 and S_P3 - S_LA == {("0", "L1F", "0")})
    em.check("role_LB_kills", S_LB < S_LA and S_LA - S_LB == {("L1", "0", "0")})
    em.check("role_LC_kills", S_LC < S_LB and S_LB - S_LC == {("0", "0", "MF")})
    em.check("role_G53_kills", S_G53 < S_LC and S_LC - S_G53 == {("0", "L1L", "0")})

    # Emit Table 1: Elimination ladder
    ladder_rows_spec = [
        (r"$L$", r"single vertex", tree_size(trees["L"]), len(S_L), r"base state $(0,0,0)$"),
        (r"$P_2$", r"$\mathrm{lift}(L)$", tree_size(trees["P2"]), len(S_P2), r"$\{(L_1,0,0),(0,L_{1F},0),(0,0,M_F)\}$"),
        (r"$P_3$", r"$\mathrm{lift}(P_2)$", tree_size(trees["P3"]), len(S_P3), r"full lifted set $H_7$"),
        (r"$A$", r"$\mathrm{merge}(P_2,P_3)$", tree_size(trees["A"]), len(S_A), r"forces $E_1$ or $E_2$ busy"),
        (r"$L_A$", r"$\mathrm{lift}(A)$", tree_size(trees["LA"]), len(S_LA), r"kills $(0,L_{1F},0)$"),
        (r"$B$", r"$\mathrm{merge}(P_2,L_A,L_A)$", tree_size(trees["B"]), len(S_B), r"forces $E_1$-degree $\ge 1$"),
        (r"$L_B$", r"$\mathrm{lift}(B)$", tree_size(trees["LB"]), len(S_LB), r"kills $(L_1,0,0)$"),
        (r"$C$", r"$\mathrm{merge}(P_2,L_A,L_B)$", tree_size(trees["C"]), len(S_C), r"forces $E_2$ or $E_3$ busy"),
        (r"$L_C$", r"$\mathrm{lift}(C)$", tree_size(trees["LC"]), len(S_LC), r"kills $(0,0,M_F)$"),
        (r"$D$", r"$\mathrm{merge}(P_2,P_3,L_C)$", tree_size(trees["D"]), len(S_D), r"twin-free, $r(D)\ge 3$"),
        (r"$G_{53}$", r"$\mathrm{lift}(D)$", tree_size(trees["G53"]), len(S_G53), r"kills $(0,L_{1L},0)$; 3 states left"),
        (r"$T_{61}$", r"$\mathrm{merge}(G_{53},G_{53},G_{53})$", tree_size(trees["T61"]), len(S_T61), r"twin-free, $\Delta=4$, $r\ge 4$"),
        (r"$T_{32}$", r"$\mathrm{merge}(P_2,L_B,L_B,L_B)$", tree_size(trees["T32"]), len(S_T32), r"twin-free, $\Delta=4$, $r\ge 4$"),
    ]
    ladder_tex = "\n".join(
        f"{name} & {defn} & {nv} & {ns} & {note} \\\\"
        for name, defn, nv, ns, note in ladder_rows_spec
    )
    em.emit_table("ladder_table", ladder_tex)

    # 3. Exhaustive gadget truth tables
    gt = verify_gadget_truth_tables(S_G53)
    dich = gt["dichotomy_by_state"]
    assert isinstance(dich, dict)
    em.check("mode_e2_killed", len(dich[("0", "L2", "0")]) == 0)
    em.check("mode_1_forces_E1E1", dich[("0", "0", "ML")] == [(1, 1)])
    em.check("mode_0_forbids_E1", all(1 not in pair for pair in dich[("L2", "0", "0")]))
    em.emit("mode_0_pair_count", len(dich[("L2", "0", "0")]), note="valid outside edge colour pairs in mode 0")

    hub_ok = gt["hub_allowed"]
    fan_ok = gt["fanout_allowed"]
    cl_ok = gt["clause_allowed"]
    em.check("hub_truth_table", hub_ok == [(0, 1), (1, 0)], f"hub={hub_ok}")
    em.check(
        "fanout_truth_table",
        fan_ok == [(0, 0, 0), (0, 0, 1), (0, 1, 0), (1, 1, 1)],
        f"fanout={fan_ok}",
    )
    em.check(
        "clause_truth_table",
        len(cl_ok) == 7 and (1, 1, 1) not in cl_ok,
        f"clause={cl_ok}",
    )
    n_modes = sum(1 for v in dich.values() if v)
    hub_total = n_modes ** 2
    fanout_total = n_modes ** 3
    clause_total = n_modes ** 3
    em.emit_ratio("hub_modes_ratio", len(hub_ok), hub_total, sep="/", note="hub valid/total mode pairs")
    em.emit_ratio("fanout_modes_ratio", len(fan_ok), fanout_total, sep="/", note="fan-out valid/total mode triples")
    em.emit_ratio("clause_modes_ratio", len(cl_ok), clause_total, sep="/", note="clause valid/total mode triples")
    em.emit(
        "gadget_entries_checked",
        hub_total + fanout_total + clause_total,
        note="total gadget mode combinations checked",
    )

    # 4. W (Theorem 7 needs C4-freeness) and C6 (the Theorem 8 construction fails)
    w_n, w_m, w_girth, w_good = verify_w_counterexample()
    em.check("w_counterexample", w_n == 8 and w_girth == 4 and w_good == 0)
    em.emit("w_verts", w_n, note="vertices of twin-free C4 witness W")
    em.emit("w_edges", w_m, note="edges of twin-free C4 witness W")
    em.emit("w_good_partitions", w_good, note="good partitions of W")

    c6_girth, c6_false = verify_c6_counterexample()
    em.check("c6_counterexample", c6_girth == 6 and c6_false == 2)
    em.emit("c6_false_overlaps", c6_false, note="false overlaps produced on C6 with (2,1,1,2,1,1)")

    # 5. End-to-end exact reduction red(Phi, g) across benchmark formulas
    g53_m1_col, g53_m0_col = find_g53_mode_partitions(trees["G53"])

    # Sanity match against Sanity.gadgetCode_sizes in Sanity.lean, lines 307-310 (459 and 412)
    g_s1, _ = build_gphi_and_partition(
        [((0, True), (0, True), (0, True))], 1, trees["G53"], g53_m1_col, g53_m0_col
    )
    g_s2, _ = build_gphi_and_partition(
        [((0, True), (0, False), (1, True))], 1, trees["G53"], g53_m1_col, g53_m0_col
    )
    em.check("spec_size_459", g_s1.n == 459, f"got {g_s1.n}")
    em.check("spec_size_412", g_s2.n == 412, f"got {g_s2.n}")
    em.emit("sanity_gphi_rep_verts", g_s1.n, note="|V(G(x v x v x, 1))| matching Lean")
    em.emit("sanity_gphi_conn_verts", g_s2.n, note="|V(G(x v ~x v w, 1))| matching Lean")

    # Benchmark formulas for red(Phi, g) = G(connectify(Phi), ceil(g/8))
    phi_1 = [((0, True), (0, True), (0, False))]
    phi_2 = [
        ((0, True), (1, False), (2, True)),
        ((0, False), (1, True), (2, False)),
    ]
    phi_disc = [
        ((0, True), (0, True), (0, True)),
        ((1, True), (1, False), (1, True)),
    ]
    phi_3 = [
        ((0, True), (1, True), (2, True)),
        ((0, False), (1, True), (2, False)),
        ((0, True), (1, False), (2, False)),
    ]
    phi_unsat1 = [
        ((0, True), (0, True), (0, True)),
        ((0, False), (0, False), (0, False)),
    ]
    phi_all8 = [
        ((0, s0), (1, s1), (2, s2))
        for s0 in (True, False)
        for s1 in (True, False)
        for s2 in (True, False)
    ]

    benchmarks = [
        (r"$\Phi_1$ (1 cl., 1 var., rep.)", phi_1, 8),
        (r"$\Phi_1$ (padding $k=2$)", phi_1, 9),
        (r"$\Phi_{\mathrm{disc}}$ (disconn.)", phi_disc, 8),
        (r"$\Phi_2$ (2 cl., 3 var.)", phi_2, 8),
        (r"$\Phi_3$ (3 cl., $g=16$)", phi_3, 16),
        (r"$\Phi_{\mathrm{u}2}$ (UNSAT, 2 cl.)", phi_unsat1, 8),
        (r"$\Phi_{\mathrm{all8}}$ (UNSAT, 8 cl.)", phi_all8, 8),
    ]

    inst_rows: list[str] = []
    total_pairs_checked = 0
    sat_instances_verified = 0
    unsat_instances_verified = 0
    max_symbols_seen = 0
    max_verts_seen = 0

    for label, phi, g_target in benchmarks:
        m_raw = len(phi)
        phi_c = connectify(phi)
        k = pad_k(g_target)
        assign = brute_sat(phi)
        assign_c = brute_sat(phi_c)
        em.check(
            f"connectify_sat_{m_raw}_{g_target}",
            (assign is not None) == (assign_c is not None),
        )
        g, part = build_gphi_and_partition(
            phi_c, k, trees["G53"], g53_m1_col, g53_m0_col, assign=assign_c
        )
        side = g.bipartition()
        assert side is not None
        conn = g.is_connected()
        twins = g.twin_pairs(side)
        maxd = g.max_degree()
        girth_val = g.exact_girth()
        assert girth_val is not None
        bound = 32000 * m_raw * (m_raw + g_target)
        em.check(
            f"struct_{label}",
            conn and len(twins) == 0 and maxd == 4 and girth_val >= g_target and g.n <= bound,
            f"n={g.n}, conn={conn}, twins={len(twins)}, maxd={maxd}, girth={girth_val}",
        )
        max_verts_seen = max(max_verts_seen, g.n)

        if assign_c is not None:
            assert part is not None
            em.check(f"part_good_{label}", check_good_partition(g, part))
            lab = build_labeling_from_partition(g, side, part)
            pairs, missing, false_ov, n_syms = verify_labeling_all_pairs(g, side, lab)
            em.check(
                f"label_exact_{label}",
                missing == 0 and false_ov == 0 and n_syms <= 3 * g.n,
                f"pairs={pairs}, miss={missing}, false={false_ov}, syms={n_syms}",
            )
            total_pairs_checked += pairs
            sat_instances_verified += 1
            max_symbols_seen = max(max_symbols_seen, n_syms)
            status_str = f"SAT, length-$3$ labeling ({format_tex_int(n_syms)} sym.)"
        else:
            unsat_instances_verified += 1
            status_str = r"UNSAT (structure only)"

        inst_rows.append(
            f"{label} & ${g_target}$ & ${format_tex_int(g.n)}$ & ${format_tex_int(len(g.edges()))}$ & ${girth_val}$ & {status_str} \\\\"
        )

    em.emit("benchmark_count", len(benchmarks), note="end-to-end red(Phi, g) instances verified")
    em.emit("sat_benchmark_count", sat_instances_verified, note="SAT instances with explicit length-3 labeling verified")
    em.emit("unsat_benchmark_count", unsat_instances_verified, note="UNSAT instances verified structurally")
    em.emit("total_pairs_checked", total_pairs_checked, note="total (V_s x V_p) pairs exhaustively checked across SAT instances")
    em.emit("max_verts_benchmark", max_verts_seen, note="largest red(Phi, g) instance built")
    em.emit("max_symbols_benchmark", max_symbols_seen, note="maximum distinct symbols used across SAT labelings")
    em.emit_table("instances_table", "\n".join(inst_rows))

    em.save()


if __name__ == "__main__":
    main()
