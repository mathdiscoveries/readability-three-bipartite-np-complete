# Frozen statement: readability-three-bipartite-np-complete (P1)

Frozen 2026-12-01 by the pod manager. Source of record: the frozen proof
`discover/round2/build-CS/probes/02-readability3-np-complete.md` (commit
4312cb9) read together with the dated addendum
`discover/round2/build-CS/probes/02-readability3-addendum-20261201.md`
(commit c490e0f). Hashes are in `object/proof.md`. Changes after the freeze
go through the pod manager and are logged at the foot of this file.

## Definitions (as used by the source; fidelity to Chikhi et al. is audit item F1)

- A bipartite graph is G = (V_s, V_p, E) with E a subset of V_s x V_p.
  All graphs are finite and simple.
- Sigma is a finite alphabet of unrestricted size. For strings x, y, x
  *overlaps* y if some nonempty suffix of x equals some nonempty prefix of y.
  The suffix and prefix may be the whole string (so x = y counts as an
  overlap of length |x|).
- An *overlap labeling* of G is a map l : V_s u V_p -> Sigma^* such that for
  all u in V_s and v in V_p: (u, v) in E if and only if l(u) overlaps l(v).
- The *readability* r(G) is the least max_x |l(x)| over overlap labelings l
  of G. r(G) = 0 iff E is empty.
- G is *twin-free* if no two distinct vertices in the same part have equal
  neighbourhoods. Girth is the length of a shortest cycle (infinity for a
  forest). Delta(G) is the maximum degree.
- READ<=3 is the decision problem: given G, is r(G) <= 3? Input size is
  |V| + |E|; the alphabet is not part of the input.

## Headline

**Theorem 2.** For every fixed integer g >= 8, READ<=3 restricted to
connected, twin-free bipartite graphs G with girth(G) >= g and
Delta(G) <= 4 is NP-complete.

**Corollary 2.** Computing r(G) is NP-hard. Unless P = NP, for every
rho < 4/3 there is no polynomial-time algorithm that, on every connected
twin-free bipartite graph G with Delta(G) <= 4 and girth(G) >= g (any
fixed g >= 8), returns
either (a) a feasible overlap labeling of G of maximum length L with
r(G) <= L <= rho r(G), or (b) a number A with r(G) <= A <= rho r(G).
For an algorithm returning a two-sided estimate A with
r(G)/rho <= A <= rho r(G), the same holds for every rho < sqrt(4/3).
The 4/3 is the gap between 3 and 4 and nothing more.

Scope: this settles the constant k = 3 case of "is r(G) <= k?" and the
hardness direction of Problem 1 (Milanic, IWOCA 2015; Chikhi et al.). It
does NOT settle: constant k >= 4; membership in NP of "r(G) <= k" with k
part of the input; fixed alphabet sizes; directed graphs.

## Supporting statements (proved in the source, not headline)

- **Lemma 1 (padding).** r(G) <= 3 iff G has an overlap labeling with every
  string of length exactly 3.
- **Proposition 1.** READ<=3 is in NP (certificate: a length-3 labeling over
  at most 3|V| symbols).
- **Theorem 1 (characterization).** Let G be bipartite.
  (=>) If G is twin-free and C4-free and r(G) <= 3, then E has a partition
  E1 u E2 u E3 with: (1) every component of (V, E1) is a star; (2) every
  component of (V, E2) is a star, and every leaf x of an E2-star with at
  least 2 edges has deg_E1(x) = 0; (3) E3 is a matching; (4) every
  (u, v) in E3 has min(deg_E2(u), deg_E2(v)) = 0.
  (<=) If girth(G) >= 8 and E has such a partition, then r(G) <= 3, by an
  explicit length-3 labeling.
  Credit: the necessity half is anticipated by Chikhi, Medvedev, Milanic,
  Raskhodnikova (CPM 2015; Discrete Appl. Math. 205 (2016)), Lemma 3.1
  [to check: numbering against the journal PDF]. The pod's claim is the
  sufficiency at girth >= 8 for k = 3.
- **Lemma 2.** With the 38-state root automaton of source section 3,
  S(G53) = {(0,0,ML), (0,L2,0), (L2,0,0)} for the 21-vertex tree G53, and the
  root-state constraints persist when G53 is attached at its root to a graph
  of girth >= 8 (addendum section 2).
- **Lemmas 3-6.** Mode dichotomy at a G53-node; wire inverter / variable hub;
  fan-out junction (soundness of 1-propagation, exactness at 0, completeness
  for (1,1,1) and (0,0,0)); clause vertex (soundness and completeness).
- **Reduction.** From connected 3-SAT, the graph G(Phi) of source section 5
  with padding k = ceil(g/8) is connected, bipartite, twin-free, has
  Delta <= 4 and girth >= g, has size polynomial in |Phi| for fixed g, and
  satisfies r(G(Phi)) <= 3 iff Phi is satisfiable. Moreover
  r(G(Phi)) >= 3 for every Phi (addendum section 5), so
  r(G(Phi)) = 3 iff Phi is satisfiable, and r(G(Phi)) >= 4 otherwise.

## Not part of the claim

- Corollary 1 (2-degeneracy of C4-free readability-3 graphs): a remark.
- Corollary 3 (twin-free trees with r >= 4): existence is Chikhi et al.
  Theorem 4.3 (65-vertex T4). The pod records only the smaller explicit
  witnesses T61 = 3 (.) G53 and T32 = merge(P2, L_B, L_B, L_B) as checked
  examples, not as a headline.
- Any statement for k >= 4, k as input, fixed alphabets or digraphs.
- The word "independent" for the author's script
  `probes/verify_readability3.py`: it is the author's own check.

## Required credits

- Chikhi, Medvedev, Milanic, Raskhodnikova (2015/2016): Lemma 3.1 (necessity
  of the size rule) and Theorem 4.3 (T4) [to check: numbering].
- Goncalves and Ochem (2009), Theorem 2: closest method for NP-completeness of
  star-forest edge partitions on high-girth bounded-degree graphs
  [to check: bibliographic details and PDF].
- Chikhi, Jovicic, Kratsch, Medvedev, Milanic, Raskhodnikova, Varma,
  "Bipartite graphs of small readability", TCS 806 (2020), arXiv:1805.04765:
  the printed open problem and the definition of readability.

## Audit items for every verifier (Record, builder, blind)

- **F1 definition fidelity.** Does the definition above agree with
  arXiv:1805.04765 and Chikhi et al. 2016 on: whole-string overlap
  (x = y) being an overlap; nonempty strings; distinctness of labels;
  orientation (suffix of the V_s label, prefix of the V_p label)?
  Any disagreement is a blocking red until resolved.
- **F2.** The P2 item the source left open: a direct string-level check on
  an assembled G(Phi) for an unsatisfiable Phi (see plan.md).

## Errata and log

- 2026-12-01: the addendum (line 3) quotes the frozen proof's sha256 as
  `9b500cc7f77cc20389b2f45c3c6f16d64ee85263d1b720be5a4be9289bf1bd16`. The file
  at 4312cb9 hashes to
  `9b500cc7ddcb914cfc9ac1887ade5cac37b5735e515c62502fb909e67aa60ad0`, which is
  the value the authorship-correction record (58992b2) gives. The file is
  unchanged; the addendum's quoted hash is a typo.
- 2026-12-01 (Record verdict f77c70a, note 1): addendum section 5.1 applies
  the twin-free C4-free length-2 argument to G53 standing alone, but G53 has
  one twin pair (its root and the leaf child of D's root, both leaves at D's
  root). The argument goes through unchanged on the 20-vertex twin-free
  subtree D (the vertex c keeps degree 4 and three neighbours of degree
  >= 3), or on G(Phi) itself, where G53's root is not a leaf. The statement
  r(G(Phi)) >= 3 stands; the Record also checked r(D) >= 3 and r(G53) >= 3 by
  a length-2 string-level UNSAT.
- 2026-12-01 (Record note 2): the author's statement-only Lean file omits
  connectedness of G(Phi); the S3 Challenge states it, under connected Phi.
- 2026-12-01: main's landing commit bc70b17 says "only falsifier-record/
  paths change"; it also carried the builder's commit b3415a8 (25 files under
  builder/), which was on the pod branch when the merge was made. No other
  path changed.


---

## Part 2: Paper Draft 1 Supporting Statements (C9–C19)

Verbatim supporting definitions and numbered statements from `papers/readability-three-bipartite-np-complete/draft1/hughes-readability-three-bipartite-np-complete-draft1.tex` (with `\val{...}` macros resolved identically from `numbers.gen.tex`: `valid_state_count = 38`, `total_state_triples = 60`, `n_S_P3 = 7`, `lift_attempts = 114`, `lift_pair_count = 68`, `merge_pair_count = 1444`, `valid_merge_count = 391`, `n_D = 20`, `n_G53 = 21`, `n_T61 = 61`, `n_T32 = 32`). Existing Part 1 above (`theorem.md`) is preserved byte-identical.

### Section 2 Good Partition Convention (referenced by C9–C16)

For a finite simple bipartite graph $G = (V_s, V_p, E)$ (or any simple graph $G = (V, E)$ when discussing edge partitions in Sections 3–4), a partition $E = E_1 \sqcup E_2 \sqcup E_3$ is called a *good partition* if it satisfies four conditions:
1. Every connected component of $(V, E_1)$ is a star.
2. Every connected component of $(V, E_2)$ is a star, and every leaf $x$ of an $E_2$-star having at least $2$ edges satisfies $\deg_{E_1}(x) = 0$.
3. $E_3$ is a matching, meaning $\deg_{E_3}(x) \le 1$ for every vertex $x \in V$.
4. Every edge $(u, v) \in E_3$ satisfies $\min(\deg_{E_2}(u), \deg_{E_2}(v)) = 0$.

### Section 3 Definitions: Rooted Trees, 38-State Automaton, Forcing Tree $G_{53}$, and Private Attachment

Every rooted tree $T$ is generated from the single-vertex tree $L$ by two operations: $\mathrm{lift}(T)$ adds a new root joined by one edge to the old root of $T$, and $\mathrm{merge}(T_1, T_2)$ identifies the roots of disjoint copies of $T_1$ and $T_2$. To track how a good partition of $T$ interacts with outside edges incident to its root $r$, we record a triple $s = (s_1, s_2, s_3)$ called the *root state* at $r$:
- $s_1 \in \{0, L_1, L_2, C\}$ classifies the $E_1$-neighborhood of $r$: $0$ if $\deg_{E_1}(r) = 0$; $L_1$ if $r$ has a unique $E_1$-neighbor $u$ with $\deg_{E_1}(u) = 1$; $L_2$ if $r$ has a unique $E_1$-neighbor $u$ with $\deg_{E_1}(u) \ge 2$; and $C$ if $\deg_{E_1}(r) \ge 2$.
- $s_2 \in \{0, L_{1F}, L_{1L}, L_2, C\}$ classifies the $E_2$-neighborhood of $r$: $0$ if $\deg_{E_2}(r) = 0$; $L_{1F}$ if $r$ has a unique $E_2$-neighbor $u$ with $\deg_{E_2}(u) = 1$ and $\deg_{E_1}(u) = 0$ (free); $L_{1L}$ if $r$ has a unique $E_2$-neighbor $u$ with $\deg_{E_2}(u) = 1$ and $\deg_{E_1}(u) \ge 1$ (loaded); $L_2$ if $r$ has a unique $E_2$-neighbor $u$ with $\deg_{E_2}(u) \ge 2$; and $C$ if $\deg_{E_2}(r) \ge 2$.
- $s_3 \in \{0, M_F, M_L\}$ classifies the $E_3$-neighborhood of $r$: $0$ if $\deg_{E_3}(r) = 0$; $M_F$ if $r$ has an $E_3$-partner $u$ with $\deg_{E_2}(u) = 0$; and $M_L$ if its $E_3$-partner $u$ has $\deg_{E_2}(u) \ge 1$.

Among all $4 \times 5 \times 3 = 60$ formal triples, Conditions (2) and (4) prohibit any triple with $s_2 = L_2$ and $s_1 \ne 0$, as well as any triple with $s_3 = M_L$ and $s_2 \ne 0$. Removing these invalid combinations leaves exactly $38$ *valid root states*.

From a valid root state $u = (u_1, u_2, u_3)$ of a tree $T$, the operation $\mathrm{lift}(T)$ adds one edge $(r', r)$ from a new root $r'$ to the old root $r$. Placing $(r', r)$ into $E_1$, $E_2$, or $E_3$ defines the transition set $\mathrm{lift}(u)$:
- *Color $E_1$:* permitted when $u_1 \ne L_2$ (no $3$-edge $E_1$-path) and $u_2 \ne L_2$ (Condition (2) leaf rule at $r$). It outputs $(L_1, 0, 0)$ if $u_1 = 0$, and $(L_2, 0, 0)$ otherwise.
- *Color $E_2$:* permitted when $u_2 \ne L_2$ (no $3$-edge $E_2$-path), $u_2 \ne L_{1L}$ (Condition (2) leaf rule), and $u_3 \ne M_L$ (Condition (4) at $r$). It outputs $(0, L_{1F}, 0)$ if $u_2 = 0$ and $u_1 = 0$; $(0, L_{1L}, 0)$ if $u_2 = 0$ and $u_1 \ne 0$; and $(0, L_2, 0)$ if $u_2 \ne 0$.
- *Color $E_3$:* permitted when $u_3 = 0$ (Condition (3)). It outputs $(0, 0, M_F)$ if $u_2 = 0$, and $(0, 0, M_L)$ otherwise.

Likewise, two valid states $a = (a_1, a_2, a_3)$ and $b = (b_1, b_2, b_3)$ merge to a valid state $m = (m_1, m_2, m_3)$ if and only if every coordinate merges and $m$ is valid: in $E_1$, either one coordinate is $0$ or both lie in $\{L_1, C\}$ (giving $C$); in $E_2$, either one is $0$ or both lie in $\{L_{1F}, C\}$ (giving $C$); and in $E_3$, at least one coordinate is $0$. Define $S(T)$ recursively by $S(L) = \{(0,0,0)\}$, $S(\mathrm{lift}(T)) = \bigcup_{u \in S(T)} \mathrm{lift}(u)$, and $S(\mathrm{merge}(T_1, T_2)) = \{\mathrm{merge}(a, b) : a \in S(T_1),\, b \in S(T_2)\}$.

- **C9 — Proposition (Exactness of the 38-State Automaton) [`prop:automaton`].** For every rooted tree $T$ and every root state $s$, we have $s \in S(T)$ if and only if $T$ admits a good partition satisfying Conditions (1)–(4) whose root state at the root of $T$ is $s$.

Define the ladder rooted trees:
$P_2 = \mathrm{lift}(L)$, $P_3 = \mathrm{lift}(P_2)$, $A = \mathrm{merge}(P_2, P_3)$, $L_A = \mathrm{lift}(A)$, $B = \mathrm{merge}(P_2, L_A, L_A)$, $L_B = \mathrm{lift}(B)$, $C = \mathrm{merge}(P_2, L_A, L_B)$, $L_C = \mathrm{lift}(C)$, $D = \mathrm{merge}(P_2, P_3, L_C)$, $G_{53} = \mathrm{lift}(D)$. Counting vertices gives $|V(D)| = 20$ and $|V(G_{53})| = 21$, with maximum degree $4$ throughout.

- **C10 — Lemma (Surviving States of $G_{53}$) [`lem:g53`].** The 21-vertex rooted tree $G_{53}$ has surviving root-state set $S(G_{53}) = \{(0, 0, M_L),\; (0, L_2, 0),\; (L_2, 0, 0)\}$.

When a rooted tree $T$ is attached privately to a host graph $G$, meaning there is an injective induced embedding $\varphi : V(T) \hookrightarrow V(G)$ such that no non-root vertex $\varphi(i)$ ($i \ne 0$) has any neighbor outside $\varphi(V(T))$, its root-state restriction persists unchanged.

- **C11 — Lemma (Root-State Heritability) [`lem:attached`].** Let $G$ be a simple graph containing a privately attached copy $\varphi$ of a rooted tree $T$, and let $c$ be a good partition of $G$. Then the restriction of $c$ to the edges of the attached copy has a root state at the root of $T$ belonging to $S(T)$.

### Section 4 Definitions & Statements: Mode Dichotomy and Binary Gadgets (C12–C16)

A *$G_{53}$-node* in a host graph $G$ is a vertex $g$ carrying a privately attached copy of $G_{53}$ at its root and having exactly two distinct neighbors $e_1, e_2$ outside that copy. Under a good partition $c$ of $G$, we say that $g$ is in *mode $1$* when both outside edges $(g, e_1)$ and $(g, e_2)$ belong to $E_1$, and in *mode $0$* otherwise.

- **C12 — Lemma (Mode Dichotomy) [`lem:dichotomy`].** Let $g$ be a $G_{53}$-node with outside neighbors $e_1 \ne e_2$ in a graph $G$, and let $c$ be any good partition of $G$. Then exactly one of the following two cases holds:
  1. *(Mode $1$)* The attached copy of $G_{53}$ has root state $(0, 0, M_L)$ at $g$, and both outside edges $(g, e_1)$ and $(g, e_2)$ lie in $E_1$.
  2. *(Mode $0$)* The attached copy of $G_{53}$ has root state $(L_2, 0, 0)$ at $g$, and neither outside edge $(g, e_1)$ nor $(g, e_2)$ lies in $E_1$.

- **C13 — Lemma (Wire Inverter and Variable Hub) [`lem:inverter`].** Let $g_1 \ne g_2$ be two $G_{53}$-nodes joined through a degree-$2$ vertex $f$ with $N_G(f) = \{g_1, g_2\}$. In every good partition of $G$, the nodes $g_1$ and $g_2$ have opposite modes.

A *fan-out junction* consists of an input $G_{53}$-node $g_{\mathrm{in}}$, a degree-$3$ vertex $z$ adjacent to $g_{\mathrm{in}}$ and two degree-$2$ vertices $f_L, f_R$, and two output $G_{53}$-nodes $g_L, g_R$ adjacent to $f_L$ and $f_R$ respectively (with all named vertices distinct).

- **C14 — Lemma (Fan-Out Soundness at Mode One) [`lem:fanout-one`].** In any good partition of a graph $G$ containing a fan-out junction, if $g_{\mathrm{in}}$ is in mode $1$, then both $g_L$ and $g_R$ are also in mode $1$.

- **C15 — Lemma (Fan-Out Exactness at Mode Zero) [`lem:fanout-zero`].** In any good partition of a graph $G$ containing a fan-out junction, if $g_{\mathrm{in}}$ is in mode $0$, then $g_L$ and $g_R$ cannot both be in mode $1$.

A *clause gadget* consists of a degree-$3$ vertex $q$ joined to three distinct degree-$2$ port vertices $f_1, f_2, f_3$, where each $f_j$ is joined to a $G_{53}$-node $g_j$.

- **C16 — Lemma (Clause Soundness) [`lem:clause`].** In any good partition of a graph $G$ containing a clause gadget, the three terminal $G_{53}$-nodes $g_1, g_2, g_3$ cannot all be in mode $1$.

### Section 5 Supporting Readability Lower Bounds (C17–C19)

- **C17 — Proposition (Length-2 Lower Bound on the Subtree $D$) [`prop:lower2`].** The 20-vertex rooted tree $D = \mathrm{merge}(P_2, P_3, L_C)$ satisfies $r(D) \ge 3$ under every bipartition.

- **C18 — Proposition (61-Vertex Witness $T_{61}$) [`prop:t61`].** The 61-vertex rooted tree $T_{61} = \mathrm{merge}(G_{53}, G_{53}, G_{53})$ satisfies $r(T_{61}) \ge 4$ under every bipartition.

- **C19 — Proposition (32-Vertex Witness $T_{32}$) [`prop:t32`].** The 32-vertex rooted tree $T_{32} = \mathrm{merge}(P_2, L_B, L_B, L_B)$ satisfies $r(T_{32}) \ge 4$ under every bipartition.
