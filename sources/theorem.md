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
