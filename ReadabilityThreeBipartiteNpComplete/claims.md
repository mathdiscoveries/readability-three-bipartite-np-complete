# Lean-facing claims: readability-three-bipartite-np-complete

Target `ReadabilityThreeBipartiteNpComplete`; frozen statements in
`ReadabilityThreeBipartiteNpComplete/Spec.lean` (sha256
`d59b632479dac32af0b39eb55b8eb94d09e3b07286e165c2facd1adba856d8a8`, append-only
C9–C19 expansion `188f27d` by fresh locked Anthropic `claude-opus-5-5` session
`c180a280-3a1f-448a-b2f6-2382d99de05d` over the 7-theorem baseline `67bf16a`),
**18** compared Lean claims (`C1`–`C7`, `C9`–`C19`) plus **1** outside-Lean
complexity-class wrapper (`C8`), **19** claims total. All 940 public
declarations (including all 18 compared statements and all supporting
decomposition theorems in `Main.lean` and `SupportingClaims.lean`) are
axiom-checked in `Verify.lean` (pure kernel, standard axioms only).

Scope ceiling: constant `k = 3` case of "is r(G) <= k?" and the hardness
direction of Problem 1 (Milanic, IWOCA 2015; Chikhi et al.). Does NOT settle
constant k >= 4, membership in NP with k part of the input, fixed alphabet
sizes, or directed graphs.

## Source

Every `informal_statement` below occurs verbatim (whitespace-normalised) in
`sources/theorem-v2.md` (sha256
`40085640c79ffa4ad541b0dc722056815fa3e3d7b8c10711f46592b989a78763`; Part 1
lines 1–134 byte-identical to `sources/theorem.md`, sha256
`0becba7ad27c682aeb478fffc984b0b14f6e8d4cd8dc4e108311dabc06625ab3`; Part 2
lines 139–204 verbatim Paper Draft 1 supporting definitions and `C9`–`C19`).

## Claims with a Spec theorem (18 of 18 compared)

| claim_id | is_main | informal_statement (verbatim from `sources/theorem-v2.md`) | Spec theorem | Blind theorem | Equiv bridge | Non-vacuity witness |
|---|---|---|---|---|---|---|
| C1 | true | From connected 3-SAT, the graph G(Phi) of source section 5 with padding k = ceil(g/8) is connected, bipartite, twin-free, has Delta <= 4 and girth >= g, has size polynomial in \|Phi\| for fixed g, and satisfies r(G(Phi)) <= 3 iff Phi is satisfiable. Moreover r(G(Phi)) >= 3 for every Phi (addendum section 5), so r(G(Phi)) = 3 iff Phi is satisfiable, and r(G(Phi)) >= 4 otherwise. | `reduction` | `theorem2_reduction` | `theorem2_of_reduction` | `Sanity.reduction_nonvacuous` |
| C2 | true | certificate: a length-3 labeling over at most 3\|V\| symbols | `readLe_three_iff_certificate` | `proposition1_np_certificate` | `certificate_statement_iff` | `Sanity.readLe_three_iff_certificate_nonvacuous` |
| C3 | true | on every connected twin-free bipartite graph G with Delta(G) <= 4 and girth(G) >= g (any fixed g >= 8), returns either (a) a feasible overlap labeling of G of maximum length L with r(G) <= L <= rho r(G), or (b) a number A with r(G) <= A <= rho r(G). | `gap_one_sided` | `corollary2_one_sided_red` | `gap_one_sided_bridge` | `Sanity.gap_one_sided_nonvacuous` |
| C4 | true | For an algorithm returning a two-sided estimate A with r(G)/rho <= A <= rho r(G), the same holds for every rho < sqrt(4/3). | `gap_two_sided` | `corollary2_two_sided_red` | `gap_two_sided_bridge` | `Sanity.gap_two_sided_nonvacuous` |
| C5 | false | **Lemma 1 (padding).** r(G) <= 3 iff G has an overlap labeling with every string of length exactly 3. | `padding` | `lemma1_padding` | `padding_iff` | `Sanity.padding_nonvacuous` |
| C6 | false | (=>) If G is twin-free and C4-free and r(G) <= 3, then E has a partition E1 u E2 u E3 with: (1) every component of (V, E1) is a star; (2) every component of (V, E2) is a star, and every leaf x of an E2-star with at least 2 edges has deg_E1(x) = 0; (3) E3 is a matching; (4) every (u, v) in E3 has min(deg_E2(u), deg_E2(v)) = 0. | `thm1_nec` | `theorem1_necessity` | `necessity_iff` | `Sanity.thm1_nec_nonvacuous` |
| C7 | false | (<=) If girth(G) >= 8 and E has such a partition, then r(G) <= 3, by an explicit length-3 labeling. | `thm1_suf` | `theorem1_sufficiency` | `sufficiency_iff` | `Sanity.thm1_suf_nonvacuous` |
| C9 | false | For every rooted tree $T$ and every root state $s$, we have $s \in S(T)$ if and only if $T$ admits a good partition satisfying Conditions (1)–(4) whose root state at the root of $T$ is $s$. | `automaton_exact` | `proposition_automaton_exact` | `automaton_exact_iff` | `Sanity.automaton_exact_nonvacuous` |
| C10 | false | The 21-vertex rooted tree $G_{53}$ has surviving root-state set $S(G_{53}) = \{(0, 0, M_L),\; (0, L_2, 0),\; (L_2, 0, 0)\}$. | `states_G53` | `lemma_g53_surviving_states` | `states_G53_iff` | *(0-binder unconditional)* |
| C11 | false | Let $G$ be a simple graph containing a privately attached copy $\varphi$ of a rooted tree $T$, and let $c$ be a good partition of $G$. Then the restriction of $c$ to the edges of the attached copy has a root state at the root of $T$ belonging to $S(T)$. | `rootState_attached` | `lemma_root_state_heritability` | `rootState_attached_bridge` | `Sanity.rootState_attached_nonvacuous` |
| C12 | false | Let $g$ be a $G_{53}$-node with outside neighbors $e_1 \ne e_2$ in a graph $G$, and let $c$ be any good partition of $G$. Then exactly one of the following two cases holds: 1. *(Mode $1$)* The attached copy of $G_{53}$ has root state $(0, 0, M_L)$ at $g$, and both outside edges $(g, e_1)$ and $(g, e_2)$ lie in $E_1$. 2. *(Mode $0$)* The attached copy of $G_{53}$ has root state $(L_2, 0, 0)$ at $g$, and neither outside edge $(g, e_1)$ nor $(g, e_2)$ lies in $E_1$. | `mode_dichotomy` | `lemma_mode_dichotomy` | `mode_dichotomy_bridge` | `Sanity.mode_dichotomy_nonvacuous` |
| C13 | false | Let $g_1 \ne g_2$ be two $G_{53}$-nodes joined through a degree-$2$ vertex $f$ with $N_G(f) = \{g_1, g_2\}$. In every good partition of $G$, the nodes $g_1$ and $g_2$ have opposite modes. | `inverter` | `lemma_wire_inverter` | `inverter_bridge` | `Sanity.inverter_nonvacuous` |
| C14 | false | In any good partition of a graph $G$ containing a fan-out junction, if $g_{\mathrm{in}}$ is in mode $1$, then both $g_L$ and $g_R$ are also in mode $1$. | `fanout_one` | `lemma_fanout_soundness_mode_one` | `fanout_one_bridge` | `Sanity.fanout_one_nonvacuous` |
| C15 | false | In any good partition of a graph $G$ containing a fan-out junction, if $g_{\mathrm{in}}$ is in mode $0$, then $g_L$ and $g_R$ cannot both be in mode $1$. | `fanout_zero` | `lemma_fanout_exactness_mode_zero` | `fanout_zero_bridge` | `Sanity.fanout_zero_nonvacuous` |
| C16 | false | In any good partition of a graph $G$ containing a clause gadget, the three terminal $G_{53}$-nodes $g_1, g_2, g_3$ cannot all be in mode $1$. | `clause_sound` | `lemma_clause_soundness` | `clause_sound_bridge` | `Sanity.clause_sound_nonvacuous` |
| C17 | false | The 20-vertex rooted tree $D = \mathrm{merge}(P_2, P_3, L_C)$ satisfies $r(D) \ge 3$ under every bipartition. | `lower2_D` | `proposition_lower_bound_D` | `lower2_D_iff` | *(0-binder unconditional; bipartition witnessed by `Sanity.treeD_not_readLe_two_nonvacuous`)* |
| C18 | false | The 61-vertex rooted tree $T_{61} = \mathrm{merge}(G_{53}, G_{53}, G_{53})$ satisfies $r(T_{61}) \ge 4$ under every bipartition. | `t61_read_ge_four` | `proposition_witness_T61` | `t61_read_ge_four_iff` | *(0-binder unconditional; bipartition witnessed by `Sanity.T61_not_readLe_three_nonvacuous`)* |
| C19 | false | The 32-vertex rooted tree $T_{32} = \mathrm{merge}(P_2, L_B, L_B, L_B)$ satisfies $r(T_{32}) \ge 4$ under every bipartition. | `t32_read_ge_four` | `proposition_witness_T32` | `t32_read_ge_four_iff` | *(0-binder unconditional; bipartition witnessed by `Sanity.T32_not_readLe_three_nonvacuous`)* |

## Outside-Lean claim (NP wrapper, 1 claim)

| claim_id | is_main | outside_lean_class | informal_statement (verbatim from `sources/theorem-v2.md`) | outside_lean_barrier |
|---|---|---|---|---|
| C8 | false | `external_literature_not_in_mathlib` | **Theorem 2.** For every fixed integer g >= 8, READ<=3 restricted to connected, twin-free bipartite graphs G with girth(G) >= g and Delta(G) <= 4 is NP-complete. | Complexity-class wrapper ("NP-complete", "NP-hard", "unless P = NP", NP-hardness of 3-SAT via Cook 1971 / Levin 1973 / Karp 1972, and polynomial running time of `redCode` and `certCheck` on a Turing machine): Mathlib v4.35.0 has no P or NP complexity classes, no polynomial-time many-one reducibility, and no Cook-Levin theorem; it defines `Turing.TM2ComputableInPolyTime` (`Mathlib/Computability/TuringMachine/Computable.lean:174`) but proves it only for the identity function (`idComputableInPolyTime`, line 216), while `TM2ComputableInPolyTime.comp` is an open `proof_wanted` (`Wanted/Computability/TuringMachine/Computable.lean:20`), leaving the polynomial-time TM claim outside Lean (estimated 400 to 700 hours of machine-library work; lean-factory ruling 2026-12-01 12:11Z). |

Every Spec theorem name above is in `ReadabilityThreeBipartiteNpComplete`, every
Blind theorem in `ReadabilityThreeBipartiteNpCompleteBlind`, and every bridge in
`ReadabilityThreeBipartiteNpComplete.SpecEquiv`. All 18 compared statements live
in `Challenge.lean` (byte-identical to `Spec.lean`) and are discharged in
`Solution.lean` (`comparator.json`, 151 declarations checked with 0 mismatches).
Note that C1–C4 formalize the complete mathematical content of Theorem 2
(reduction + certificate) and Corollary 2 (one-sided and two-sided gaps),
C5–C7 formalize Lemma 1 and Theorem 1, C9–C19 formalize the 11 Draft 1
supporting propositions and lemmas, and C8 isolates only the
complexity-class/Turing-machine wrapper outside Lean (`is_main: false` in
`fidelity.json` per `gates_lean.py:2022`).
