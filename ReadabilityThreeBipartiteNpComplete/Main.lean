/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Automaton
public import ReadabilityThreeBipartiteNpComplete.Gadget.Reduction
public import ReadabilityThreeBipartiteNpComplete.Gadgets
public import ReadabilityThreeBipartiteNpComplete.Overlap
public import ReadabilityThreeBipartiteNpComplete.Padding
public import ReadabilityThreeBipartiteNpComplete.States
public import ReadabilityThreeBipartiteNpComplete.Theorem1
public import ReadabilityThreeBipartiteNpComplete.Theorem1Nec
public import ReadabilityThreeBipartiteNpComplete.Trees

set_option autoImplicit false
-- The restated statements keep the Spec binder `hb` by name. Some proofs, including
-- `padding` and `readLe_three_iff_certificate`, do not use it.
set_option linter.unusedVariables false

/-! This module proves 13 of the 18 theorems in `Challenge.lean` along with supporting results.
`SupportingClaims.lean` proves the other five (`automaton_exact`, `rootState_attached`,
`lower2_D`, `t61_read_ge_four` and `t32_read_ge_four`). -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete

section Graphs

variable {V : Type*}

/-- Lemma 1 (padding): `r(G) ≤ 3` iff `G` has an overlap labeling with every string of length
exactly 3. -/
theorem padding [Finite V] (G : SimpleGraph V) (side : V → Bool) (hb : IsBip G side) :
    ReadLe G side 3 ↔ ∃ ℓ : V → List ℕ, IsLabeling G side ℓ ∧ ∀ x, (ℓ x).length = 3 :=
  padding_aux G side

/-- Proposition 1 (certificate): `r(G) ≤ 3` iff there is a labeling by strings of length 3 over
the `3|V|` symbols `0, …, 3|V| - 1`. -/
theorem readLe_three_iff_certificate [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) :
    ReadLe G side 3 ↔ ∃ ℓ : V → List (Fin (3 * Fintype.card V)),
      IsLabeling G side (fun x => (ℓ x).map Fin.val) ∧ ∀ x, (ℓ x).length = 3 :=
  readLe_three_iff_certificate_aux G side

/-- `r(G) ≤ k` holds exactly when the number `r(G)` is at most `k`. -/
theorem readLe_iff_readability_le [Finite V] (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) (k : ℕ) :
    ReadLe G side k ↔ readability G side ≤ k :=
  readLe_iff_readability_le_aux G side k

/-- Theorem 1 (⇒): a twin-free `C₄`-free bipartite graph with `r(G) ≤ 3` has a partition with
conditions (1)-(4). -/
theorem thm1_nec [Finite V] (G : SimpleGraph V) (side : V → Bool) (hb : IsBip G side)
    (ht : TwinFree G side) (h4 : C4Free G) (h : ReadLe G side 3) :
    ∃ c, IsGoodPartition G c :=
  thm1_nec_aux G side hb ht h4 h

/-- Theorem 1 (⇐): a finite bipartite graph of girth at least 8 with a partition satisfying (1)-(4)
has `r(G) ≤ 3`. -/
theorem thm1_suf [Finite V] (G : SimpleGraph V) (side : V → Bool) (hb : IsBip G side)
    (h8 : (8 : ℕ∞) ≤ G.egirth) (h : ∃ c, IsGoodPartition G c) : ReadLe G side 3 :=
  thm1_suf_aux G side hb h8 h

/-- Theorem 1 as a characterization: on finite twin-free bipartite graphs of girth at least 8,
`r(G) ≤ 3` iff a partition with (1)-(4) exists. -/
theorem thm1 [Finite V] (G : SimpleGraph V) (side : V → Bool) (hb : IsBip G side)
    (ht : TwinFree G side) (h8 : (8 : ℕ∞) ≤ G.egirth) :
    ReadLe G side 3 ↔ ∃ c, IsGoodPartition G c :=
  thm1_aux G side hb ht h8

end Graphs

/-- The Boolean overlap test decides `Overlaps`. -/
theorem overlapsB_iff (x y : List ℕ) : overlapsB x y = true ↔ Overlaps x y :=
  overlapsB_iff_aux x y

/-- The certificate check decides "`ℓ` is an overlap labeling by strings of length at most 3". -/
theorem certCheck_iff (n : ℕ) (E : List (ℕ × ℕ)) (side : Fin n → Bool) (ℓ : Fin n → List ℕ) :
    certCheck n E side ℓ = true ↔
      IsLabeling (edgeGraph n E) side ℓ ∧ ∀ x, (ℓ x).length ≤ 3 :=
  certCheck_iff_aux n E side ℓ

/-- There are exactly 38 valid states. -/
theorem card_valid : (Finset.univ.filter RootState.Valid).card = 38 :=
  card_valid_aux

/-- The vertex counts of the ladder: `D` has 20, `G₅₃` 21, `T₆₁` 61 and `T₃₂` 32 vertices. -/
theorem tree_sizes : tD.n + 1 = 20 ∧ G53.n + 1 = 21 ∧ T61.n + 1 = 61 ∧ T32.n + 1 = 32 :=
  tree_sizes_aux

/-- `S(P₂) = {(L1, 0, 0), (0, L1F, 0), (0, 0, MF)}`. -/
theorem states_P2 :
    tP2.states = {(.L1, .zero, .zero), (.zero, .L1F, .zero), (.zero, .zero, .MF)} :=
  states_P2_aux

/-- `S(P₃) = H₇`, the seven states a lifted tree can have. -/
theorem states_P3 :
    tP3.states = {(.zero, .zero, .MF), (.zero, .zero, .ML), (.zero, .L1F, .zero),
      (.zero, .L1L, .zero), (.zero, .L2, .zero), (.L1, .zero, .zero), (.L2, .zero, .zero)} :=
  states_P3_aux

/-- `S(L_A) = H₇ \ {(0, L1F, 0)}`. -/
theorem states_LA :
    tLA.states = {(.zero, .zero, .MF), (.zero, .zero, .ML), (.zero, .L1L, .zero),
      (.zero, .L2, .zero), (.L1, .zero, .zero), (.L2, .zero, .zero)} :=
  states_LA_aux

/-- `S(L_B)` has the five states that block a second edge of their own colour. -/
theorem states_LB :
    tLB.states = {(.zero, .zero, .MF), (.zero, .zero, .ML), (.zero, .L1L, .zero),
      (.zero, .L2, .zero), (.L2, .zero, .zero)} :=
  states_LB_aux

/-- `S(L_C) = {(0, 0, ML), (0, L1L, 0), (0, L2, 0), (L2, 0, 0)}`. -/
theorem states_LC :
    tLC.states = {(.zero, .zero, .ML), (.zero, .L1L, .zero), (.zero, .L2, .zero),
      (.L2, .zero, .zero)} :=
  states_LC_aux

/-- C10 (surviving states of `G₅₃`): the 21-vertex rooted tree `G₅₃` has
`S(G₅₃) = {(0, 0, M_L), (0, L₂, 0), (L₂, 0, 0)}`. -/
theorem states_G53 :
    G53.n + 1 = 21 ∧
      G53.states = {(S1.zero, S2.zero, S3.ML), (S1.zero, S2.L2, S3.zero),
        (S1.L2, S2.zero, S3.zero)} :=
  ⟨tree_sizes_aux.2.1, states_G53_aux⟩

/-- No root state survives in `T₆₁ = 3 ⊙ G₅₃`. -/
theorem states_T61 : T61.states = ∅ :=
  states_T61_aux

/-- No root state survives in `T₃₂ = merge(P₂, L_B, L_B, L_B)`. -/
theorem states_T32 : T32.states = ∅ :=
  states_T32_aux

/-- The automaton is exact: `S(T)` computed by the `lift` and `merge` rules is the set of root
states of the partitions of `T` satisfying (1)-(4). -/
theorem states_spec (T : RTree) (s : RootState) :
    s ∈ T.states ↔ ∃ c, IsGoodPartition T.graph c ∧ HasRootState T.graph c 0 s :=
  states_spec_aux T s

section Attached

variable {V : Type*}

/-- Root-state heritability (Lemma 2, second part): a partition of `G` with (1)-(4), restricted
to an attached copy of `T`, gives the root a state in `S(T)`. -/
theorem states_attached (G : SimpleGraph V) (T : RTree) (φ : Fin (T.n + 1) → V)
    (hφ : IsAttached G T φ) (c : Sym2 V → Fin 3) (hc : IsGoodPartition G c) :
    ∃ s ∈ T.states, HasRootState T.graph (fun e => c (e.map φ)) 0 s :=
  states_attached_aux G T φ hφ c hc

/-- C12 (mode dichotomy): let `g = φ 0` be a `G₅₃`-node with outside neighbours `e₁ ≠ e₂`, and
let `c` be a partition of `G` satisfying conditions (1)-(4). Then exactly one of the following
holds: (mode 1) the attached copy of `G₅₃` has root state `(0, 0, M_L)` at `g` and both edges
`(g, e₁)`, `(g, e₂)` lie in `E₁`; (mode 0) the attached copy has root state `(L₂, 0, 0)` at `g`
and neither `(g, e₁)` nor `(g, e₂)` lies in `E₁`. -/
theorem mode_dichotomy (G : SimpleGraph V) (φ : Fin (G53.n + 1) → V) (e₁ e₂ : V)
    (hg : IsG53Node G φ e₁ e₂) (c : Sym2 V → Fin 3) (hc : IsGoodPartition G c) :
    Xor'
      (HasRootState G53.graph (c ∘ Sym2.map φ) 0 (S1.zero, S2.zero, S3.ML) ∧
        ModeOne G c (φ 0) e₁ e₂)
      (HasRootState G53.graph (c ∘ Sym2.map φ) 0 (S1.L2, S2.zero, S3.zero) ∧
        ¬(colourClass G c 0).Adj (φ 0) e₁ ∧ ¬(colourClass G c 0).Adj (φ 0) e₂) :=
  (mode_dichotomy_aux G φ e₁ e₂ hg c hc).elim
    (fun h => Or.inl ⟨⟨h.1, h.2⟩, fun hq => hq.2.1 h.2.1⟩)
    (fun h => Or.inr ⟨h, fun hp => h.2.1 hp.2.1⟩)

/-- C13 (wire inverter and variable hub): let `g₁ = φ₁ 0` and `g₂ = φ₂ 0` be distinct
`G₅₃`-nodes joined through a vertex `f` with `N(f) = {g₁, g₂}`, where `f` is an outside neighbour
of each (their other outside neighbours are `a₁`, `a₂`). In every partition of `G` satisfying
conditions (1)-(4), `g₁` and `g₂` have opposite modes. -/
theorem inverter (G : SimpleGraph V) (φ₁ φ₂ : Fin (G53.n + 1) → V) (f a₁ a₂ : V)
    (h₁ : IsG53Node G φ₁ f a₁) (h₂ : IsG53Node G φ₂ f a₂) (hne : φ₁ 0 ≠ φ₂ 0)
    (hf : G.neighborSet f = {φ₁ 0, φ₂ 0}) (c : Sym2 V → Fin 3) (hc : IsGoodPartition G c) :
    (ModeOne G c (φ₁ 0) f a₁ ↔ ¬ModeOne G c (φ₂ 0) f a₂) :=
  inverter_aux G φ₁ φ₂ f a₁ a₂ h₁ h₂ hne hf c hc

/-- Lemma 5 (1) (soundness of 1-propagation): if `g_in` is in mode 1 then so are `g_L` and
`g_R`. -/
theorem fanout_one (G : SimpleGraph V) (φ₀ φL φR : Fin (G53.n + 1) → V) (z fL fR x₀ yL yR : V)
    (h : IsFanout G φ₀ φL φR z fL fR x₀ yL yR) (c : Sym2 V → Fin 3)
    (hc : IsGoodPartition G c) (h₀ : ModeOne G c (φ₀ 0) z x₀) :
    ModeOne G c (φL 0) fL yL ∧ ModeOne G c (φR 0) fR yR :=
  fanout_one_aux G φ₀ φL φR z fL fR x₀ yL yR h c hc h₀

/-- Lemma 5 (2) (exactness at 0; used by no other statement here): if `g_in` is in mode 0 then
`g_L` and `g_R` are not both in mode 1. -/
theorem fanout_zero (G : SimpleGraph V) (φ₀ φL φR : Fin (G53.n + 1) → V) (z fL fR x₀ yL yR : V)
    (h : IsFanout G φ₀ φL φR z fL fR x₀ yL yR) (c : Sym2 V → Fin 3)
    (hc : IsGoodPartition G c) (h₀ : ¬ModeOne G c (φ₀ 0) z x₀) :
    ¬(ModeOne G c (φL 0) fL yL ∧ ModeOne G c (φR 0) fR yR) :=
  fanout_zero_aux G φ₀ φL φR z fL fR x₀ yL yR h c hc h₀

/-- C16 (clause soundness): let `q` have exactly the three distinct neighbours `f₁, f₂, f₃`, and
let each port `fⱼ` have exactly the two neighbours `q` and `gⱼ = φⱼ 0`, where `gⱼ` is a
`G₅₃`-node with outside neighbours `fⱼ` and `aⱼ`. In every partition of `G` satisfying
conditions (1)-(4), the nodes `g₁, g₂, g₃` are not all in mode 1. -/
theorem clause_sound (G : SimpleGraph V) (φ₁ φ₂ φ₃ : Fin (G53.n + 1) → V)
    (q f₁ f₂ f₃ a₁ a₂ a₃ : V) (hq : G.neighborSet q = {f₁, f₂, f₃}) (h₁₂ : f₁ ≠ f₂)
    (h₁₃ : f₁ ≠ f₃) (h₂₃ : f₂ ≠ f₃)
    (hf₁ : G.neighborSet f₁ = {q, φ₁ 0}) (hq₁ : q ≠ φ₁ 0)
    (hf₂ : G.neighborSet f₂ = {q, φ₂ 0}) (hq₂ : q ≠ φ₂ 0)
    (hf₃ : G.neighborSet f₃ = {q, φ₃ 0}) (hq₃ : q ≠ φ₃ 0)
    (hg₁ : IsG53Node G φ₁ f₁ a₁) (hg₂ : IsG53Node G φ₂ f₂ a₂) (hg₃ : IsG53Node G φ₃ f₃ a₃)
    (c : Sym2 V → Fin 3) (hc : IsGoodPartition G c) :
    ¬(ModeOne G c (φ₁ 0) f₁ a₁ ∧ ModeOne G c (φ₂ 0) f₂ a₂ ∧ ModeOne G c (φ₃ 0) f₃ a₃) :=
  clause_sound_aux G φ₁ φ₂ φ₃ q f₁ f₂ f₃ a₁ a₂ a₃ hg₁ hg₂ hg₃ hq h₁₂ h₁₃ h₂₃ hf₁ hf₂ hf₃ hq₁ hq₂ hq₃ c hc

end Attached

/-- `D` (20 vertices, twin-free) has readability at least 3. -/
theorem treeD_not_readLe_two (side : Fin (tD.n + 1) → Bool) (hb : IsBip tD.graph side) :
    ¬ReadLe tD.graph side 2 :=
  treeD_not_readLe_two_aux side hb

/-- `T₆₁` has readability at least 4. -/
theorem T61_not_readLe_three (side : Fin (T61.n + 1) → Bool) (hb : IsBip T61.graph side) :
    ¬ReadLe T61.graph side 3 :=
  T61_not_readLe_three_aux side hb

/-- `T₃₂` has readability at least 4. -/
theorem T32_not_readLe_three (side : Fin (T32.n + 1) → Bool) (hb : IsBip T32.graph side) :
    ¬ReadLe T32.graph side 3 :=
  T32_not_readLe_three_aux side hb

/-- `G(Φ)` is bipartite. -/
theorem GPhi_bipartite (Φ : CNF3) (g : ℕ) : ∃ side, IsBip (GPhi Φ g) side :=
  GPhi_bipartite_aux Φ g

/-- `G(Φ)` is twin-free, has maximum degree at most 4 and girth at least `g`. -/
theorem GPhi_structure (Φ : CNF3) (g : ℕ) (hg : 8 ≤ g) (side : Fin (gadgetCode Φ (padK g)).1 → Bool)
    (hb : IsBip (GPhi Φ g) side) :
    TwinFree (GPhi Φ g) side ∧ MaxDegreeLe (GPhi Φ g) 4 ∧ (g : ℕ∞) ≤ (GPhi Φ g).egirth :=
  GPhi_structure_aux Φ g hg side hb

/-- `G(Φ)` is connected when the variable-clause incidence graph of `Φ` is connected. -/
theorem GPhi_connected (Φ : CNF3) (g : ℕ) (hc : (incidenceGraph Φ).Connected) :
    (GPhi Φ g).Connected :=
  GPhi_connected_aux Φ g hc

/-- Correctness of the reduction: `r(G(Φ)) ≤ 3` iff `Φ` is satisfiable. -/
theorem GPhi_sat_iff (Φ : CNF3) (g : ℕ) (hg : 8 ≤ g) (side : Fin (gadgetCode Φ (padK g)).1 → Bool)
    (hb : IsBip (GPhi Φ g) side) : Sat Φ ↔ ReadLe (GPhi Φ g) side 3 :=
  GPhi_sat_iff_aux Φ g hg side hb

/-- `r(G(Φ)) ≥ 3` for every formula with at least one clause. -/
theorem GPhi_not_readLe_two (Φ : CNF3) (hΦ : Φ ≠ []) (g : ℕ) (hg : 8 ≤ g)
    (side : Fin (gadgetCode Φ (padK g)).1 → Bool) (hb : IsBip (GPhi Φ g) side) :
    ¬ReadLe (GPhi Φ g) side 2 :=
  GPhi_not_readLe_two_aux Φ hΦ g hg side hb

/-- The size of `G(Φ)` is at most `2000 m (m + g)` vertices for `m` clauses. -/
theorem GPhi_size (Φ : CNF3) (g : ℕ) :
    (gadgetCode Φ (padK g)).1 ≤ 2000 * Φ.length * (Φ.length + g) :=
  GPhi_size_aux Φ g

/-- Connectifying keeps satisfiability. -/
theorem connectify_sat (Φ : CNF3) : Sat (connectify Φ) ↔ Sat Φ :=
  connectify_sat_aux Φ

/-- A connectified formula with at least one clause has a connected incidence graph. -/
theorem connectify_connected (Φ : CNF3) (hΦ : Φ ≠ []) :
    (incidenceGraph (connectify Φ)).Connected :=
  connectify_connected_aux Φ hΦ

/-- Theorem 2, reduction half: for `g ≥ 8` and every 3-CNF `Φ` with at least one clause, the
graph `red Φ g` is connected and bipartite; for every bipartition it is twin-free, has maximum
degree at most 4 and girth at least `g`, satisfies `r ≤ 3` iff `Φ` is satisfiable, and has
`r ≥ 3`; and it has at most `32000 m (m + g)` vertices for `m` clauses. -/
theorem reduction (Φ : CNF3) (hΦ : Φ ≠ []) (g : ℕ) (hg : 8 ≤ g) :
    (red Φ g).Connected ∧ (∃ side, IsBip (red Φ g) side) ∧
    (∀ side, IsBip (red Φ g) side →
      TwinFree (red Φ g) side ∧ MaxDegreeLe (red Φ g) 4 ∧ (g : ℕ∞) ≤ (red Φ g).egirth ∧
      (Sat Φ ↔ ReadLe (red Φ g) side 3) ∧ ¬ReadLe (red Φ g) side 2) ∧
    (redCode Φ g).1 ≤ 32000 * Φ.length * (Φ.length + g) :=
  reduction_aux Φ hΦ g hg

/-- Computing `r` decides `READ≤3` on the reduction's graphs: `Φ` is satisfiable iff
`r(red Φ g) ≤ 3`. -/
theorem sat_iff_readability_le_three (Φ : CNF3) (g : ℕ) (hg : 8 ≤ g)
    (side : Fin (redCode Φ g).1 → Bool) (hb : IsBip (red Φ g) side) :
    Sat Φ ↔ readability (red Φ g) side ≤ 3 :=
  sat_iff_readability_le_three_aux Φ g hg side hb

/-- Corollary 2, one-sided convention.
For any 3-CNF formula `Φ`, natural number `g ≥ 8` and bipartition
`side` of `red Φ g`, let `r = readability (red Φ g) side`.
For real numbers `ρ` and `A` with `ρ < 4/3` and `r ≤ A ≤ ρ r`,
`Φ` is satisfiable iff `A < 4`. -/
theorem gap_one_sided (Φ : CNF3) (g : ℕ) (hg : 8 ≤ g) (side : Fin (redCode Φ g).1 → Bool)
    (hb : IsBip (red Φ g) side) (ρ A : ℝ) (hρ : ρ < 4 / 3)
    (h₁ : (readability (red Φ g) side : ℝ) ≤ A) (h₂ : A ≤ ρ * readability (red Φ g) side) :
    Sat Φ ↔ A < 4 :=
  gap_one_sided_aux Φ g hg side hb ρ A hρ h₁ h₂

/-- Corollary 2, two-sided convention.
For any 3-CNF formula `Φ`, natural number `g ≥ 8` and bipartition
`side` of `red Φ g`, let `r = readability (red Φ g) side`.
For real numbers `ρ` and `A` with `0 < ρ`, `ρ² < 4/3` and `r / ρ ≤ A ≤ ρ r`,
`Φ` is satisfiable iff `A < 4 / ρ`. -/
theorem gap_two_sided (Φ : CNF3) (g : ℕ) (hg : 8 ≤ g) (side : Fin (redCode Φ g).1 → Bool)
    (hb : IsBip (red Φ g) side) (ρ A : ℝ) (h₀ : 0 < ρ) (hρ : ρ ^ 2 < 4 / 3)
    (h₁ : (readability (red Φ g) side : ℝ) / ρ ≤ A) (h₂ : A ≤ ρ * readability (red Φ g) side) :
    Sat Φ ↔ A < 4 / ρ :=
  gap_two_sided_aux Φ g hg side hb ρ A h₀ hρ h₁ h₂

end ReadabilityThreeBipartiteNpComplete
