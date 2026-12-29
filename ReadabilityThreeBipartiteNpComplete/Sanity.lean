/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Main
public import ReadabilityThreeBipartiteNpComplete.SupportingClaims
public import ReadabilityThreeBipartiteNpComplete.SanityHelpers

set_option autoImplicit false

/-! Sanity checks for the statements of `Spec`. Nothing here uses a theorem of `Spec` as
a proof term; only its definitions are used.

**Non-vacuity.** For every theorem `foo` of `Spec` with hypotheses there is `foo_nonvacuous`,
which proves the hypotheses of `foo` jointly satisfiable (at universe `Type`). Unconditional
statements with zero outer hypotheses (`states_G53`, `lower2_D`, `t61_read_ge_four`,
`t32_read_ge_four`) have no outer hypotheses to witness (no `True := trivial` stubs); bipartition
existence for `D`, `T₆₁`, and `T₃₂` is witnessed by `treeD_not_readLe_two_nonvacuous`,
`T61_not_readLe_three_nonvacuous`, and `T32_not_readLe_three_nonvacuous`. The witnesses:
* `K₂ = edgeGraph 2 [(0, 1)]` with parts `{0}`, `{1}`, the labeling `[0], [0]`, a partition with
  (1)-(4), girth `⊤` and no `C₄` (padding, certificate, Theorem 1 both directions);
* `P₂` attached to `K₂` (`states_attached`);
* graphs on `Fin 23`, `Fin 45`, `Fin 69` and `Fin 70` made of private copies of `G₅₃` with an
  explicit partition with (1)-(4) (Lemmas 3, 4, 5 (1), 5 (2) and 6), the fan-out input node in
  mode 1 and in mode 0. Partitions are found by kissat and checked here by a reflected local
  test: a graph with no walk `a - b - c - d`, `a ≠ c`, `b ≠ d`, is a star forest
  (`isStarForest_of_noP4`), and the leaf rule, the matching rule and condition (4) are local;
* depth-parity bipartitions of `D`, `T₆₁` and `T₃₂`;
* `Φ = []` (zero vertices, readability `0`) for the statements about `G(Φ)` and `red` that allow
  it, `G(x₀ ∨ x₀ ∨ ¬x₀)` at `g = 8` (271 vertices, a bipartition as a bit mask) where `Φ ≠ []`
  is required, and `x₀ ∨ x₀ ∨ x₀` for a connected incidence graph.

**Affirmative tests.** Whole-string overlap, two non-overlaps and `overlapsB` on them; the
certificate check on `K₂`; a satisfiable clause repeating a variable with both signs; the eight
sign patterns are unsatisfiable; `connectify` adds `(x ∨ ¬x ∨ w)`; `padK` is `⌈g / 8⌉`; the vertex
counts 459 and 412 of the gadget construction; the switchable automaton with every rule kept
is the automaton of `Spec` (`statesR_std`).

**Counterexample and perturbation checks.** `C₄`-free dropped from Theorem 1 (⇒) (the graph `W`:
girth 4, twin-free, `r ≤ 3`, no partition with (1)-(4)); N1 (stand-alone `G₅₃` has twins);
wrong-s-g53; t32-with-la; g53-edge-moved; lift-with-leaf; leaf-rule-dropped; cond4-dropped;
e2-not-star; string-no-len3; cert-one-symbol; and, on perturbed versions of `G(x₀ ∨ x₀ ∨ ¬x₀)`,
delta5 (`MaxDegreeLe _ 4` fails), twin-tail (twins for every bipartition), and six-cycle
(`egirth ≤ 6`).

**Reduction-level checks.** Perturbations that alter the reduction or sufficiency construction
directly (odd-wire, clause-missing-edge, swapped-literal, and label-skip-s1) are not properties
visible on a single small graph definition and are verified separately from this file. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete.Sanity

open ReadabilityThreeBipartiteNpComplete SimpleGraph

/-! ## Hypothesis witnesses and binder inhabitation
Each `foo_nonvacuous` supplies values for the binders of `foo` and satisfies its hypotheses
jointly (at universe `Type`). Statements with no outer binders have no `True` stubs. -/

/-- Non-vacuity of `padding`: `K₂`. -/
theorem padding_nonvacuous :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (side : V → Bool) (_ : IsBip G side), True :=
  ⟨Fin 2, inferInstance, K2, sideK2, k2_bip, trivial⟩

/-- Non-vacuity of `readLe_three_iff_certificate`: `K₂`. -/
theorem readLe_three_iff_certificate_nonvacuous :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (side : V → Bool) (_ : IsBip G side),
      True :=
  ⟨Fin 2, inferInstance, K2, sideK2, k2_bip, trivial⟩

/-- Non-vacuity of `readLe_iff_readability_le`: `K₂`. -/
theorem readLe_iff_readability_le_nonvacuous :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (side : V → Bool) (_ : IsBip G side)
      (_ : ℕ), True :=
  ⟨Fin 2, inferInstance, K2, sideK2, k2_bip, 3, trivial⟩

/-- Non-vacuity of `thm1_nec`: `K₂`. -/
theorem thm1_nec_nonvacuous :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (side : V → Bool) (_ : IsBip G side)
      (_ : TwinFree G side) (_ : C4Free G) (_ : ReadLe G side 3), True :=
  ⟨Fin 2, inferInstance, K2, sideK2, k2_bip, k2_twinFree, k2_c4Free, k2_readLe, trivial⟩

/-- Non-vacuity of `thm1_suf`: `K₂`. -/
theorem thm1_suf_nonvacuous :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (side : V → Bool) (_ : IsBip G side)
      (_ : (8 : ℕ∞) ≤ G.egirth) (_ : ∃ c, IsGoodPartition G c), True :=
  ⟨Fin 2, inferInstance, K2, sideK2, k2_bip, k2_girth, ⟨_, k2_good⟩, trivial⟩

/-- Non-vacuity of `thm1`: `K₂`. -/
theorem thm1_nonvacuous :
    ∃ (V : Type) (_ : Finite V) (G : SimpleGraph V) (side : V → Bool) (_ : IsBip G side)
      (_ : TwinFree G side) (_ : (8 : ℕ∞) ≤ G.egirth), True :=
  ⟨Fin 2, inferInstance, K2, sideK2, k2_bip, k2_twinFree, k2_girth, trivial⟩

/-- Non-vacuity of `overlapsB_iff`: `[5]`, `[5]`. -/
theorem overlapsB_iff_nonvacuous : ∃ (_ _ : List ℕ), True :=
  ⟨[5], [5], trivial⟩

/-- Non-vacuity of `certCheck_iff`: `K₂`. -/
theorem certCheck_iff_nonvacuous :
    ∃ (n : ℕ) (_ : List (ℕ × ℕ)) (_ : Fin n → Bool) (_ : Fin n → List ℕ), True :=
  ⟨2, [(0, 1)], sideK2, fun _ => [0], trivial⟩


/-- Non-vacuity of `states_spec` / `automaton_exact`: the one-vertex tree. -/
theorem states_spec_nonvacuous : ∃ (_ : RTree) (_ : RootState), True :=
  ⟨.leaf, (.zero, .zero, .zero), trivial⟩

/-- Non-vacuity of `automaton_exact`: the one-vertex tree. -/
theorem automaton_exact_nonvacuous : ∃ (_ : RTree) (_ : RootState), True :=
  states_spec_nonvacuous

/-- `P₂` is attached to `K₂` by the identity. -/
theorem tP2_attached : IsAttached K2 tP2 (emb tP2 0 2 (by decide)) :=
  isAttached_emb _ _ _ (by decide) (by decide)

/-- Non-vacuity of `states_attached` / `rootState_attached`: `P₂` in `K₂`. -/
theorem states_attached_nonvacuous :
    ∃ (V : Type) (G : SimpleGraph V) (T : RTree) (φ : Fin (T.n + 1) → V)
      (_ : IsAttached G T φ) (c : Sym2 V → Fin 3) (_ : IsGoodPartition G c), True :=
  ⟨Fin 2, K2, tP2, _, tP2_attached, _, k2_good, trivial⟩

/-- Non-vacuity of `rootState_attached`: `P₂` in `K₂`. -/
theorem rootState_attached_nonvacuous :
    ∃ (V : Type) (G : SimpleGraph V) (T : RTree) (φ : Fin (T.n + 1) → V)
      (_ : IsAttached G T φ) (c : Sym2 V → Fin 3) (_ : IsGoodPartition G c), True :=
  states_attached_nonvacuous

/-- Non-vacuity of `mode_dichotomy`: `mdCE`. -/
theorem mode_dichotomy_nonvacuous :
    ∃ (V : Type) (G : SimpleGraph V) (φ : Fin (G53.n + 1) → V) (e₁ e₂ : V)
      (_ : IsG53Node G φ e₁ e₂) (c : Sym2 V → Fin 3) (_ : IsGoodPartition G c), True :=
  ⟨Fin 23, _, _, _, _, md_node, _, md_good, trivial⟩

/-- Non-vacuity of `inverter`: `invCE`. -/
theorem inverter_nonvacuous :
    ∃ (V : Type) (G : SimpleGraph V) (φ₁ φ₂ : Fin (G53.n + 1) → V) (f x₁ x₂ : V)
      (_ : IsG53Node G φ₁ f x₁) (_ : IsG53Node G φ₂ f x₂) (_ : φ₁ 0 ≠ φ₂ 0)
      (_ : G.neighborSet f = {φ₁ 0, φ₂ 0}) (c : Sym2 V → Fin 3) (_ : IsGoodPartition G c),
      True :=
  ⟨Fin 45, _, _, _, _, _, _, inv_node₁, inv_node₂, inv_ne, inv_f, _, inv_good, trivial⟩

/-- Non-vacuity of `fanout_one`: `fan1CE`, input in mode 1. -/
theorem fanout_one_nonvacuous :
    ∃ (V : Type) (G : SimpleGraph V) (φ₀ φL φR : Fin (G53.n + 1) → V)
      (z fL fR x₀ yL yR : V) (_ : IsFanout G φ₀ φL φR z fL fR x₀ yL yR) (c : Sym2 V → Fin 3)
      (_ : IsGoodPartition G c) (_ : ModeOne G c (φ₀ 0) z x₀), True :=
  ⟨Fin 69, _, _, _, _, _, _, _, _, _, _, fan1_isFanout, _, fan1_good, fan1_modeOne, trivial⟩

/-- Non-vacuity of `fanout_zero`: `fan0CE`, input in mode 0. -/
theorem fanout_zero_nonvacuous :
    ∃ (V : Type) (G : SimpleGraph V) (φ₀ φL φR : Fin (G53.n + 1) → V)
      (z fL fR x₀ yL yR : V) (_ : IsFanout G φ₀ φL φR z fL fR x₀ yL yR) (c : Sym2 V → Fin 3)
      (_ : IsGoodPartition G c) (_ : ¬ModeOne G c (φ₀ 0) z x₀), True :=
  ⟨Fin 69, _, _, _, _, _, _, _, _, _, _, fan1_isFanout, _, fan0_good, fan0_not_modeOne, trivial⟩

/-- Non-vacuity of `clause_sound`: `clCE`. -/
theorem clause_sound_nonvacuous :
    ∃ (V : Type) (G : SimpleGraph V) (φ₁ φ₂ φ₃ : Fin (G53.n + 1) → V)
      (q f₁ f₂ f₃ a₁ a₂ a₃ : V) (_ : G.neighborSet q = {f₁, f₂, f₃}) (_ : f₁ ≠ f₂)
      (_ : f₁ ≠ f₃) (_ : f₂ ≠ f₃) (_ : G.neighborSet f₁ = {q, φ₁ 0}) (_ : q ≠ φ₁ 0)
      (_ : G.neighborSet f₂ = {q, φ₂ 0}) (_ : q ≠ φ₂ 0) (_ : G.neighborSet f₃ = {q, φ₃ 0})
      (_ : q ≠ φ₃ 0) (_ : IsG53Node G φ₁ f₁ a₁) (_ : IsG53Node G φ₂ f₂ a₂)
      (_ : IsG53Node G φ₃ f₃ a₃) (c : Sym2 V → Fin 3) (_ : IsGoodPartition G c), True :=
  ⟨Fin 70, _, _, _, _, _, _, _, _, _, _, _, cl_q, by decide, by decide, by decide,
    cl_f₁, by decide, cl_f₂, by decide, cl_f₃, by decide,
    cl_node₁, cl_node₂, cl_node₃, _, cl_good, trivial⟩

/-- Non-vacuity of `treeD_not_readLe_two`: depth parity. -/
theorem treeD_not_readLe_two_nonvacuous :
    ∃ (side : Fin (tD.n + 1) → Bool) (_ : IsBip tD.graph side), True :=
  ⟨_, tD_bip, trivial⟩

/-- Non-vacuity of `T61_not_readLe_three`: depth parity. -/
theorem T61_not_readLe_three_nonvacuous :
    ∃ (side : Fin (T61.n + 1) → Bool) (_ : IsBip T61.graph side), True :=
  ⟨_, T61_bip, trivial⟩

/-- Non-vacuity of `T32_not_readLe_three`: depth parity. -/
theorem T32_not_readLe_three_nonvacuous :
    ∃ (side : Fin (T32.n + 1) → Bool) (_ : IsBip T32.graph side), True :=
  ⟨_, T32_bip, trivial⟩

/-- Non-vacuity of `GPhi_bipartite`: `Φ = []`. -/
theorem GPhi_bipartite_nonvacuous : ∃ (_ : CNF3) (_ : ℕ), True :=
  ⟨[], 8, trivial⟩

/-- Non-vacuity of `GPhi_structure`: `Φ = []`. -/
theorem GPhi_structure_nonvacuous :
    ∃ (Φ : CNF3) (g : ℕ) (_ : 8 ≤ g) (side : Fin (gadgetCode Φ (padK g)).1 → Bool)
      (_ : IsBip (GPhi Φ g) side), True :=
  ⟨[], 8, le_refl 8, _, gp0_bip, trivial⟩

/-- Non-vacuity of `GPhi_connected`: `Φ0`. -/
theorem GPhi_connected_nonvacuous :
    ∃ (Φ : CNF3) (_ : ℕ) (_ : (incidenceGraph Φ).Connected), True :=
  ⟨Φ0, 8, incid_connected, trivial⟩

/-- Non-vacuity of `GPhi_sat_iff`: `Φ = []`. -/
theorem GPhi_sat_iff_nonvacuous :
    ∃ (Φ : CNF3) (g : ℕ) (_ : 8 ≤ g) (side : Fin (gadgetCode Φ (padK g)).1 → Bool)
      (_ : IsBip (GPhi Φ g) side), True :=
  ⟨[], 8, le_refl 8, _, gp0_bip, trivial⟩

/-- The hypothesis `Φ ≠ []` forces a real instance: `G(x₀ ∨ x₀ ∨ ¬x₀)` at `g = 8`. -/
theorem GPhi_not_readLe_two_nonvacuous :
    ∃ (Φ : CNF3) (_ : Φ ≠ []) (g : ℕ) (_ : 8 ≤ g)
      (side : Fin (gadgetCode Φ (padK g)).1 → Bool) (_ : IsBip (GPhi Φ g) side), True :=
  ⟨Φ1, by decide, 8, le_refl 8, _, gp_bip, trivial⟩

/-- Non-vacuity of `GPhi_size`: `Φ = []`. -/
theorem GPhi_size_nonvacuous : ∃ (_ : CNF3) (_ : ℕ), True :=
  ⟨[], 8, trivial⟩

/-- Non-vacuity of `connectify_sat`: `Φ = []`. -/
theorem connectify_sat_nonvacuous : ∃ (_ : CNF3), True :=
  ⟨[], trivial⟩

/-- Non-vacuity of `connectify_connected`: `Φ1`. -/
theorem connectify_connected_nonvacuous : ∃ (Φ : CNF3) (_ : Φ ≠ []), True :=
  ⟨Φ1, by decide, trivial⟩

/-- Non-vacuity of `reduction`: `Φ1`, `g = 8`. -/
theorem reduction_nonvacuous : ∃ (Φ : CNF3) (_ : Φ ≠ []) (g : ℕ) (_ : 8 ≤ g), True :=
  ⟨Φ1, by decide, 8, le_refl 8, trivial⟩

/-- Non-vacuity of `sat_iff_readability_le_three`: `Φ = []`. -/
theorem sat_iff_readability_le_three_nonvacuous :
    ∃ (Φ : CNF3) (g : ℕ) (_ : 8 ≤ g) (side : Fin (redCode Φ g).1 → Bool)
      (_ : IsBip (red Φ g) side), True :=
  ⟨[], 8, le_refl 8, _, red0_bip, trivial⟩


/-- Non-vacuity of `gap_one_sided`: `Φ = []`, `ρ = 1`, `A = 0`. -/
theorem gap_one_sided_nonvacuous :
    ∃ (Φ : CNF3) (g : ℕ) (_ : 8 ≤ g) (side : Fin (redCode Φ g).1 → Bool)
      (_ : IsBip (red Φ g) side) (ρ A : ℝ) (_ : ρ < 4 / 3)
      (_ : (readability (red Φ g) side : ℝ) ≤ A) (_ : A ≤ ρ * readability (red Φ g) side),
      True :=
  ⟨[], 8, le_refl 8, _, red0_bip, 1, 0, four_thirds,
    by rw [red0_readability]; norm_num, by rw [red0_readability]; norm_num, trivial⟩

/-- Non-vacuity of `gap_two_sided`: `Φ = []`, `ρ = 1`, `A = 0`. -/
theorem gap_two_sided_nonvacuous :
    ∃ (Φ : CNF3) (g : ℕ) (_ : 8 ≤ g) (side : Fin (redCode Φ g).1 → Bool)
      (_ : IsBip (red Φ g) side) (ρ A : ℝ) (_ : 0 < ρ) (_ : ρ ^ 2 < 4 / 3)
      (_ : (readability (red Φ g) side : ℝ) / ρ ≤ A)
      (_ : A ≤ ρ * readability (red Φ g) side), True :=
  ⟨[], 8, le_refl 8, _, red0_bip, 1, 0, by norm_num,
    by rw [one_pow]; exact four_thirds,
    by rw [red0_readability]; norm_num, by rw [red0_readability]; norm_num, trivial⟩

/-! ## Affirmative tests -/

/-- A whole nonempty string overlaps itself. -/
theorem overlaps_whole : Overlaps [5] [5] :=
  ⟨[5], by simp, List.suffix_refl _, List.prefix_refl _⟩

/-- `[1, 2]` does not overlap `[3, 1]` (only the reverse direction would). -/
theorem not_overlaps_12_31 : ¬Overlaps [1, 2] [3, 1] := by decide

/-- The empty string overlaps nothing. -/
theorem not_overlaps_nil : ¬Overlaps [] [1] := by decide

/-- `overlapsB` agrees with `Overlaps` on the three samples. -/
theorem overlapsB_samples :
    overlapsB [5] [5] = true ∧ overlapsB [1, 2] [3, 1] = false ∧ overlapsB [] [1] = false := by
  decide

/-- The certificate check accepts the labeling `[0], [0]` of `K₂`. -/
theorem cert_good : certCheck 2 [(0, 1)] sideK2 (fun _ => [0]) = true := by decide

/-- N7: a clause may repeat a variable and contain `x` and `¬x`. -/
theorem sat_repeat : Sat [((0, true), (0, false), (0, true))] :=
  ⟨fun _ => true, by decide⟩

/-- The eight sign patterns on the variables `1, 2, 3`. -/
def all8 : CNF3 :=
  [((1, true), (2, true), (3, true)), ((1, true), (2, true), (3, false)),
    ((1, true), (2, false), (3, true)), ((1, true), (2, false), (3, false)),
    ((1, false), (2, true), (3, true)), ((1, false), (2, true), (3, false)),
    ((1, false), (2, false), (3, true)), ((1, false), (2, false), (3, false))]

/-- The eight sign patterns on three variables are unsatisfiable. -/
theorem all8_unsat : ¬Sat all8 := by
  rintro ⟨α, h⟩
  have key : ∀ a b c : Bool, ∃ C ∈ all8, ∀ l ∈ C.lits,
      (l.1 = 1 ∧ l.2 = !a) ∨ (l.1 = 2 ∧ l.2 = !b) ∨ (l.1 = 3 ∧ l.2 = !c) := by
    decide
  obtain ⟨C, hC, hl⟩ := key (α 1) (α 2) (α 3)
  obtain ⟨l, hl', hα⟩ := h C hC
  rcases hl l hl' with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at hα <;> simp at hα

/-- `connectify` adds `(x ∨ ¬x ∨ w)` for the fresh variable `w`. -/
theorem connectify_sample :
    connectify [((0, true), (0, true), (0, true))] =
      [((0, true), (0, true), (0, true)), ((0, true), (0, false), (1, true))] := by
  decide

/-- `k = ⌈g / 8⌉`. -/
theorem padK_samples : padK 8 = 1 ∧ padK 9 = 2 ∧ padK 16 = 2 := by decide

/-- The vertex counts of the small sample gadget graphs match exact values `459` and `412`. -/
theorem gadgetCode_sizes :
    (gadgetCode [((0, true), (0, true), (0, true))] (padK 8)).1 = 459 ∧
      (gadgetCode [((0, true), (0, false), (1, true))] (padK 8)).1 = 412 := by
  decide +kernel

/-! ## Mutant tests: the `C₄`-free hypothesis of Theorem 1 (⇒) is needed -/


/-- `W` is bipartite with parts `{0, …, 3}`, `{4, …, 7}`. -/
theorem w_bip : IsBip W sideW :=
  isBip_edgeGraph (fun k => decide (4 ≤ k)) (by decide)

/-- `W` is twin-free. -/
theorem w_twinFree : TwinFree W sideW := by
  intro x y h hn
  have key : ∀ x y : Fin 8, sideW x = sideW y → (∀ w, W.Adj x w ↔ W.Adj y w) → x = y := by
    decide
  exact key x y h fun w => by rw [← SimpleGraph.mem_neighborSet, hn, SimpleGraph.mem_neighborSet]

/-- `r(W) ≤ 3`, by `labW`. -/
theorem w_readLe : ReadLe W sideW 3 :=
  ⟨labW, by unfold IsLabeling; decide, by decide⟩


/-- `W` contains the 4-cycle `0 - 4 - 1 - 5`. -/
theorem w_not_c4Free : ¬C4Free W := by
  intro h
  refine h ⟨⟨⟨c4W, fun {a b} hab => ?_⟩, ?_⟩⟩
  · revert a b
    decide
  · intro a b hab
    revert a b
    decide


/-- `W` has no partition with (1)-(4): no colouring of the nine edges `wS` passes the local
checks. -/
theorem w_no_good : ¬∃ c, IsGoodPartition W c := by
  rintro ⟨c, hc⟩
  have hok : ∀ j, okPre wS (List.range 8)
      ([] ++ (wS.map fun e => c s(toF e.1, toF e.2)).take j) = true := by
    intro j
    simp only [okPre, List.nil_append, decide_eq_true_eq]
    intro v _
    refine local_of_isGood hc (fun i a b hb => ?_) v
    obtain ⟨t, ht, hti, hab⟩ := mem_pnb hb
    obtain ⟨hS, hc'⟩ := mem_zip_take_map _ wS j t ht
    obtain ⟨h1, h2, hW⟩ := wS_spec t.1 hS
    rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨toF t.1.1, toF t.1.2, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2,
        colourClass_adj.2 ⟨hW, hc'.symm.trans hti⟩⟩
    · exact ⟨toF t.1.2, toF t.1.1, Nat.mod_eq_of_lt h2, Nat.mod_eq_of_lt h1,
        colourClass_adj.2 ⟨hW.symm, (congrArg c Sym2.eq_swap).trans (hc'.symm.trans hti)⟩⟩
  have := noExt_sound wS (List.range 8) wS.length [] _ (by simp) hok
  rw [wS_search] at this
  exact Bool.noConfusion this

/-- Mutant test (C₄-free dropped from Theorem 1 (⇒)): the necessity direction fails for
twin-free bipartite graphs that contain a 4-cycle. -/
theorem c4Free_needed :
    ¬∀ (G : SimpleGraph (Fin 8)) (side : Fin 8 → Bool), IsBip G side → TwinFree G side →
      ReadLe G side 3 → ∃ c, IsGoodPartition G c :=
  fun h => w_no_good (h W sideW w_bip w_twinFree w_readLe)

/-! ## Mutant tests: N1 and the automaton -/

/-- N1: the stand-alone `G₅₃` is not twin-free for any bipartition (the leaves `0` and `2` hang
on the same vertex `1`). -/
theorem g53_not_twinFree (side : Fin (G53.n + 1) → Bool) (hb : IsBip G53.graph side) :
    ¬TwinFree G53.graph side := by
  intro ht
  have h01 : G53.graph.Adj 0 1 := by rw [RTree.graph]; decide
  have h21 : G53.graph.Adj 2 1 := by rw [RTree.graph]; decide
  have a := SimpleGraph.IsBipartiteWith.mem_of_adj hb h01
  have b := SimpleGraph.IsBipartiteWith.mem_of_adj hb h21
  simp only [Set.mem_ofPred_eq] at a b
  have hs : side 0 = side 2 := by
    cases h0 : side 0 <;> cases h2 : side 2 <;> simp_all
  have hn : G53.graph.neighborSet 0 = G53.graph.neighborSet 2 := by
    ext w
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet, RTree.graph]
    revert w
    decide
  exact absurd (ht 0 2 hs hn) (by decide)

/-- Switches for planted rule mutants of the automaton (`true` keeps the rule). -/
structure Rules where
  /-- The leaf rule of condition (2). -/
  leaf : Bool
  /-- Condition (4). -/
  cond4 : Bool
  /-- `E₂` is a star forest. -/
  e2star : Bool

/-- All rules kept. -/
def std : Rules := ⟨true, true, true⟩
/-- Mutant leaf-rule-dropped. -/
def noLeaf : Rules := ⟨false, true, true⟩
/-- Mutant cond4-dropped. -/
def noCond4 : Rules := ⟨true, false, true⟩
/-- Mutant e2-not-star. -/
def noE2Star : Rules := ⟨true, true, false⟩

/-- `RootState.Valid` with switchable rules. -/
def validR (r : Rules) (s : RootState) : Bool :=
  decide ((r.leaf = true → s.2.1 = .L2 → s.1 = .zero) ∧
    (r.cond4 = true → s.2.2 = .ML → s.2.1 = .zero))

/-- `liftStates` with switchable rules. -/
def liftR (r : Rules) (u : RootState) : List RootState :=
  (if u.1 ≠ .L2 ∧ (r.leaf = true → u.2.1 ≠ .L2) then
      [(if u.1 = .zero then .L1 else .L2, .zero, .zero)] else []) ++
  (if (r.e2star = true → u.2.1 ≠ .L2) ∧ (r.leaf = true → u.2.1 ≠ .L1L) ∧
      (r.cond4 = true → u.2.2 ≠ .ML) then
      [(.zero, if u.2.1 = .zero then (if u.1 = .zero then .L1F else .L1L) else .L2, .zero)]
    else []) ++
  (if u.2.2 = .zero then [(.zero, .zero, if u.2.1 = .zero then .MF else .ML)] else [])

/-- `merge2` with switchable rules: `L2` blocks a merge only for star forests, `L1L` only under
the leaf rule. -/
def merge2R (r : Rules) : S2 → S2 → Option S2
  | .zero, b => some b
  | a, .zero => some a
  | a, b => if (r.e2star = false ∨ (a ≠ .L2 ∧ b ≠ .L2)) ∧
      (r.leaf = false ∨ (a ≠ .L1L ∧ b ≠ .L1L)) then some .C else none

/-- `mergeState` with switchable rules. -/
def mergeStateR (r : Rules) (a b : RootState) : Option RootState :=
  match merge1 a.1 b.1, merge2R r a.2.1 b.2.1, merge3 a.2.2 b.2.2 with
  | some x, some y, some z => if validR r (x, y, z) then some (x, y, z) else none
  | _, _, _ => none

/-- `RTree.states` with switchable rules. -/
def statesR (r : Rules) : RTree → Finset RootState
  | .leaf => {(.zero, .zero, .zero)}
  | .lift t => (statesR r t).biUnion fun u => (liftR r u).toFinset
  | .merge a b => (statesR r a ×ˢ statesR r b).biUnion fun p => (mergeStateR r p.1 p.2).toFinset

/-- With every rule kept, `liftR` is `liftStates`. -/
theorem liftR_std (u : RootState) : liftR std u = liftStates u := by
  revert u
  decide +kernel

/-- With every rule kept, `mergeStateR` is `mergeState`. -/
theorem mergeStateR_std (a b : RootState) : mergeStateR std a b = mergeState a b := by
  revert a b
  decide +kernel

/-- With every rule kept, the switchable automaton is the automaton of Spec. -/
theorem statesR_std (T : RTree) : statesR std T = T.states := by
  induction T with
  | leaf => rfl
  | lift t ih => simp only [statesR, RTree.states, ih, liftR_std]
  | merge a b iha ihb => simp only [statesR, RTree.states, iha, ihb, mergeStateR_std]

/-- Mutant leaf-rule-dropped: `S(L_B)` changes and `T₃₂` gets a root state. -/
theorem leaf_rule_dropped_caught : statesR noLeaf tLB ≠ tLB.states ∧ statesR noLeaf T32 ≠ ∅ := by
  decide +kernel

/-- Mutant cond4-dropped: `S(G₅₃)` changes and `T₆₁` gets a root state. -/
theorem cond4_dropped_caught : statesR noCond4 G53 ≠ G53.states ∧ statesR noCond4 T61 ≠ ∅ := by
  decide +kernel

/-- Mutant e2-not-star: `S(L_B)` changes and `T₃₂` gets a root state. -/
theorem e2_not_star_caught : statesR noE2Star tLB ≠ tLB.states ∧ statesR noE2Star T32 ≠ ∅ := by
  decide +kernel

/-- Mutant lift-with-leaf: every `lift` also hangs a leaf on the new root. -/
def withLeaf : RTree → RTree
  | .leaf => .leaf
  | .lift t => .merge (.lift (withLeaf t)) tP2
  | .merge a b => .merge (withLeaf a) (withLeaf b)

/-- Mutant lift-with-leaf is caught: `S(P₂)` and `S(G₅₃)` change, and `G₅₃` grows to 41
vertices. -/
theorem lift_with_leaf_caught :
    (withLeaf tP2).states ≠ tP2.states ∧ (withLeaf G53).states ≠ G53.states ∧
      (withLeaf G53).n + 1 = 41 := by
  decide +kernel

/-- Mutant g53-edge-moved: `G₅₃` with the pendant leaf of `D` moved onto the middle vertex of
its `P₃` branch (still 21 vertices). -/
def G53moved : RTree := .lift (.merge (.lift (.merge tP2 tP2)) tLC)

/-- Mutant g53-edge-moved is caught: `S(G₅₃)` changes. -/
theorem g53_edge_moved_caught : G53moved.n = G53.n ∧ G53moved.states ≠ G53.states := by
  decide +kernel

/-- Mutant wrong-s-g53: the claimed `S(G₅₃)` with `(0, L1L, 0)` for `(0, L2, 0)` is wrong. -/
theorem wrong_s_g53_caught :
    G53.states ≠ {(.zero, .zero, .ML), (.zero, .L1L, .zero), (.L2, .zero, .zero)} := by
  decide +kernel

/-- Mutant t32-with-la: `merge(P₂, L_B, L_B, L_A)` has a root state, so it is not a valid
replacement for `T₃₂`. -/
theorem t32_with_la_caught : (RTree.merge tP2 (.merge tLB (.merge tLB tLA))).states ≠ ∅ := by
  decide +kernel

/-! ## Mutant tests: the construction (definition-level catches on mutated `G(Φ1)`) -/

/-- `G(x₀ ∨ x₀ ∨ ¬x₀)` as an edge list. -/
abbrev gpE : List (ℕ × ℕ) := (gadgetCode Φ1 (padK 8)).2

/-- Mutant delta5: two pendant paths at clause `0` of `G(Φ1)`. -/
def d5E : List (ℕ × ℕ) := gpE ++ [(0, 271), (271, 272), (0, 273), (273, 274)]

/-- Mutant delta5 is caught: clause `0` gets five neighbours, so `MaxDegreeLe _ 4` fails. -/
theorem delta5_caught : ¬MaxDegreeLe (edgeGraph 275 d5E) 4 := by
  intro h
  have key : ∀ w ∈ ({1, 2, 3, 271, 273} : Finset (Fin 275)), (edgeGraph 275 d5E).Adj 0 w := by
    decide +kernel
  have h5 := (Set.encard_le_encard (s := (({1, 2, 3, 271, 273} : Finset (Fin 275)) :
    Set (Fin 275))) fun w hw => key w hw).trans (h 0)
  rw [Set.encard_coe_eq_coe_finsetCard,
    show ({1, 2, 3, 271, 273} : Finset (Fin 275)).card = 5 by decide +kernel] at h5
  exact absurd (by exact_mod_cast h5 : (5 : ℕ) ≤ 4) (by decide)

/-- Mutant twin-tail: the unused fan-out leaf `204` of `G(Φ1)` gets the two leaves `269`, `270`
instead of the tail `204 - 269 - 270`. -/
def ttE : List (ℕ × ℕ) := gpE.map fun e => if e = (269, 270) then (204, 270) else e

/-- The twin-tail mutant is still bipartite. -/
theorem tt_bip : IsBip (edgeGraph 271 ttE) (fun i => Nat.testBit
    3225136571755563424058369075893631365046378984824065901121033847178050567798993630 i) :=
  isBip_edgeGraph _ (by decide +kernel)

/-- Mutant twin-tail is caught: for every bipartition, `269` and `270` are twins. -/
theorem twin_tail_caught (side : Fin 271 → Bool) (hb : IsBip (edgeGraph 271 ttE) side) :
    ¬TwinFree (edgeGraph 271 ttE) side := by
  intro ht
  have h1 : (edgeGraph 271 ttE).Adj 269 204 := by decide +kernel
  have h2 : (edgeGraph 271 ttE).Adj 270 204 := by decide +kernel
  have a := SimpleGraph.IsBipartiteWith.mem_of_adj hb h1
  have b := SimpleGraph.IsBipartiteWith.mem_of_adj hb h2
  simp only [Set.mem_ofPred_eq] at a b
  have hs : side 269 = side 270 := by
    cases h0 : side 269 <;> cases h2 : side 270 <;> simp_all
  have e1 : nb ttE ((269 : Fin 271) : ℕ) = [204] := by decide +kernel
  have e2 : nb ttE ((270 : Fin 271) : ℕ) = [204] := by decide +kernel
  have hn : (edgeGraph 271 ttE).neighborSet 269 = (edgeGraph 271 ttE).neighborSet 270 := by
    ext w
    rw [SimpleGraph.mem_neighborSet, SimpleGraph.mem_neighborSet, edgeGraph_adj, edgeGraph_adj,
      e1, e2, List.mem_singleton]
    constructor <;> rintro ⟨-, h⟩ <;> exact ⟨by rw [h]; decide, h⟩
  exact absurd (ht 269 270 hs hn) (by decide)

/-- Mutant six-cycle: a new vertex `271` joined to `115` and `159`, the far neighbours of the
ports `1` and `2` of clause `0`. -/
def sixE : List (ℕ × ℕ) := gpE ++ [(271, 115), (271, 159)]

/-- The closed walk `271 - 115 - 1 - 0 - 2 - 159 - 271`. -/
def sixWalk : (edgeGraph 272 sixE).Walk 271 271 :=
  .cons (v := 115) (by decide +kernel) <| .cons (v := 1) (by decide +kernel) <|
    .cons (v := 0) (by decide +kernel) <| .cons (v := 2) (by decide +kernel) <|
    .cons (v := 159) (by decide +kernel) <| .cons (v := 271) (by decide +kernel) .nil

/-- Mutant six-cycle is caught: the girth drops to at most 6. -/
theorem six_cycle_caught : (edgeGraph 272 sixE).egirth ≤ 6 := by
  have h : sixWalk.IsCircuit := ⟨⟨by decide +kernel⟩, by unfold sixWalk; exact fun h => nomatch h⟩
  have hl : sixWalk.length = 6 := rfl
  have := h.egirth_le_length
  rw [hl] at this
  exact_mod_cast this

/-! ## Mutant tests: strings and the certificate check -/

/-- Mutant string-no-len3: overlaps through proper suffixes and prefixes only. -/
def OverlapsProper (x y : List ℕ) : Prop :=
  ∃ z : List ℕ, z ≠ [] ∧ z.length < x.length ∧ z.length < y.length ∧ z <:+ x ∧ z <+: y

/-- Mutant string-no-len3 is caught: it misses the whole-string overlap of `[5]` with itself. -/
theorem string_no_len3_caught : Overlaps [5] [5] ∧ ¬OverlapsProper [5] [5] := by
  refine ⟨overlaps_whole, ?_⟩
  rintro ⟨z, hz, hl, -, -, -⟩
  cases z with
  | nil => exact hz rfl
  | cons a z => simp at hl

/-- Mutant cert-one-symbol: one symbol changed, and the check rejects the labeling. -/
theorem cert_one_symbol_caught :
    certCheck 2 [(0, 1)] sideK2 (fun i => if (i : ℕ) = 1 then [1] else [0]) = false := by
  decide

/-! ## Surface definition affirmative and negative tests (W2 coverage) -/

/-- Affirmative test for `IsLabeling` on `K₂`. -/
theorem isLabeling_pos : IsLabeling K2 sideK2 (fun _ => [0]) := by
  unfold IsLabeling; decide

/-- Negative test for `IsLabeling` on `K₂` with empty strings. -/
theorem isLabeling_neg : ¬IsLabeling K2 sideK2 (fun _ => []) := by
  unfold IsLabeling; decide

/-- Affirmative test for `colourClass` on `K₂` coloured 0. -/
theorem colourClass_pos : (colourClass K2 (ccol 2 [(0, 1, 0)]) 0).Adj 0 1 :=
  colourClass_adj.2 ⟨by decide, by decide⟩

/-- Negative test for `colourClass` on `K₂` coloured 0 at colour 1. -/
theorem colourClass_neg : ¬(colourClass K2 (ccol 2 [(0, 1, 0)]) 1).Adj 0 1 := by
  rw [colourClass_adj]; decide

/-- Affirmative test for `IsStarForest` on `K₂`. -/
theorem isStarForest_pos : IsStarForest K2 :=
  isStarForest_of_noP4 (by unfold NoP4; decide)

/-- Negative test for `IsStarForest` on `P₄`. -/
theorem isStarForest_neg : ¬IsStarForest (edgeGraph 4 [(0, 1), (1, 2), (2, 3)]) := fun h =>
  noP4_of_isStarForest h 0 1 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Affirmative test for `Clause.lits`. -/
theorem clause_lits_pos :
    Clause.lits ((0, true), (1, false), (2, true)) = [(0, true), (1, false), (2, true)] := rfl

/-- Negative test for `Clause.lits`. -/
theorem clause_lits_neg : Clause.lits ((0, true), (1, false), (2, true)) ≠ [] := by decide

/-- Affirmative test for `MaxDegreeLe` on `K₂`. -/
theorem maxDegreeLe_pos : MaxDegreeLe K2 4 := by
  intro v
  have hle : (K2.neighborSet v).encard ≤ (Set.univ : Set (Fin 2)).encard :=
    Set.encard_le_encard (Set.subset_univ _)
  rw [Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hle
  exact hle.trans (by decide)

/-- Negative test for `red`: vertex 0 of `red Φ0 8` has no self-loop. -/
theorem red_neg : ¬(red Φ0 8).Adj ⟨0, by decide +kernel⟩ ⟨0, by decide +kernel⟩ :=
  (red Φ0 8).loopless.irrefl _

/-- Negative test for `redCode`: nonempty formula yields nonzero vertices. -/
theorem redCode_neg : (redCode Φ0 8).1 ≠ 0 := by decide +kernel

/-- Negative test for `padK`: `padK 8 ≠ 0`. -/
theorem padK_neg : padK 8 ≠ 0 := by decide

/-- Negative test for `connectify`: nonempty formula stays nonempty. -/
theorem connectify_neg : connectify Φ0 ≠ [] := by decide

/-- Negative test for `vars`: nonempty formula has variables. -/
theorem vars_neg : vars Φ0 ≠ [] := by decide

/-- Negative test for `gadgetCode`: nonempty formula yields nonzero vertices. -/
theorem gadgetCode_neg : (gadgetCode Φ0 1).1 ≠ 0 := by decide +kernel

/-- Affirmative test for `build` on empty formula. -/
theorem build_pos : (build [] 1 (0, [])).2.1 = 0 := by decide

/-- Negative test for `build` on nonempty formula. -/
theorem build_neg : (build Φ0 1 (0, [])).2.1 ≠ 0 := by decide +kernel

/-- Affirmative test for `Bld`. -/
theorem bld_pos : (pure () : Bld Unit).run (0, []) = ((), (0, [])) := rfl

/-- Negative test for `Bld`. -/
theorem bld_neg : (pure () : Bld Unit).run (0, []) ≠ ((), (1, [])) := by
  intro h; change ((), (0, [])) = ((), (1, [])) at h; cases h

/-- Affirmative test for `fresh`. -/
theorem fresh_pos : (fresh.run (0, [])).1 = 0 := rfl

/-- Negative test for `fresh`. -/
theorem fresh_neg : (fresh.run (0, [])).2.1 ≠ 0 := by decide

/-- Affirmative test for `edge`. -/
theorem edge_pos : ((edge 0 1).run (2, [])).2.2 = [(0, 1)] := rfl

/-- Negative test for `edge`. -/
theorem edge_neg : ((edge 0 1).run (2, [])).2.2 ≠ [] := by decide

/-- Affirmative test for `attach`. -/
theorem attach_pos : ((attach tP2 0).run (1, [])).2.1 = 2 := by decide

/-- Negative test for `attach`. -/
theorem attach_neg : ((attach tP2 0).run (1, [])).2.1 ≠ 0 := by decide

/-- Affirmative test for `node`. -/
theorem node_pos : (node.run (0, [])).2.1 = 21 := by decide +kernel

/-- Negative test for `node`. -/
theorem node_neg : (node.run (0, [])).2.1 ≠ 0 := by decide +kernel

/-- Affirmative test for `wire`. -/
theorem wire_pos : ((wire 0 1 1).run (2, [])).2.1 = 46 := by decide +kernel

/-- Negative test for `wire`. -/
theorem wire_neg : ((wire 0 1 1).run (2, [])).2.1 ≠ 0 := by decide +kernel

/-- Affirmative test for `fanout`. -/
theorem fanout_pos : ((fanout 0 1).run (1, [])).1.length = 2 := by decide +kernel

/-- Negative test for `fanout`. -/
theorem fanout_neg : ((fanout 0 1).run (1, [])).1 ≠ [] := by decide +kernel

/-- Negative test for `tD`. -/
theorem tD_neg : tD.n ≠ 0 := by decide

/-- Affirmative test for `tLC`. -/
theorem tLC_pos : tLC.n = 16 := by decide

/-- Negative test for `tLC`. -/
theorem tLC_neg : tLC.n ≠ 0 := by decide

/-- Affirmative test for `tC`. -/
theorem tC_pos : tC.n = 15 := by decide

/-- Negative test for `tC`. -/
theorem tC_neg : tC.n ≠ 0 := by decide

/-- Affirmative test for `tB`. -/
theorem tB_pos : tB.n = 9 := by decide

/-- Negative test for `tB`. -/
theorem tB_neg : tB.n ≠ 0 := by decide

/-- Affirmative test for `tLA`. -/
theorem tLA_pos : tLA.n = 4 := by decide

/-- Affirmative test for `tA`. -/
theorem tA_pos : tA.n = 3 := by decide

/-- Negative test for `tA`. -/
theorem tA_neg : tA.n ≠ 0 := by decide

/-- Affirmative test for `tP3`. -/
theorem tP3_pos : tP3.n = 2 := by decide

/-- Negative test for `tP3`. -/
theorem tP3_neg : tP3.n ≠ 0 := by decide

/-- Affirmative test for `RTree.edges`. -/
theorem rtree_edges_pos : tP2.edges = [(0, 1)] := by decide

/-- Negative test for `RTree.edges`. -/
theorem rtree_edges_neg : tP2.edges ≠ [] := by decide

/-- Affirmative test for `depth`. -/
theorem depth_pos : depth [] = 1 := by decide

/-- Negative test for `depth`. -/
theorem depth_neg : depth [] ≠ 0 := by decide

/-- Affirmative test for `maxOcc`. -/
theorem maxOcc_pos : maxOcc [] = 0 := by decide

/-- Negative test for `maxOcc`. -/
theorem maxOcc_neg : maxOcc Φ0 ≠ 0 := by decide

/-- Negative test for `readability`: `K₂` has an edge so `r(K₂) ≠ 0`. -/
theorem readability_neg : readability K2 sideK2 ≠ 0 := by
  intro h
  have hne : {k | ReadLe K2 sideK2 k}.Nonempty := ⟨3, k2_readLe⟩
  have h0 : ReadLe K2 sideK2 0 := by
    have hmem := Nat.sInf_mem hne
    rwa [show sInf {k | ReadLe K2 sideK2 k} = 0 from h] at hmem
  rcases h0 with ⟨ℓ, hlab, hlen⟩
  have h01 : K2.Adj 0 1 := by decide
  have hov := (hlab 0 1 (by decide) (by decide)).1 h01
  rcases hov with ⟨z, hz, hsuf, -⟩
  have hnil : ℓ 0 = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero (hlen 0))
  rw [hnil, List.suffix_nil] at hsuf
  exact hz hsuf

/-! ## Surface definition affirmative and negative tests (C9–C19 coverage) -/

/-- Affirmative test for `RTree.graph`. -/
theorem rtree_graph_pos : tP2.graph.Adj 0 1 := by
  rw [RTree.graph]; decide

/-- Negative test for `RTree.graph`. -/
theorem rtree_graph_neg : ¬tP2.graph.Adj 0 0 :=
  tP2.graph.loopless.irrefl 0

/-- Affirmative test for `RTree.states`. -/
theorem rtree_states_pos : RTree.leaf.states = {(.zero, .zero, .zero)} := rfl

/-- Affirmative test for `RootState.Valid`. -/
theorem rootState_valid_pos : RootState.Valid (.zero, .zero, .zero) := by decide

/-- Negative test for `RootState.Valid`. -/
theorem rootState_valid_neg : ¬RootState.Valid (.L1, .L2, .zero) := by decide

/-- Affirmative test for `liftStates`. -/
theorem liftStates_pos :
    liftStates (.zero, .zero, .zero) =
      [(.L1, .zero, .zero), (.zero, .L1F, .zero), (.zero, .zero, .MF)] := rfl

/-- Negative test for `liftStates`. -/
theorem liftStates_neg : liftStates (.zero, .zero, .zero) ≠ [] := by decide

/-- Affirmative test for `merge1`. -/
theorem merge1_pos : merge1 .L1 .L1 = some .C := rfl

/-- Negative test for `merge1`. -/
theorem merge1_neg : merge1 .L2 .L2 ≠ some .C := by decide

/-- Affirmative test for `merge2`. -/
theorem merge2_pos : merge2 .L1F .L1F = some .C := rfl

/-- Negative test for `merge2`. -/
theorem merge2_neg : merge2 .L2 .L2 ≠ some .C := by decide

/-- Affirmative test for `merge3`. -/
theorem merge3_pos : merge3 .zero .MF = some .MF := rfl

/-- Negative test for `merge3`. -/
theorem merge3_neg : merge3 .MF .MF ≠ some .MF := by decide

/-- Affirmative test for `mergeState`. -/
theorem mergeState_pos :
    mergeState (.zero, .zero, .zero) (.zero, .zero, .zero) = some (.zero, .zero, .zero) := by
  decide

/-- Negative test for `mergeState`. -/
theorem mergeState_neg :
    mergeState (.L2, .zero, .zero) (.L2, .zero, .zero) ≠ some (.C, .zero, .zero) := by
  decide

/-- Negative test for `tLA`. -/
theorem tLA_neg : tLA.n ≠ 0 := by decide

/-- Affirmative test for `tLB`. -/
theorem tLB_pos : tLB.n = 10 := by decide

/-- Negative test for `tLB`. -/
theorem tLB_neg : tLB.n ≠ 0 := by decide

/-- Affirmative test for `tD`. -/
theorem tD_pos : tD.n = 19 := by decide

/-- Affirmative test for `G53`. -/
theorem g53_pos : G53.n = 20 := by decide

/-- Negative test for `G53`. -/
theorem g53_neg : G53.n ≠ 0 := by decide

/-- Affirmative test for `T61`. -/
theorem t61_pos : T61.n = 60 := by decide

/-- Negative test for `T61`. -/
theorem t61_neg : T61.n ≠ 0 := by decide

/-- Affirmative test for `T32`. -/
theorem t32_pos : T32.n = 31 := by decide

/-- Negative test for `T32`. -/
theorem t32_neg : T32.n ≠ 0 := by decide

/-- Affirmative test for `HasS1`. -/
theorem hasS1_pos : HasS1 (⊥ : SimpleGraph (Fin 1)) 0 .zero := by
  dsimp [HasS1]; ext w; simp

/-- Negative test for `HasS1`. -/
theorem hasS1_neg : ¬HasS1 (⊥ : SimpleGraph (Fin 1)) 0 .L1 := by
  dsimp [HasS1]
  rintro ⟨u, hu, -⟩
  have hmem : u ∈ (⊥ : SimpleGraph (Fin 1)).neighborSet 0 := by rw [hu]; simp
  simp at hmem

/-- Affirmative test for `HasS2`. -/
theorem hasS2_pos :
    HasS2 (⊥ : SimpleGraph (Fin 1)) (⊥ : SimpleGraph (Fin 1)) 0 .zero := by
  dsimp [HasS2]; ext w; simp

/-- Negative test for `HasS2`. -/
theorem hasS2_neg :
    ¬HasS2 (⊥ : SimpleGraph (Fin 1)) (⊥ : SimpleGraph (Fin 1)) 0 .L1F := by
  dsimp [HasS2]
  rintro ⟨u, hu, -⟩
  have hmem : u ∈ (⊥ : SimpleGraph (Fin 1)).neighborSet 0 := by rw [hu]; simp
  simp at hmem

/-- Affirmative test for `HasS3`. -/
theorem hasS3_pos :
    HasS3 (⊥ : SimpleGraph (Fin 1)) (⊥ : SimpleGraph (Fin 1)) 0 .zero := by
  dsimp [HasS3]; ext w; simp

/-- Negative test for `HasS3`. -/
theorem hasS3_neg :
    ¬HasS3 (⊥ : SimpleGraph (Fin 1)) (⊥ : SimpleGraph (Fin 1)) 0 .MF := by
  dsimp [HasS3]
  rintro ⟨u, hu, -⟩
  have hmem : u ∈ (⊥ : SimpleGraph (Fin 1)).neighborSet 0 := by rw [hu]; simp
  simp at hmem

/-- Affirmative test for `HasRootState`. -/
theorem hasRootState_pos :
    HasRootState (⊥ : SimpleGraph (Fin 1)) (fun _ => 0) 0 (.zero, .zero, .zero) := by
  dsimp [HasRootState, HasS1, HasS2, HasS3]
  refine ⟨?_, ?_, ?_⟩ <;> (ext w; simp)

/-- Negative test for `HasRootState`. -/
theorem hasRootState_neg :
    ¬HasRootState (⊥ : SimpleGraph (Fin 1)) (fun _ => 0) 0 (.L1, .zero, .zero) := by
  dsimp [HasRootState, HasS1]
  rintro ⟨⟨u, hu, -⟩, -, -⟩
  have hmem : u ∈ (colourClass (⊥ : SimpleGraph (Fin 1)) (fun _ => 0) 0).neighborSet 0 := by
    rw [hu]; simp
  simp at hmem

/-- Negative test for `IsAttached`. -/
theorem isAttached_neg : ¬IsAttached (⊥ : SimpleGraph (Fin 2)) tP2 id := by
  intro h
  exact (h.adj_iff 0 1).1 rtree_graph_pos

/-- Affirmative test for `IsG53Node`. -/
theorem isG53Node_pos :
    IsG53Node (cgraph 23 mdCE) (emb G53 0 23 (g53_le 0 23 (by decide))) 21 22 :=
  md_node

/-- Negative test for `IsG53Node`. -/
theorem isG53Node_neg : ¬IsG53Node (⊥ : SimpleGraph (Fin 21)) id 0 0 :=
  fun h => h.2.1 rfl

/-- Affirmative test for `ModeOne`. -/
theorem modeOne_pos : ModeOne K2 (ccol 2 [(0, 1, 0)]) 0 1 1 :=
  ⟨colourClass_pos, colourClass_pos⟩

/-- Negative test for `ModeOne`. -/
theorem modeOne_neg : ¬ModeOne K2 (ccol 2 [(0, 1, 0)]) 0 0 1 :=
  fun h => h.1.ne rfl

/-- Affirmative test for `IsFanout`. -/
theorem isFanout_pos :
    IsFanout (cgraph 69 fan1CE) (emb G53 0 69 (g53_le 0 69 (by decide)))
      (emb G53 21 69 (g53_le 21 69 (by decide))) (emb G53 42 69 (g53_le 42 69 (by decide)))
      63 64 65 66 67 68 :=
  fan1_isFanout

/-- Negative test for `IsFanout`. -/
theorem isFanout_neg : ¬IsFanout (⊥ : SimpleGraph (Fin 21)) id id id 0 0 0 0 0 0 :=
  fun h => h.1.2.1 rfl

end ReadabilityThreeBipartiteNpComplete.Sanity
