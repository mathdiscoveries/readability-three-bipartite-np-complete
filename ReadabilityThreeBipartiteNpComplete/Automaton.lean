/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Defs

set_option autoImplicit false

/-! The finite facts of the root-state automaton of Section 3, each checked by kernel
reduction (`decide`): the 38 valid states, the vertex counts of the ladder, and the root-state
sets of `P₂`, `P₃`, `L_A`, `L_B`, `L_C`, `G₅₃`, `T₆₁` and `T₃₂`. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete

theorem card_valid_aux : (Finset.univ.filter RootState.Valid).card = 38 := by
  decide

theorem tree_sizes_aux :
    tD.n + 1 = 20 ∧ G53.n + 1 = 21 ∧ T61.n + 1 = 61 ∧ T32.n + 1 = 32 := by
  decide

theorem states_P2_aux :
    tP2.states = {(.L1, .zero, .zero), (.zero, .L1F, .zero), (.zero, .zero, .MF)} := by
  decide

theorem states_P3_aux :
    tP3.states = {(.zero, .zero, .MF), (.zero, .zero, .ML), (.zero, .L1F, .zero),
      (.zero, .L1L, .zero), (.zero, .L2, .zero), (.L1, .zero, .zero), (.L2, .zero, .zero)} := by
  decide

theorem states_LA_aux :
    tLA.states = {(.zero, .zero, .MF), (.zero, .zero, .ML), (.zero, .L1L, .zero),
      (.zero, .L2, .zero), (.L1, .zero, .zero), (.L2, .zero, .zero)} := by
  simp only [tLA, tA, RTree.states, states_P2_aux, states_P3_aux]
  decide

theorem states_LB_aux :
    tLB.states = {(.zero, .zero, .MF), (.zero, .zero, .ML), (.zero, .L1L, .zero),
      (.zero, .L2, .zero), (.L2, .zero, .zero)} := by
  simp only [tLB, tB, RTree.states, states_P2_aux, states_LA_aux]
  decide

theorem states_LC_aux :
    tLC.states = {(.zero, .zero, .ML), (.zero, .L1L, .zero), (.zero, .L2, .zero),
      (.L2, .zero, .zero)} := by
  simp only [tLC, tC, RTree.states, states_P2_aux, states_LA_aux, states_LB_aux]
  decide

theorem states_G53_aux :
    G53.states = {(.zero, .zero, .ML), (.zero, .L2, .zero), (.L2, .zero, .zero)} := by
  simp only [G53, tD, RTree.states, states_P2_aux, states_P3_aux, states_LC_aux]
  decide

/-- `T₆₁ = merge(G₅₃, merge(G₅₃, G₅₃))`: one merge step at a time on top of `S(G₅₃)`. -/
theorem states_T61_aux : T61.states = ∅ := by
  simp only [T61, RTree.states, states_G53_aux]
  decide

/-- `T₃₂ = merge(P₂, merge(L_B, merge(L_B, L_B)))`, on top of `S(P₂)` and `S(L_B)`. -/
theorem states_T32_aux : T32.states = ∅ := by
  simp only [T32, RTree.states, states_P2_aux, states_LB_aux]
  decide

end ReadabilityThreeBipartiteNpComplete
