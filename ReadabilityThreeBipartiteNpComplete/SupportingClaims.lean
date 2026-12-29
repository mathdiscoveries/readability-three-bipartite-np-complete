/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Main

set_option autoImplicit false

/-! Exported supporting statements from `Challenge.lean` (`C9`–`C19` non-colliding names), proved
directly from the existing proofs in `Main.lean` and the internal proof modules. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete

section Supporting

variable {V : Type*}

/-- C9 (exactness of the 38-state automaton): for every rooted tree `T` and every root state `s`,
`s ∈ S(T)` iff `T` has a partition satisfying conditions (1)-(4) whose root state at the root of
`T` is `s`. -/
theorem automaton_exact (T : RTree) (s : RootState) :
    s ∈ T.states ↔ ∃ c : Sym2 (Fin (T.n + 1)) → Fin 3,
      IsGoodPartition T.graph c ∧ HasRootState T.graph c 0 s :=
  states_spec T s

/-- C11 (root-state heritability): if `φ` places a private copy of the rooted tree `T` in `G` and
`c` is a partition of `G` satisfying conditions (1)-(4), then the restriction of `c` to the edges
of the copy, read on `T` as `e ↦ c (φ e)`, has at the root of `T` a root state that lies in
`S(T)`. -/
theorem rootState_attached (G : SimpleGraph V) (T : RTree) (φ : Fin (T.n + 1) → V)
    (hφ : IsAttached G T φ) (c : Sym2 V → Fin 3) (hc : IsGoodPartition G c) :
    ∃ s ∈ T.states, HasRootState T.graph (c ∘ Sym2.map φ) 0 s :=
  states_attached G T φ hφ c hc

end Supporting

/-- C17 (length-2 lower bound on `D`): the 20-vertex rooted tree `D = merge(P₂, P₃, L_C)` has
`r(D) ≥ 3` under every bipartition. -/
theorem lower2_D :
    tD.n + 1 = 20 ∧ ∀ side, IsBip tD.graph side → ¬ReadLe tD.graph side 2 :=
  ⟨tree_sizes.1, treeD_not_readLe_two⟩

/-- C18 (the 61-vertex witness `T₆₁`): `T₆₁ = merge(G₅₃, G₅₃, G₅₃)` has 61 vertices and
`r(T₆₁) ≥ 4` under every bipartition. -/
theorem t61_read_ge_four :
    T61.n + 1 = 61 ∧ ∀ side, IsBip T61.graph side → ¬ReadLe T61.graph side 3 :=
  ⟨tree_sizes.2.2.1, T61_not_readLe_three⟩

/-- C19 (the 32-vertex witness `T₃₂`): `T₃₂ = merge(P₂, L_B, L_B, L_B)` has 32 vertices and
`r(T₃₂) ≥ 4` under every bipartition. -/
theorem t32_read_ge_four :
    T32.n + 1 = 32 ∧ ∀ side, IsBip T32.graph side → ¬ReadLe T32.graph side 3 :=
  ⟨tree_sizes.2.2.2, T32_not_readLe_three⟩

end ReadabilityThreeBipartiteNpComplete
