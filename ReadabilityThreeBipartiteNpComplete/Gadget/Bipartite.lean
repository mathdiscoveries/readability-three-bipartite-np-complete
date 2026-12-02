/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Gadget.Graph

set_option autoImplicit false

/-! `G(Φ)` is bipartite (`GPhi_bipartite_aux`), for every formula `Φ` and every target girth `g`. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete.Red

open ReadabilityThreeBipartiteNpComplete

/-- Depth parity of vertices `0, …, 20` of `G₅₃` (root `0` has `false`). -/
def g53Par (o : ℕ) : Bool :=
  [false, true, false, false, true, false, true, true, false, false, true,
   true, false, false, true, true, false, false, true, true, false].getD o false

theorem g53Par_zero : g53Par 0 = false := rfl

theorem g53Par_edges : ∀ ab ∈ g53E, g53Par ab.1 ≠ g53Par ab.2 := by decide

/-- Side of the root of a `G₅₃` node. -/
def nodeSide (Φ : CNF3) : NA → Bool
  | .tr _ _ d _ => decide (d % 2 = 1)
  | .wh _ _ _ _ => decide (depth Φ % 2 = 1)

/-- Bipartition side on vertex addresses. -/
def vside (Φ : CNF3) : VA → Bool
  | .q _ => decide (depth Φ % 2 = 1)
  | .port _ _ => !decide (depth Φ % 2 = 1)
  | .f0 _ => true
  | .z _ _ d _ => !decide (d % 2 = 1)
  | .f _ _ d _ _ => decide (d % 2 = 1)
  | .u _ _ _ _ => !decide (depth Φ % 2 = 1)
  | .ta _ _ _ => !decide (depth Φ % 2 = 1)
  | .tb _ _ _ => decide (depth Φ % 2 = 1)
  | .nd n o => xor (nodeSide Φ n) (g53Par o)

theorem vside_AE {Φ : CNF3} {k : ℕ} {α β : VA} (h : AE Φ k α β) :
    vside Φ α ≠ vside Φ β := by
  cases h with
  | cl _ _ _ _ => simp [vside]
  | hubT _ _ => simp [vside, nodeSide, g53Par_zero]
  | hubF _ _ => simp [vside, nodeSide, g53Par_zero]
  | node n a b _ hab =>
    simp only [vside]
    have hpar := g53Par_edges (a, b) hab
    cases nodeSide Φ n <;> cases ha : g53Par a <;> cases hb : g53Par b <;> simp_all
  | jr _ _ _ _ _ _ _ => simp [vside, nodeSide, g53Par_zero]
  | jz _ _ _ _ _ _ _ _ _ => simp [vside]
  | jf _ _ d _ _ _ _ _ _ _ _ =>
    simp only [vside, nodeSide, g53Par_zero, Bool.xor_false]
    have : (d + 1) % 2 = 1 ↔ ¬(d % 2 = 1) := by omega
    by_cases hd : d % 2 = 1 <;> simp [hd, this]
  | w0 _ _ d _ _ _ _ _ hd _ _ =>
    subst hd; simp [vside, nodeSide, g53Par_zero]
  | wl _ _ d _ _ _ hd _ =>
    subst hd; simp [vside, nodeSide, g53Par_zero]
  | wu _ _ _ _ _ _ _ => simp [vside, nodeSide, g53Par_zero]
  | wh _ _ _ _ _ _ _ => simp [vside, nodeSide, g53Par_zero]
  | we _ _ _ _ _ _ _ _ _ _ => simp [vside, nodeSide, g53Par_zero]
  | ta _ _ d _ _ hd _ _ =>
    subst hd; simp [vside, nodeSide, g53Par_zero]
  | tb _ _ _ _ _ _ => simp [vside]

theorem GG_bipartite (Φ : CNF3) (k : ℕ) :
    IsBip (GG Φ k) (fun x => vside Φ (dec Φ k x.1)) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro v h1 h2
    simp only [Set.mem_setOf_eq] at h1 h2
    rw [h1] at h2
    exact Bool.false_ne_true h2
  · intro u v huv
    have hne : vside Φ (dec Φ k u.1) ≠ vside Φ (dec Φ k v.1) := by
      rcases (gg_adj_iff Φ k u v).1 huv with h | h
      · exact vside_AE h
      · exact (vside_AE h).symm
    simp only [Set.mem_setOf_eq]
    cases hu : vside Φ (dec Φ k u.1) <;> cases hv : vside Φ (dec Φ k v.1) <;> simp_all

end ReadabilityThreeBipartiteNpComplete.Red

namespace ReadabilityThreeBipartiteNpComplete

open Red

theorem GPhi_bipartite_aux (Φ : CNF3) (g : ℕ) : ∃ side, IsBip (GPhi Φ g) side :=
  ⟨fun x => vside Φ (dec Φ (padK g) x.1), GG_bipartite Φ (padK g)⟩

end ReadabilityThreeBipartiteNpComplete
