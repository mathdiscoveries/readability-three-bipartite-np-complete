/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Defs
public import Mathlib.Data.Fin.VecNotation

set_option autoImplicit false

/-! Shared facts for lanes (c)-(f): colour classes, sides, star forests in local form, and the
two short cycles that girth at least 8 excludes. Everything lives in the namespace `CFH` so that
no name clashes with another lane's helpers. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete

namespace CFH

variable {V : Type*}

/-! ### Colour classes and sides -/

/-- An edge of colour `i`. -/
theorem colourClass_adj {G : SimpleGraph V} {c : Sym2 V → Fin 3} {i : Fin 3} {a b : V} :
    (colourClass G c i).Adj a b ↔ G.Adj a b ∧ c s(a, b) = i := by
  simp only [colourClass, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq,
    SimpleGraph.mem_edgeSet]
  exact ⟨fun h => h.1, fun h => ⟨h, h.1.ne⟩⟩

theorem adj_of_class {G : SimpleGraph V} {c : Sym2 V → Fin 3} {i : Fin 3} {a b : V}
    (h : (colourClass G c i).Adj a b) : G.Adj a b :=
  (colourClass_adj.mp h).1

theorem col_of_class {G : SimpleGraph V} {c : Sym2 V → Fin 3} {i : Fin 3} {a b : V}
    (h : (colourClass G c i).Adj a b) : c s(a, b) = i :=
  (colourClass_adj.mp h).2

/-- Adjacent vertices lie in different parts. -/
theorem side_ne {G : SimpleGraph V} {side : V → Bool} (hb : IsBip G side) {a b : V}
    (h : G.Adj a b) : side a ≠ side b := by
  have := SimpleGraph.IsBipartiteWith.mem_of_adj hb h
  simp only [Set.mem_ofPred_eq] at this
  rcases this with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] <;> decide

theorem bool_ne {a b : Bool} (h : a ≠ b) : b = !a := by
  cases a <;> cases b <;> simp_all

theorem bool_three {x y z : Bool} (h1 : x ≠ z) (h2 : y ≠ z) : x = y := by
  cases x <;> cases y <;> cases z <;> simp_all

theorem ne_of_sides {side : V → Bool} {a b : V} {t : Bool} (ha : side a = t)
    (hb : side b = !t) : a ≠ b := by
  rintro rfl
  rw [ha] at hb
  cases t <;> simp at hb

/-! ### Star forests in local form -/

/-- `x` has no neighbour other than `y`. -/
def Leaf (H : SimpleGraph V) (x y : V) : Prop :=
  ∀ w, H.Adj x w → w = y

/-- `y` has two distinct neighbours. -/
def Big (H : SimpleGraph V) (y : V) : Prop :=
  ∃ a b, H.Adj y a ∧ H.Adj y b ∧ a ≠ b

/-- A star forest has no walk `a - b - c - d` with `a ≠ c` and `b ≠ d`. -/
theorem noP4 {H : SimpleGraph V} (hH : IsStarForest H) {a b c d : V} (hab : H.Adj a b)
    (hbc : H.Adj b c) (hcd : H.Adj c d) (hac : a ≠ c) (hbd : b ≠ d) : False := by
  obtain ⟨x, hx⟩ := hH (H.connectedComponentMk b)
  have h1 := hx b a hab.symm rfl
  have h2 := hx b c hbc rfl
  have h3 := hx c d hcd (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hbc).symm
  rcases h2 with rfl | rfl
  · rcases h3 with h | h
    · exact H.ne_of_adj hbc h.symm
    · exact hbd h.symm
  · rcases h1 with h | h
    · exact H.ne_of_adj hbc h
    · exact hac h

/-- In a star forest every edge has an endpoint whose only neighbour is the other end. -/
theorem star_edge {H : SimpleGraph V} (hH : IsStarForest H) {u v : V} (h : H.Adj u v) :
    Leaf H u v ∨ Leaf H v u := by
  by_contra hc
  simp only [not_or, Leaf] at hc
  push Not at hc
  obtain ⟨⟨a, ha, hav⟩, ⟨d, hd, hdu⟩⟩ := hc
  exact noP4 hH ha.symm h hd hav (Ne.symm hdu)

theorem not_big_of_leaf {H : SimpleGraph V} {x y : V} (h : Leaf H x y) : ¬Big H x := by
  rintro ⟨a, b, ha, hb, hab⟩
  exact hab ((h a ha).trans (h b hb).symm)

theorem leaf_of_big {H : SimpleGraph V} (hH : IsStarForest H) {x y : V} (h : H.Adj x y)
    (hy : Big H y) : Leaf H x y := by
  rcases star_edge hH h with h1 | h1
  · exact h1
  · exact absurd hy (not_big_of_leaf h1)

theorem two_le_encard_of_big {H : SimpleGraph V} {y : V} (h : Big H y) :
    2 ≤ (H.neighborSet y).encard := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  rw [← Set.encard_pair hab]
  exact Set.encard_le_encard (Set.insert_subset_iff.mpr ⟨ha, Set.singleton_subset_iff.mpr hb⟩)

theorem big_of_two_le_encard {H : SimpleGraph V} {y : V} (h : 2 ≤ (H.neighborSet y).encard) :
    Big H y := by
  by_contra hn
  have h1 : (H.neighborSet y).encard ≤ 1 := by
    rw [Set.encard_le_one_iff]
    intro a b ha hb
    by_contra hab
    exact hn ⟨a, b, ha, hb, hab⟩
  have := h.trans h1
  norm_num at this

theorem nbr_eq {H : SimpleGraph V} {x y : V} (h : H.Adj x y) (hl : Leaf H x y) :
    H.neighborSet x = {y} := by
  ext w
  rw [Set.mem_singleton_iff]
  exact ⟨fun hw => hl w hw, fun hw => hw ▸ h⟩

/-! ### A chosen neighbour -/

open Classical in
/-- A neighbour of `x` in `H`, when there is one. -/
noncomputable def nb (H : SimpleGraph V) (x : V) : V :=
  if h : (H.neighborSet x).Nonempty then h.some else x

theorem nb_adj {H : SimpleGraph V} {x : V} (h : (H.neighborSet x).Nonempty) :
    H.Adj x (nb H x) := by
  unfold nb
  rw [dite_eq_left h]
  exact h.some_mem

/-! ### Star forests from the absence of `P₄` (as in `Sanity.lean`) -/

/-- In `H`, every neighbour of `x` has no neighbour other than `x`. -/
def StarAt (H : SimpleGraph V) (x : V) : Prop :=
  ∀ w, H.Adj x w → ∀ w', H.Adj w w' → w' = x

/-- `H` has no walk `a - b - c - d` with `a ≠ c` and `b ≠ d`. -/
def NoP4 (H : SimpleGraph V) : Prop :=
  ∀ a b c d, H.Adj a b → H.Adj b c → H.Adj c d → a ≠ c → b ≠ d → False

theorem reach_starAt {H : SimpleGraph V} {x : V} (hx : StarAt H x) {u : V}
    (hu : H.Reachable x u) : u = x ∨ H.Adj x u := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hu
  induction hu with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    rcases ih with rfl | hxb
    · exact Or.inr hbc
    · exact Or.inl (hx _ hxb _ hbc)

theorem starAt_of_two {H : SimpleGraph V} (h4 : NoP4 H) {x a b : V}
    (ha : H.Adj x a) (hb : H.Adj x b) (hab : a ≠ b) : StarAt H x := by
  intro w hw w' hw'
  by_contra hne
  by_cases haw : a = w
  · subst haw
    exact h4 b x a w' hb.symm hw hw' (Ne.symm hab) (Ne.symm hne)
  · exact h4 a x w w' ha.symm hw hw' haw (Ne.symm hne)

theorem exists_starAt {H : SimpleGraph V} (h4 : NoP4 H) (r : V) :
    ∃ x, H.Reachable r x ∧ StarAt H x := by
  by_cases hr : StarAt H r
  · exact ⟨r, SimpleGraph.Reachable.refl r, hr⟩
  · simp only [StarAt, not_forall] at hr
    obtain ⟨w, hw, w', hw', hne⟩ := hr
    exact ⟨w, hw.reachable, starAt_of_two h4 hw.symm hw' (Ne.symm hne)⟩

/-- A graph with no walk `a - b - c - d` (`a ≠ c`, `b ≠ d`) is a star forest. -/
theorem isStarForest_of_noP4 {H : SimpleGraph V} (h4 : NoP4 H) : IsStarForest H := by
  intro C
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h r =>
    obtain ⟨x, hrx, hx⟩ := exists_starAt h4 r
    refine ⟨x, fun u v huv hu => ?_⟩
    have hxu : H.Reachable x u :=
      hrx.symm.trans (SimpleGraph.ConnectedComponent.eq.1 hu).symm
    rcases reach_starAt hx hxu with rfl | hxu'
    · exact Or.inl rfl
    · exact Or.inr (hx u hxu' v huv)

/-! ### `C₄` -/

/-- A closed walk `a - b - c - d - a` with `a ≠ c` and `b ≠ d` is a copy of `C₄`. -/
theorem not_c4Free {G : SimpleGraph V} {a b c d : V} (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hda : G.Adj d a) (hac : a ≠ c) (hbd : b ≠ d) : ¬C4Free G := by
  intro hF
  apply hF
  let f : Fin 4 → V := ![a, b, c, d]
  have n1 := G.ne_of_adj hab
  have n2 := G.ne_of_adj hbc
  have n3 := G.ne_of_adj hcd
  have n4 := G.ne_of_adj hda
  refine ⟨⟨⟨f, fun {i j} h => ?_⟩, fun i j hij => ?_⟩⟩
  · have h' := (SimpleGraph.cycleGraph_adj (n := 2)).mp h
    fin_cases i <;> fin_cases j <;>
      first
        | exact hab | exact hbc | exact hcd | exact hda
        | exact hab.symm | exact hbc.symm | exact hcd.symm | exact hda.symm
        | exact absurd h' (by decide)
  · fin_cases i <;> fin_cases j <;>
      first
        | rfl
        | exact absurd hij n1 | exact absurd hij n2 | exact absurd hij n3 | exact absurd hij n4
        | exact absurd hij hac | exact absurd hij hbd
        | exact absurd hij n1.symm | exact absurd hij n2.symm | exact absurd hij n3.symm
        | exact absurd hij n4.symm | exact absurd hij hac.symm | exact absurd hij hbd.symm

/-! ### Girth -/

theorem eight_le_false {n : ℕ} (h : (8 : ℕ∞) ≤ (n : ℕ∞)) (hn : n < 8) : False := by
  have : (8 : ℕ) ≤ n := by exact_mod_cast h
  omega

set_option linter.unusedSimpArgs false in
/-- With girth at least 8 there are no two paths `u - x₁ - y₁ - v` and `u - x₂ - y₂ - v` of
length 3 with `x₁ ≠ x₂` (they would close a 4-cycle or a 6-cycle). -/
theorem no_two_paths {G : SimpleGraph V} {side : V → Bool} (hb : IsBip G side)
    (h8 : (8 : ℕ∞) ≤ G.egirth) {u x1 y1 v x2 y2 : V}
    (h1 : G.Adj u x1) (h2 : G.Adj x1 y1) (h3 : G.Adj y1 v)
    (h4 : G.Adj u x2) (h5 : G.Adj x2 y2) (h6 : G.Adj y2 v)
    (hx : x1 ≠ x2) (hx1 : x1 ≠ v) (hx2 : x2 ≠ v) (hy1 : y1 ≠ u) (hy2 : y2 ≠ u) : False := by
  have s1 := bool_ne (side_ne hb h1)
  have s2 := bool_ne (side_ne hb h2)
  have s3 := bool_ne (side_ne hb h3)
  have s4 := bool_ne (side_ne hb h4)
  have s5 := bool_ne (side_ne hb h5)
  rw [s1, Bool.not_not] at s2
  rw [s2] at s3
  rw [s4, Bool.not_not] at s5
  have s0 : side u = side u := rfl
  have a1 : u ≠ x1 := ne_of_sides s0 s1
  have a2 : u ≠ v := ne_of_sides s0 s3
  have a3 : u ≠ x2 := ne_of_sides s0 s4
  have a4 : y1 ≠ x1 := ne_of_sides s2 s1
  have a5 : y1 ≠ v := ne_of_sides s2 s3
  have a6 : y1 ≠ x2 := ne_of_sides s2 s4
  have a7 : y2 ≠ x1 := ne_of_sides s5 s1
  have a8 : y2 ≠ v := ne_of_sides s5 s3
  have a9 : y2 ≠ x2 := ne_of_sides s5 s4
  by_cases hyy : y1 = y2
  · subst hyy
    have hc : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
        (SimpleGraph.Walk.cons h5.symm (SimpleGraph.Walk.cons h4.symm
          SimpleGraph.Walk.nil)))).IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      simp [SimpleGraph.Walk.cons_isPath_iff, Sym2.eq_iff, a1, a3, a4, a6, hx, hy1,
        a1.symm, a3.symm, a4.symm, a6.symm, hx.symm, hy1.symm]
    have h := h8.trans hc.egirth_le_length
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h
    exact eight_le_false h (by norm_num)
  · have hc : (SimpleGraph.Walk.cons h1 (SimpleGraph.Walk.cons h2
        (SimpleGraph.Walk.cons h3 (SimpleGraph.Walk.cons h6.symm
          (SimpleGraph.Walk.cons h5.symm (SimpleGraph.Walk.cons h4.symm
            SimpleGraph.Walk.nil)))))).IsCycle := by
      rw [SimpleGraph.Walk.cons_isCycle_iff]
      simp [SimpleGraph.Walk.cons_isPath_iff, Sym2.eq_iff, a1, a2, a3, a4, a5, a6, a7, a8,
        a9, hx, hx1, hx2, hy1, hy2, hyy, a1.symm, a2.symm, a3.symm, a4.symm, a5.symm,
        a6.symm, a7.symm, a8.symm, a9.symm, hx.symm, hx1.symm, hx2.symm, hy1.symm, hy2.symm,
        Ne.symm hyy]
    have h := h8.trans hc.egirth_le_length
    simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at h
    exact eight_le_false h (by norm_num)

end CFH

end ReadabilityThreeBipartiteNpComplete
