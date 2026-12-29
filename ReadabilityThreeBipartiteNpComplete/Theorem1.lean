/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Good
public import ReadabilityThreeBipartiteNpComplete.Overlap
public import Mathlib.Data.Fintype.Powerset

set_option autoImplicit false

/-! Theorem 1 (⇐). On a finite bipartite graph of girth at least 8, a partition satisfying
(1)-(4) gives readability at most 3, witnessed by an overlap labeling with every string of
length exactly 3.

Every vertex `x` gets three symbols `σ x`, `τ x`, `ρ x` (the source's layers 1, 2 and 3); a
`V_s`-vertex is labelled `ρ τ σ` and a `V_p`-vertex `σ τ ρ`, so the overlaps of length 1, 2 and 3
of `u ∈ V_s` onto `v ∈ V_p` are `σ u = σ v`, `τ u = σ v ∧ σ u = τ v` and
`ρ u = σ v ∧ τ u = τ v ∧ σ u = ρ v`. A symbol is a tag in `Fin 6` with a set of vertices:
* `σ x` is `(0, star of x in E₁)` if `x` has an `E₁`-edge, else `(1, N_{E₂}(x))` if `x` is a
  leaf of an `E₂`-star with at least two edges, else `(5, {x})`;
* `τ x` is `σ` of an `E₂`-neighbour, else `σ` of an `E₂`-neighbour of the `E₃`-partner, else
  `(2, {x, partner})` on an `E₃`-edge, else `(3, {x})`;
* `ρ x` is `σ` of the `E₃`-partner, else `(4, {x})`.
The symbols are finitely many and are sent injectively into `ℕ`. A false overlap of length 2 or
3 gives two paths of length 3 from `u` to `v` whose first edges differ, hence a cycle of length
4 or 6. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete

namespace CFH

variable {V : Type*}

/-! ### The star of a vertex in a star forest -/

open Classical in
/-- The centre of the star of `x`: its neighbour when `x` is a leaf at a vertex of degree at
least 2, and `x` itself otherwise. -/
noncomputable def ctr (H : SimpleGraph V) (x : V) : V :=
  if h : ∃ y, H.Adj x y ∧ Leaf H x y ∧ Big H y then h.choose else x

/-- The vertex set of the star of `x`. -/
def sym1 (H : SimpleGraph V) (x : V) : Set V :=
  insert (ctr H x) (H.neighborSet (ctr H x))

theorem ctr_spec (H : SimpleGraph V) (x : V) : x = ctr H x ∨ H.Adj x (ctr H x) := by
  unfold ctr
  split_ifs with h
  · exact Or.inr h.choose_spec.1
  · exact Or.inl rfl

theorem ctr_of {H : SimpleGraph V} {x y : V} (h : H.Adj x y) (hl : Leaf H x y) (hy : Big H y) :
    ctr H x = y := by
  have hex : ∃ y, H.Adj x y ∧ Leaf H x y ∧ Big H y := ⟨y, h, hl, hy⟩
  unfold ctr
  rw [dite_eq_left hex]
  exact hl _ hex.choose_spec.1

theorem ctr_self {H : SimpleGraph V} {x : V} (h : ¬∃ y, H.Adj x y ∧ Leaf H x y ∧ Big H y) :
    ctr H x = x := by
  unfold ctr
  rw [dite_eq_right h]

theorem mem_sym1 (H : SimpleGraph V) (x : V) : x ∈ sym1 H x := by
  rcases ctr_spec H x with h | h
  · exact Set.mem_insert_iff.mpr (Or.inl h)
  · exact Set.mem_insert_iff.mpr (Or.inr h.symm)

theorem sym1_eq_of_leaf {H : SimpleGraph V} {u v : V} (h : H.Adj u v) (hl : Leaf H u v) :
    sym1 H u = sym1 H v := by
  by_cases hv : Big H v
  · have h1 : ctr H u = v := ctr_of h hl hv
    have h2 : ctr H v = v := ctr_self fun ⟨y, _, hly, _⟩ => not_big_of_leaf hly hv
    unfold sym1
    rw [h1, h2]
  · have hlv : Leaf H v u := fun w hw => by
      by_contra hne
      exact hv ⟨u, w, h.symm, hw, Ne.symm hne⟩
    have h1 : ctr H u = u := ctr_self fun ⟨y, hy, _, hby⟩ => hv ((hl y hy) ▸ hby)
    have h2 : ctr H v = v := ctr_self fun ⟨y, hy, _, hby⟩ =>
      not_big_of_leaf hl ((hlv y hy) ▸ hby)
    unfold sym1
    rw [h1, h2, nbr_eq h hl, nbr_eq h.symm hlv]
    exact Set.pair_comm u v

/-- The two ends of an edge of a star forest have the same star. -/
theorem sym1_eq_of_adj {H : SimpleGraph V} (hH : IsStarForest H) {u v : V} (h : H.Adj u v) :
    sym1 H u = sym1 H v := by
  rcases star_edge hH h with hl | hl
  · exact sym1_eq_of_leaf h hl
  · exact (sym1_eq_of_leaf h.symm hl).symm

theorem sym1_cases {H : SimpleGraph V} {a b : V} (e : sym1 H a = sym1 H b) :
    (a = ctr H b ∨ H.Adj (ctr H b) a) ∧ (b = ctr H b ∨ H.Adj (ctr H b) b) := by
  have ha := mem_sym1 H a
  rw [e] at ha
  exact ⟨Set.mem_insert_iff.mp ha, Set.mem_insert_iff.mp (mem_sym1 H b)⟩

/-! ### The three symbols -/

section Suf

variable (G : SimpleGraph V) (c : Sym2 V → Fin 3)

open Classical in
/-- Layer 1: `s₃` on `V_s` and `p₁` on `V_p`. -/
noncomputable def sig (x : V) : Fin 6 × Set V :=
  if ((colourClass G c 0).neighborSet x).Nonempty then (0, sym1 (colourClass G c 0) x)
  else if ∃ y, (colourClass G c 1).Adj x y ∧ Big (colourClass G c 1) y then
    (1, (colourClass G c 1).neighborSet x)
  else (5, {x})

open Classical in
/-- Layer 2: `s₂` on `V_s` and `p₂` on `V_p`. -/
noncomputable def tau (x : V) : Fin 6 × Set V :=
  if ((colourClass G c 1).neighborSet x).Nonempty then sig G c (nb (colourClass G c 1) x)
  else if ∃ y, (colourClass G c 2).Adj x y ∧ ((colourClass G c 1).neighborSet y).Nonempty then
    sig G c (nb (colourClass G c 1) (nb (colourClass G c 2) x))
  else if ((colourClass G c 2).neighborSet x).Nonempty then
    (2, insert x ((colourClass G c 2).neighborSet x))
  else (3, {x})

open Classical in
/-- Layer 3: `s₁` on `V_s` and `p₃` on `V_p`. -/
noncomputable def rho (x : V) : Fin 6 × Set V :=
  if ((colourClass G c 2).neighborSet x).Nonempty then sig G c (nb (colourClass G c 2) x)
  else (4, {x})

variable {G c}

theorem sig_fst (x : V) : (sig G c x).1 = 0 ∨ (sig G c x).1 = 1 ∨ (sig G c x).1 = 5 := by
  unfold sig
  split_ifs <;> simp

theorem sig_of_E1 {x : V} (h : ((colourClass G c 0).neighborSet x).Nonempty) :
    sig G c x = (0, sym1 (colourClass G c 0) x) := by
  unfold sig
  rw [ite_eq_left h]

theorem sig_of_big {x y : V} (h0 : (colourClass G c 0).neighborSet x = ∅)
    (h : (colourClass G c 1).Adj x y) (hy : Big (colourClass G c 1) y) :
    sig G c x = (1, (colourClass G c 1).neighborSet x) := by
  unfold sig
  rw [ite_eq_right (by rw [h0]; exact Set.not_nonempty_empty), ite_eq_left ⟨y, h, hy⟩]

theorem sig_cases {a b : V} (e : sig G c a = sig G c b) :
    (sym1 (colourClass G c 0) a = sym1 (colourClass G c 0) b) ∨
      ((∃ y, (colourClass G c 1).Adj a y ∧ Big (colourClass G c 1) y) ∧
        (colourClass G c 1).neighborSet a = (colourClass G c 1).neighborSet b) ∨ a = b := by
  unfold sig at e
  by_cases ha1 : ((colourClass G c 0).neighborSet a).Nonempty
  · rw [ite_eq_left ha1] at e
    by_cases hb1 : ((colourClass G c 0).neighborSet b).Nonempty
    · rw [ite_eq_left hb1] at e
      exact Or.inl (Prod.mk.inj e).2
    · rw [ite_eq_right hb1] at e
      split_ifs at e <;> simp at e
  · rw [ite_eq_right ha1] at e
    by_cases ha2 : ∃ y, (colourClass G c 1).Adj a y ∧ Big (colourClass G c 1) y
    · rw [ite_eq_left ha2] at e
      by_cases hb1 : ((colourClass G c 0).neighborSet b).Nonempty
      · rw [ite_eq_left hb1] at e
        simp at e
      · rw [ite_eq_right hb1] at e
        by_cases hb2 : ∃ y, (colourClass G c 1).Adj b y ∧ Big (colourClass G c 1) y
        · rw [ite_eq_left hb2] at e
          exact Or.inr (Or.inl ⟨ha2, (Prod.mk.inj e).2⟩)
        · rw [ite_eq_right hb2] at e
          simp at e
    · rw [ite_eq_right ha2] at e
      by_cases hb1 : ((colourClass G c 0).neighborSet b).Nonempty
      · rw [ite_eq_left hb1] at e
        simp at e
      · rw [ite_eq_right hb1] at e
        by_cases hb2 : ∃ y, (colourClass G c 1).Adj b y ∧ Big (colourClass G c 1) y
        · rw [ite_eq_left hb2] at e
          simp at e
        · rw [ite_eq_right hb2] at e
          exact Or.inr (Or.inr (Set.singleton_eq_singleton_iff.mp (Prod.mk.inj e).2))

/-- Equal `σ` on the two sides means an `E₁`-edge. -/
theorem sig_cross {side : V → Bool} (hb : IsBip G side) {a b : V} (e : sig G c a = sig G c b)
    (hs : side a ≠ side b) : (colourClass G c 0).Adj a b := by
  rcases sig_cases e with e1 | ⟨⟨y, hy, -⟩, e2⟩ | rfl
  · obtain ⟨h1, h2⟩ := sym1_cases e1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) (fun h => hs (h ▸ rfl))
    · rw [h1]
      exact h2
    · rw [h2]
      exact h1.symm
    · exact absurd (bool_three (side_ne hb (adj_of_class h1)).symm
        (side_ne hb (adj_of_class h2)).symm) hs
  · have hy' : (colourClass G c 1).Adj b y := by
      have : y ∈ (colourClass G c 1).neighborSet a := hy
      rw [e2] at this
      exact this
    exact absurd (bool_three (side_ne hb (adj_of_class hy)) (side_ne hb (adj_of_class hy'))) hs
  · exact absurd rfl hs

/-- Equal `σ` at two distinct vertices of one side: a common `E₁`-neighbour, or the same
`E₂`-neighbourhood. -/
theorem sig_same {side : V → Bool} (hb : IsBip G side) {a b : V} (e : sig G c a = sig G c b)
    (hs : side a = side b) (hne : a ≠ b) :
    (∃ z, (colourClass G c 0).Adj z a ∧ (colourClass G c 0).Adj z b) ∨
      ((colourClass G c 1).neighborSet a = (colourClass G c 1).neighborSet b ∧
        ((colourClass G c 1).neighborSet a).Nonempty) := by
  rcases sig_cases e with e1 | ⟨⟨y, hy, -⟩, e2⟩ | rfl
  · obtain ⟨h1, h2⟩ := sym1_cases e1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [← h1] at h2
      exact absurd hs (side_ne hb (adj_of_class h2))
    · rw [← h2] at h1
      exact absurd hs (side_ne hb (adj_of_class h1)).symm
    · exact Or.inl ⟨_, h1, h2⟩
  · exact Or.inr ⟨e2, ⟨y, hy⟩⟩
  · exact absurd rfl hne

theorem tau_of_E2 {x : V} (h : ((colourClass G c 1).neighborSet x).Nonempty) :
    tau G c x = sig G c (nb (colourClass G c 1) x) := by
  unfold tau
  rw [ite_eq_left h]

theorem tau_of_E3 {x : V} (h0 : ¬((colourClass G c 1).neighborSet x).Nonempty)
    (h : ∃ y, (colourClass G c 2).Adj x y ∧ ((colourClass G c 1).neighborSet y).Nonempty) :
    tau G c x = sig G c (nb (colourClass G c 1) (nb (colourClass G c 2) x)) := by
  unfold tau
  rw [ite_eq_right h0, ite_eq_left h]

theorem tau_of_E3' {x : V} (h0 : ¬((colourClass G c 1).neighborSet x).Nonempty)
    (h : ¬∃ y, (colourClass G c 2).Adj x y ∧ ((colourClass G c 1).neighborSet y).Nonempty)
    (h3 : ((colourClass G c 2).neighborSet x).Nonempty) :
    tau G c x = (2, insert x ((colourClass G c 2).neighborSet x)) := by
  unfold tau
  rw [ite_eq_right h0, ite_eq_right h, ite_eq_left h3]

theorem tau_else {x : V} (h0 : ¬((colourClass G c 1).neighborSet x).Nonempty)
    (h : ¬∃ y, (colourClass G c 2).Adj x y ∧ ((colourClass G c 1).neighborSet y).Nonempty)
    (h3 : ¬((colourClass G c 2).neighborSet x).Nonempty) : tau G c x = (3, {x}) := by
  unfold tau
  rw [ite_eq_right h0, ite_eq_right h, ite_eq_right h3]

theorem rho_of {x : V} (h : ((colourClass G c 2).neighborSet x).Nonempty) :
    rho G c x = sig G c (nb (colourClass G c 2) x) := by
  unfold rho
  rw [ite_eq_left h]

theorem rho_else {x : V} (h : ¬((colourClass G c 2).neighborSet x).Nonempty) :
    rho G c x = (4, {x}) := by
  unfold rho
  rw [ite_eq_right h]

/-! ### Edges overlap -/

variable (hc : IsGoodPartition G c)
include hc

theorem nb3_eq {x y : V} (h : (colourClass G c 2).Adj x y) : nb (colourClass G c 2) x = y :=
  hc.2.2.1 x (nb_adj (H := colourClass G c 2) ⟨y, h⟩) h

theorem tau_eq_sig_of_adj2 {x y : V} (h : (colourClass G c 1).Adj x y) :
    tau G c x = sig G c y := by
  rw [tau_of_E2 ⟨y, h⟩]
  have hw : (colourClass G c 1).Adj x (nb (colourClass G c 1) x) := nb_adj ⟨y, h⟩
  by_cases hwy : nb (colourClass G c 1) x = y
  · rw [hwy]
  have hbig : Big (colourClass G c 1) x := ⟨_, y, hw, h, hwy⟩
  have hlw := leaf_of_big hc.2.1.1 hw.symm hbig
  have hly := leaf_of_big hc.2.1.1 h.symm hbig
  have h2 := two_le_encard_of_big hbig
  rw [sig_of_big (hc.2.1.2 _ x hw.symm h2) hw.symm hbig, sig_of_big (hc.2.1.2 y x h.symm h2)
    h.symm hbig, nbr_eq hw.symm hlw, nbr_eq h.symm hly]

theorem rho_eq_sig_of_adj3 {x y : V} (h : (colourClass G c 2).Adj x y) :
    rho G c x = sig G c y := by
  rw [rho_of ⟨y, h⟩, nb3_eq hc h]

theorem tau_eq_of_adj3_aux {x y : V} (h : (colourClass G c 2).Adj x y)
    (hx : ((colourClass G c 1).neighborSet x).Nonempty) : tau G c x = tau G c y := by
  have hy0 : ¬((colourClass G c 1).neighborSet y).Nonempty := by
    rcases hc.2.2.2 x y h with h0 | h0
    · rw [h0] at hx
      exact absurd hx Set.not_nonempty_empty
    · rw [h0]
      exact Set.not_nonempty_empty
  rw [tau_of_E2 hx, tau_of_E3 hy0 ⟨x, h.symm, hx⟩, nb3_eq hc h.symm]

theorem tau_eq_of_adj3 {x y : V} (h : (colourClass G c 2).Adj x y) :
    tau G c x = tau G c y := by
  by_cases hx : ((colourClass G c 1).neighborSet x).Nonempty
  · exact tau_eq_of_adj3_aux hc h hx
  by_cases hy : ((colourClass G c 1).neighborSet y).Nonempty
  · exact (tau_eq_of_adj3_aux hc h.symm hy).symm
  have nx : ¬∃ z, (colourClass G c 2).Adj x z ∧ ((colourClass G c 1).neighborSet z).Nonempty :=
    fun ⟨z, hz, hz2⟩ => hy ((hc.2.2.1 x hz h) ▸ hz2)
  have ny : ¬∃ z, (colourClass G c 2).Adj y z ∧ ((colourClass G c 1).neighborSet z).Nonempty :=
    fun ⟨z, hz, hz2⟩ => hx ((hc.2.2.1 y hz h.symm) ▸ hz2)
  rw [tau_of_E3' hx nx ⟨y, h⟩, tau_of_E3' hy ny ⟨x, h.symm⟩,
    nbr_eq h (fun w hw => hc.2.2.1 x hw h), nbr_eq h.symm (fun w hw => hc.2.2.1 y hw h.symm),
    Set.pair_comm x y]

/-- Every edge overlaps, with length 1, 2 or 3 by its colour. -/
theorem fwd {u v : V} (h : G.Adj u v) :
    sig G c u = sig G c v ∨ (tau G c u = sig G c v ∧ sig G c u = tau G c v) ∨
      (rho G c u = sig G c v ∧ tau G c u = tau G c v ∧ sig G c u = rho G c v) := by
  have hi : c s(u, v) = 0 ∨ c s(u, v) = 1 ∨ c s(u, v) = 2 := by
    generalize c s(u, v) = i
    fin_cases i <;> simp
  rcases hi with hi | hi | hi
  · have h1 : (colourClass G c 0).Adj u v := colourClass_adj.mpr ⟨h, hi⟩
    left
    rw [sig_of_E1 ⟨v, h1⟩, sig_of_E1 ⟨u, h1.symm⟩, sym1_eq_of_adj hc.1 h1]
  · have h2 : (colourClass G c 1).Adj u v := colourClass_adj.mpr ⟨h, hi⟩
    exact Or.inr (Or.inl ⟨tau_eq_sig_of_adj2 hc h2, (tau_eq_sig_of_adj2 hc h2.symm).symm⟩)
  · have h3 : (colourClass G c 2).Adj u v := colourClass_adj.mpr ⟨h, hi⟩
    exact Or.inr (Or.inr ⟨rho_eq_sig_of_adj3 hc h3, tau_eq_of_adj3 hc h3,
      (rho_eq_sig_of_adj3 hc h3.symm).symm⟩)

/-! ### False overlaps give short cycles -/

/-- A false overlap through `τ u = σ v` gives a path `u - x₁ - y₁ - v` whose first edge is not in
`E₁` and whose last edge is in `E₁`. -/
theorem path_tau {side : V → Bool} (hb : IsBip G side) {u v : V} (e : tau G c u = sig G c v)
    (hs : side u ≠ side v) (hn : ¬G.Adj u v) :
    ∃ x1 y1, G.Adj u x1 ∧ G.Adj x1 y1 ∧ G.Adj y1 v ∧ c s(u, x1) ≠ 0 ∧ c s(y1, v) = 0 ∧
      x1 ≠ v ∧ y1 ≠ u := by
  by_cases h2 : ((colourClass G c 1).neighborSet u).Nonempty
  · rw [tau_of_E2 h2] at e
    obtain ⟨w, hw, ew⟩ : ∃ w, (colourClass G c 1).Adj u w ∧ sig G c w = sig G c v :=
      ⟨_, nb_adj h2, e⟩
    have hsw : side w = side v := bool_three (side_ne hb (adj_of_class hw)).symm hs.symm
    by_cases hwv : w = v
    · exact absurd (hwv ▸ adj_of_class hw) hn
    rcases sig_same hb ew hsw hwv with ⟨z, hz1, hz2⟩ | ⟨e2, -⟩
    · refine ⟨w, z, adj_of_class hw, (adj_of_class hz1).symm, adj_of_class hz2, ?_,
        col_of_class hz2, hwv, ?_⟩
      · rw [col_of_class hw]
        decide
      · rintro rfl
        exact hn (adj_of_class hz2)
    · have : u ∈ (colourClass G c 1).neighborSet v := by
        rw [← e2]
        exact hw.symm
      exact absurd (adj_of_class this).symm hn
  · by_cases h3 : ∃ y, (colourClass G c 2).Adj u y ∧ ((colourClass G c 1).neighborSet y).Nonempty
    · rw [tau_of_E3 h2 h3] at e
      obtain ⟨y, hy, hy2⟩ := h3
      rw [nb3_eq hc hy] at e
      obtain ⟨u0, hu0, eu0⟩ : ∃ u0, (colourClass G c 1).Adj y u0 ∧ sig G c u0 = sig G c v :=
        ⟨_, nb_adj hy2, e⟩
      have hsu0 : side u0 = side u :=
        bool_three (side_ne hb (adj_of_class hu0)).symm (side_ne hb (adj_of_class hy))
      have h1 := sig_cross hb eu0 (by rw [hsu0]; exact hs)
      refine ⟨y, u0, adj_of_class hy, adj_of_class hu0, adj_of_class h1, ?_, col_of_class h1,
        ?_, ?_⟩
      · rw [col_of_class hy]
        decide
      · rintro rfl
        exact hn (adj_of_class hy)
      · rintro rfl
        exact h2 ⟨y, hu0.symm⟩
    · exfalso
      have hf := sig_fst (G := G) (c := c) v
      by_cases h3' : ((colourClass G c 2).neighborSet u).Nonempty
      · rw [tau_of_E3' h2 h3 h3'] at e
        rw [← e] at hf
        simp at hf
      · rw [tau_else h2 h3 h3'] at e
        rw [← e] at hf
        simp at hf

omit hc in
/-- A false overlap through `ρ u = σ v` gives a path `u - x₁ - y₁ - v` whose first edge is in
`E₃` and whose last edge is not. -/
theorem path_rho {side : V → Bool} (hb : IsBip G side) {u v : V} (e : rho G c u = sig G c v)
    (hs : side u ≠ side v) (hn : ¬G.Adj u v) :
    ∃ x1 y1, G.Adj u x1 ∧ G.Adj x1 y1 ∧ G.Adj y1 v ∧ c s(u, x1) = 2 ∧ c s(y1, v) ≠ 2 ∧
      x1 ≠ v ∧ y1 ≠ u := by
  by_cases h3 : ((colourClass G c 2).neighborSet u).Nonempty
  · rw [rho_of h3] at e
    obtain ⟨w, hw, ew⟩ : ∃ w, (colourClass G c 2).Adj u w ∧ sig G c w = sig G c v :=
      ⟨_, nb_adj h3, e⟩
    have hsw : side w = side v := bool_three (side_ne hb (adj_of_class hw)).symm hs.symm
    by_cases hwv : w = v
    · exact absurd (hwv ▸ adj_of_class hw) hn
    rcases sig_same hb ew hsw hwv with ⟨z, hz1, hz2⟩ | ⟨e2, ⟨z, hz⟩⟩
    · refine ⟨w, z, adj_of_class hw, (adj_of_class hz1).symm, adj_of_class hz2,
        col_of_class hw, ?_, hwv, ?_⟩
      · rw [col_of_class hz2]
        decide
      · rintro rfl
        exact hn (adj_of_class hz2)
    · have hzv : (colourClass G c 1).Adj v z := by
        have : z ∈ (colourClass G c 1).neighborSet v := by
          rw [← e2]
          exact hz
        exact this
      refine ⟨w, z, adj_of_class hw, adj_of_class hz, (adj_of_class hzv).symm,
        col_of_class hw, ?_, hwv, ?_⟩
      · rw [Sym2.eq_swap, col_of_class hzv]
        decide
      · rintro rfl
        exact hn (adj_of_class hzv).symm
  · exfalso
    have hf := sig_fst (G := G) (c := c) v
    rw [rho_else h3] at e
    rw [← e] at hf
    simp at hf

/-- Overlaps imply edges. -/
theorem bwd {side : V → Bool} (hb : IsBip G side) (h8 : (8 : ℕ∞) ≤ G.egirth) {u v : V}
    (hs : side u ≠ side v)
    (hO : sig G c u = sig G c v ∨ (tau G c u = sig G c v ∧ sig G c u = tau G c v) ∨
      (rho G c u = sig G c v ∧ tau G c u = tau G c v ∧ sig G c u = rho G c v)) :
    G.Adj u v := by
  by_contra hn
  rcases hO with e | ⟨e1, e2⟩ | ⟨e1, -, e3⟩
  · exact hn (adj_of_class (sig_cross hb e hs))
  · obtain ⟨x1, y1, a1, a2, a3, c1, -, n1, n2⟩ := path_tau hc hb e1 hs hn
    obtain ⟨a', b', b1, b2, b3, -, d2, m1, m2⟩ :=
      path_tau hc hb e2.symm (Ne.symm hs) (fun h => hn h.symm)
    refine no_two_paths hb h8 a1 a2 a3 b3.symm b2.symm b1.symm ?_ n1 m2 n2 m1
    rintro rfl
    rw [Sym2.eq_swap] at d2
    exact c1 d2
  · obtain ⟨x1, y1, a1, a2, a3, c1, -, n1, n2⟩ := path_rho hb e1 hs hn
    obtain ⟨a', b', b1, b2, b3, -, d2, m1, m2⟩ :=
      path_rho hb e3.symm (Ne.symm hs) (fun h => hn h.symm)
    refine no_two_paths hb h8 a1 a2 a3 b3.symm b2.symm b1.symm ?_ n1 m2 n2 m1
    rintro rfl
    rw [Sym2.eq_swap] at d2
    exact d2 c1

end Suf

/-- Overlaps of two strings of length 3. -/
theorem overlaps3 (a1 a2 a3 b1 b2 b3 : ℕ) :
    Overlaps [a1, a2, a3] [b1, b2, b3] ↔
      a3 = b1 ∨ (a2 = b1 ∧ a3 = b2) ∨ (a1 = b1 ∧ a2 = b2 ∧ a3 = b3) := by
  rw [← overlapsB_iff_aux]
  simp [overlapsB, List.range_succ]

end CFH

open CFH in
/-- Theorem 1 (⇐). -/
theorem thm1_suf_aux {V : Type*} [Finite V] (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) (h8 : (8 : ℕ∞) ≤ G.egirth) (h : ∃ c, IsGoodPartition G c) :
    ReadLe G side 3 := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin (Fin 6 × Set V)
  let e : Fin 6 × Set V → ℕ := fun t => (eqv t : ℕ)
  have he : Function.Injective e := fun a b hab => eqv.injective (Fin.ext hab)
  let lab : V → List (Fin 6 × Set V) := fun x =>
    if side x = false then [rho G c x, tau G c x, sig G c x]
    else [sig G c x, tau G c x, rho G c x]
  refine ⟨fun x => (lab x).map e, fun u v hu hv => ?_, fun x => ?_⟩
  · have hs : side u ≠ side v := by
      rw [hu, hv]
      decide
    have hlu : lab u = [rho G c u, tau G c u, sig G c u] := ite_eq_left hu
    have hlv : lab v = [sig G c v, tau G c v, rho G c v] :=
      ite_eq_right (by rw [hv]; decide)
    show G.Adj u v ↔ Overlaps ((lab u).map e) ((lab v).map e)
    rw [hlu, hlv]
    simp only [List.map_cons, List.map_nil]
    rw [overlaps3]
    simp only [he.eq_iff]
    exact ⟨fwd hc, bwd hc hb h8 hs⟩
  · show ((lab x).map e).length ≤ 3
    simp only [lab]
    split_ifs <;> simp

end ReadabilityThreeBipartiteNpComplete
