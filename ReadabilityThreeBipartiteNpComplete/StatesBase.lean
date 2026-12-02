/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Good

set_option autoImplicit false

/-! Local forms for the automaton. A coloured graph is a triple `H : Fin 3 → SimpleGraph V`
(the colour classes). `Good3 H` is conditions (1)-(4) with stars written as "no `P₄`", and
`RS H r s` is the root state written with `Iso` (no neighbour), `Leaf` and `Big` (two distinct
neighbours) instead of neighbour sets and `encard`. Both agree with the Spec forms
(`good_iff`, `rs_iff`). Root states exist and are unique, and a good partition has valid root
states. Goodness and root states are inherited by restriction to a vertex set (`restr`) and are
invariant under copies (`IsCopy`). -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete

namespace CFH

variable {V W : Type*}

/-! ### Neighbour sets in local form -/

/-- `x` has no neighbour in `H`. -/
def Iso (H : SimpleGraph V) (x : V) : Prop :=
  ∀ w, ¬H.Adj x w

theorem nbr_empty_iff {H : SimpleGraph V} {x : V} : H.neighborSet x = ∅ ↔ Iso H x := by
  simp only [Set.eq_empty_iff_forall_notMem, SimpleGraph.mem_neighborSet, Iso]

theorem nbr_single_iff {H : SimpleGraph V} {x u : V} :
    H.neighborSet x = {u} ↔ H.Adj x u ∧ Leaf H x u := by
  constructor
  · intro h
    have hu : u ∈ H.neighborSet x := by
      rw [h]
      exact Set.mem_singleton u
    refine ⟨hu, fun w hw => ?_⟩
    have hw' : w ∈ H.neighborSet x := hw
    rw [h] at hw'
    exact hw'
  · rintro ⟨h, hl⟩
    exact nbr_eq h hl

theorem two_le_iff_big {H : SimpleGraph V} {x : V} :
    2 ≤ (H.neighborSet x).encard ↔ Big H x :=
  ⟨big_of_two_le_encard, two_le_encard_of_big⟩

theorem not_iso_of_adj {H : SimpleGraph V} {x y : V} (h : H.Adj x y) : ¬Iso H x :=
  fun hi => hi y h

theorem exists_adj_of_not_iso {H : SimpleGraph V} {x : V} (h : ¬Iso H x) : ∃ w, H.Adj x w := by
  by_contra hn
  exact h fun w hw => hn ⟨w, hw⟩

theorem leaf_of_not_big {H : SimpleGraph V} {x u : V} (hu : H.Adj x u) (hb : ¬Big H x) :
    Leaf H x u := fun w hw => by
  by_contra hne
  exact hb ⟨w, u, hw, hu, hne⟩

/-! ### Root states in local form -/

/-- The `E₁` coordinate in local form. -/
def T1 (H0 : SimpleGraph V) (r : V) : S1 → Prop
  | .zero => Iso H0 r
  | .L1 => ∃ u, H0.Adj r u ∧ Leaf H0 r u ∧ Leaf H0 u r
  | .L2 => ∃ u, H0.Adj r u ∧ Leaf H0 r u ∧ Big H0 u
  | .C => Big H0 r

/-- The `E₂` coordinate in local form. -/
def T2 (H0 H1 : SimpleGraph V) (r : V) : S2 → Prop
  | .zero => Iso H1 r
  | .L1F => ∃ u, H1.Adj r u ∧ Leaf H1 r u ∧ Leaf H1 u r ∧ Iso H0 u
  | .L1L => ∃ u, H1.Adj r u ∧ Leaf H1 r u ∧ Leaf H1 u r ∧ ¬Iso H0 u
  | .L2 => ∃ u, H1.Adj r u ∧ Leaf H1 r u ∧ Big H1 u
  | .C => Big H1 r

/-- The `E₃` coordinate in local form. -/
def T3 (H1 H2 : SimpleGraph V) (r : V) : S3 → Prop
  | .zero => Iso H2 r
  | .MF => ∃ u, H2.Adj r u ∧ Leaf H2 r u ∧ Iso H1 u
  | .ML => ∃ u, H2.Adj r u ∧ Leaf H2 r u ∧ ¬Iso H1 u

/-- The root state in local form. -/
def RS (H : Fin 3 → SimpleGraph V) (r : V) (s : RootState) : Prop :=
  T1 (H 0) r s.1 ∧ T2 (H 0) (H 1) r s.2.1 ∧ T3 (H 1) (H 2) r s.2.2

theorem hasS1_iff (H0 : SimpleGraph V) (r : V) (s : S1) : HasS1 H0 r s ↔ T1 H0 r s := by
  cases s <;> simp only [HasS1, T1, nbr_empty_iff, nbr_single_iff, two_le_iff_big]
  · constructor
    · rintro ⟨u, ⟨h1, h2⟩, -, h3⟩
      exact ⟨u, h1, h2, h3⟩
    · rintro ⟨u, h1, h2, h3⟩
      exact ⟨u, ⟨h1, h2⟩, h1.symm, h3⟩
  · constructor
    · rintro ⟨u, ⟨h1, h2⟩, h3⟩
      exact ⟨u, h1, h2, h3⟩
    · rintro ⟨u, h1, h2, h3⟩
      exact ⟨u, ⟨h1, h2⟩, h3⟩

theorem hasS2_iff (H0 H1 : SimpleGraph V) (r : V) (s : S2) :
    HasS2 H0 H1 r s ↔ T2 H0 H1 r s := by
  cases s <;> simp only [HasS2, T2, nbr_empty_iff, nbr_single_iff, two_le_iff_big, ne_eq]
  · constructor
    · rintro ⟨u, ⟨h1, h2⟩, ⟨-, h3⟩, h4⟩
      exact ⟨u, h1, h2, h3, h4⟩
    · rintro ⟨u, h1, h2, h3, h4⟩
      exact ⟨u, ⟨h1, h2⟩, ⟨h1.symm, h3⟩, h4⟩
  · constructor
    · rintro ⟨u, ⟨h1, h2⟩, ⟨-, h3⟩, h4⟩
      exact ⟨u, h1, h2, h3, h4⟩
    · rintro ⟨u, h1, h2, h3, h4⟩
      exact ⟨u, ⟨h1, h2⟩, ⟨h1.symm, h3⟩, h4⟩
  · constructor
    · rintro ⟨u, ⟨h1, h2⟩, h3⟩
      exact ⟨u, h1, h2, h3⟩
    · rintro ⟨u, h1, h2, h3⟩
      exact ⟨u, ⟨h1, h2⟩, h3⟩

theorem hasS3_iff (H1 H2 : SimpleGraph V) (r : V) (s : S3) :
    HasS3 H1 H2 r s ↔ T3 H1 H2 r s := by
  cases s <;> simp only [HasS3, T3, nbr_empty_iff, nbr_single_iff, ne_eq]
  · constructor
    · rintro ⟨u, ⟨h1, h2⟩, h3⟩
      exact ⟨u, h1, h2, h3⟩
    · rintro ⟨u, h1, h2, h3⟩
      exact ⟨u, ⟨h1, h2⟩, h3⟩
  · constructor
    · rintro ⟨u, ⟨h1, h2⟩, h3⟩
      exact ⟨u, h1, h2, h3⟩
    · rintro ⟨u, h1, h2, h3⟩
      exact ⟨u, ⟨h1, h2⟩, h3⟩

theorem rs_iff (G : SimpleGraph V) (c : Sym2 V → Fin 3) (r : V) (s : RootState) :
    HasRootState G c r s ↔ RS (colourClass G c) r s := by
  unfold HasRootState RS
  rw [hasS1_iff, hasS2_iff, hasS3_iff]

/-! ### Goodness in local form -/

/-- Conditions (1)-(4) in local form. -/
def Good3 (H : Fin 3 → SimpleGraph V) : Prop :=
  NoP4 (H 0) ∧ NoP4 (H 1) ∧ (∀ x y, (H 1).Adj x y → Big (H 1) y → Iso (H 0) x) ∧
    (∀ x a b, (H 2).Adj x a → (H 2).Adj x b → a = b) ∧
    ∀ u v, (H 2).Adj u v → Iso (H 1) u ∨ Iso (H 1) v

theorem good_iff (G : SimpleGraph V) (c : Sym2 V → Fin 3) :
    IsGoodPartition G c ↔ Good3 (colourClass G c) := by
  constructor
  · rintro ⟨h1, ⟨h2, hl⟩, h3, h4⟩
    refine ⟨fun a b c d => noP4 h1, fun a b c d => noP4 h2, fun x y hxy hy => ?_,
      fun x a b ha hb => h3 x ha hb, fun u v huv => ?_⟩
    · exact nbr_empty_iff.mp (hl x y hxy (two_le_encard_of_big hy))
    · rcases h4 u v huv with h | h
      · exact Or.inl (nbr_empty_iff.mp h)
      · exact Or.inr (nbr_empty_iff.mp h)
  · rintro ⟨h1, h2, hl, h3, h4⟩
    refine ⟨isStarForest_of_noP4 h1, ⟨isStarForest_of_noP4 h2, fun x y hxy hy =>
      nbr_empty_iff.mpr (hl x y hxy (big_of_two_le_encard hy))⟩,
      fun x a ha b hb => h3 x a b ha hb, fun u v huv => ?_⟩
    rcases h4 u v huv with h | h
    · exact Or.inl (nbr_empty_iff.mpr h)
    · exact Or.inr (nbr_empty_iff.mpr h)

/-! ### Uniqueness and existence of root states -/

theorem iso_ex_false {H : SimpleGraph V} {r : V} {Q : V → Prop} (hi : Iso H r)
    (h : ∃ u, H.Adj r u ∧ Q u) : False := by
  obtain ⟨u, hu, -⟩ := h
  exact hi u hu

theorem iso_big_false {H : SimpleGraph V} {r : V} (hi : Iso H r) (h : Big H r) : False := by
  obtain ⟨a, -, ha, -⟩ := h
  exact hi a ha

theorem leaf_big_false {H : SimpleGraph V} {r : V} {Q : V → Prop}
    (h : ∃ u, H.Adj r u ∧ Leaf H r u ∧ Q u) (hb : Big H r) : False := by
  obtain ⟨u, -, hl, -⟩ := h
  exact not_big_of_leaf hl hb

theorem ex_ex {H : SimpleGraph V} {r : V} {Q Q' : V → Prop}
    (h : ∃ u, H.Adj r u ∧ Leaf H r u ∧ Q u) (h' : ∃ u, H.Adj r u ∧ Leaf H r u ∧ Q' u) :
    ∃ u, Q u ∧ Q' u := by
  obtain ⟨u, -, hl, hq⟩ := h
  obtain ⟨u', hu', -, hq'⟩ := h'
  obtain rfl := hl u' hu'
  exact ⟨u', hq, hq'⟩

theorem T1_unique {H : SimpleGraph V} {r : V} {s t : S1} (hs : T1 H r s) (ht : T1 H r t) :
    s = t := by
  cases s <;> cases t <;> simp only [T1] at hs ht
  all_goals first
    | rfl
    | exact (iso_ex_false hs ht).elim
    | exact (iso_ex_false ht hs).elim
    | exact (iso_big_false hs ht).elim
    | exact (iso_big_false ht hs).elim
    | exact (leaf_big_false hs ht).elim
    | exact (leaf_big_false ht hs).elim
    | (obtain ⟨u, h1, h2⟩ := ex_ex hs ht
       first
         | exact absurd h2 (not_big_of_leaf h1)
         | exact absurd h1 (not_big_of_leaf h2))

theorem T2_unique {H0 H1 : SimpleGraph V} {r : V} {s t : S2} (hs : T2 H0 H1 r s)
    (ht : T2 H0 H1 r t) : s = t := by
  cases s <;> cases t <;> simp only [T2] at hs ht
  all_goals first
    | rfl
    | exact (iso_ex_false hs ht).elim
    | exact (iso_ex_false ht hs).elim
    | exact (iso_big_false hs ht).elim
    | exact (iso_big_false ht hs).elim
    | exact (leaf_big_false hs ht).elim
    | exact (leaf_big_false ht hs).elim
    | (obtain ⟨u, h1, h2⟩ := ex_ex hs ht
       first
         | exact absurd h1.2 h2.2
         | exact absurd h2.2 h1.2
         | exact absurd h2 (not_big_of_leaf h1.1)
         | exact absurd h1 (not_big_of_leaf h2.1))

theorem T3_unique {H1 H2 : SimpleGraph V} {r : V} {s t : S3} (hs : T3 H1 H2 r s)
    (ht : T3 H1 H2 r t) : s = t := by
  cases s <;> cases t <;> simp only [T3] at hs ht
  all_goals first
    | rfl
    | exact (iso_ex_false hs ht).elim
    | exact (iso_ex_false ht hs).elim
    | (obtain ⟨u, h1, h2⟩ := ex_ex hs ht
       first
         | exact absurd h1 h2
         | exact absurd h2 h1)

theorem RS_unique {H : Fin 3 → SimpleGraph V} {r : V} {s t : RootState} (hs : RS H r s)
    (ht : RS H r t) : s = t := by
  obtain ⟨s1, s2, s3⟩ := s
  obtain ⟨t1, t2, t3⟩ := t
  have e1 : s1 = t1 := T1_unique hs.1 ht.1
  have e2 : s2 = t2 := T2_unique hs.2.1 ht.2.1
  have e3 : s3 = t3 := T3_unique hs.2.2 ht.2.2
  rw [e1, e2, e3]

theorem T1_exists (H0 : SimpleGraph V) (r : V) : ∃ s, T1 H0 r s := by
  by_cases h0 : Iso H0 r
  · exact ⟨.zero, h0⟩
  by_cases hC : Big H0 r
  · exact ⟨.C, hC⟩
  obtain ⟨u, hu⟩ := exists_adj_of_not_iso h0
  have hl := leaf_of_not_big hu hC
  by_cases hB : Big H0 u
  · exact ⟨.L2, u, hu, hl, hB⟩
  · exact ⟨.L1, u, hu, hl, leaf_of_not_big hu.symm hB⟩

theorem T2_exists (H0 H1 : SimpleGraph V) (r : V) : ∃ s, T2 H0 H1 r s := by
  by_cases h0 : Iso H1 r
  · exact ⟨.zero, h0⟩
  by_cases hC : Big H1 r
  · exact ⟨.C, hC⟩
  obtain ⟨u, hu⟩ := exists_adj_of_not_iso h0
  have hl := leaf_of_not_big hu hC
  by_cases hB : Big H1 u
  · exact ⟨.L2, u, hu, hl, hB⟩
  · by_cases hi : Iso H0 u
    · exact ⟨.L1F, u, hu, hl, leaf_of_not_big hu.symm hB, hi⟩
    · exact ⟨.L1L, u, hu, hl, leaf_of_not_big hu.symm hB, hi⟩

theorem T3_exists (H1 H2 : SimpleGraph V) (r : V)
    (hm : ∀ a b, H2.Adj r a → H2.Adj r b → a = b) : ∃ s, T3 H1 H2 r s := by
  by_cases h0 : Iso H2 r
  · exact ⟨.zero, h0⟩
  obtain ⟨u, hu⟩ := exists_adj_of_not_iso h0
  have hl : Leaf H2 r u := fun w hw => hm w u hw hu
  by_cases hi : Iso H1 u
  · exact ⟨.MF, u, hu, hl, hi⟩
  · exact ⟨.ML, u, hu, hl, hi⟩

theorem RS_exists {H : Fin 3 → SimpleGraph V} (hg : Good3 H) (r : V) : ∃ s, RS H r s := by
  obtain ⟨s1, h1⟩ := T1_exists (H 0) r
  obtain ⟨s2, h2⟩ := T2_exists (H 0) (H 1) r
  obtain ⟨s3, h3⟩ := T3_exists (H 1) (H 2) r (hg.2.2.2.1 r)
  exact ⟨(s1, s2, s3), h1, h2, h3⟩

theorem T1_zero_iff {H0 : SimpleGraph V} {r : V} {s : S1} (h : T1 H0 r s) :
    s = .zero ↔ Iso H0 r :=
  ⟨fun hs => by subst hs; exact h, fun hi => T1_unique h (show T1 H0 r .zero from hi)⟩

theorem T2_zero_iff {H0 H1 : SimpleGraph V} {r : V} {s : S2} (h : T2 H0 H1 r s) :
    s = .zero ↔ Iso H1 r :=
  ⟨fun hs => by subst hs; exact h, fun hi => T2_unique h (show T2 H0 H1 r .zero from hi)⟩

theorem T3_zero_iff {H1 H2 : SimpleGraph V} {r : V} {s : S3} (h : T3 H1 H2 r s) :
    s = .zero ↔ Iso H2 r :=
  ⟨fun hs => by subst hs; exact h, fun hi => T3_unique h (show T3 H1 H2 r .zero from hi)⟩

/-- A good partition has a valid root state. -/
theorem valid_of_good {H : Fin 3 → SimpleGraph V} (hg : Good3 H) {r : V} {s : RootState}
    (hs : RS H r s) : s.Valid := by
  obtain ⟨s1, s2, s3⟩ := s
  obtain ⟨h1, h2, h3⟩ := hs
  constructor
  · intro e
    simp only at e
    subst e
    obtain ⟨u, hu, -, hb⟩ := h2
    exact (T1_zero_iff h1).mpr (hg.2.2.1 r u hu hb)
  · intro e
    simp only at e
    subst e
    obtain ⟨u, hu, -, hni⟩ := h3
    rcases hg.2.2.2.2 r u hu with h | h
    · exact (T2_zero_iff h2).mpr h
    · exact absurd h hni

/-! ### Centres -/

/-- Every neighbour of `r` has `r` as its only neighbour. -/
def Centre (H : SimpleGraph V) (r : V) : Prop :=
  ∀ w d, H.Adj r w → H.Adj w d → d = r

theorem centre_of_big {H : SimpleGraph V} (h4 : NoP4 H) {r : V} (hb : Big H r) :
    Centre H r := by
  intro w d hw hd
  by_contra hdr
  obtain ⟨a, b, ha, hb', hab⟩ := hb
  by_cases haw : a = w
  · subst haw
    exact h4 b r a d hb'.symm hw hd (Ne.symm hab) (Ne.symm hdr)
  · exact h4 a r w d ha.symm hw hd haw (Ne.symm hdr)

theorem centre_of_leaf {H : SimpleGraph V} {r u : V} (hl : Leaf H r u) (hl' : Leaf H u r) :
    Centre H r := by
  intro w d hw hd
  obtain rfl := hl w hw
  exact hl' d hd

theorem centre_of_iso {H : SimpleGraph V} {r : V} (hi : Iso H r) : Centre H r :=
  fun w _ hw _ => absurd hw (hi w)

theorem not_centre_of_big {H : SimpleGraph V} {r u : V} (hu : H.Adj r u) (hb : Big H u) :
    ¬Centre H r := by
  intro hc
  obtain ⟨a, b, ha, hb', hab⟩ := hb
  exact hab ((hc u a hu ha).trans (hc u b hu hb').symm)

theorem centre_T1 {H0 : SimpleGraph V} (h4 : NoP4 H0) {r : V} {s : S1} (h : T1 H0 r s)
    (hs : s ≠ .L2) : Centre H0 r := by
  cases s
  · exact centre_of_iso h
  · obtain ⟨u, -, hl, hl'⟩ := h
    exact centre_of_leaf hl hl'
  · exact absurd rfl hs
  · exact centre_of_big h4 h

theorem not_centre_T1 {H0 : SimpleGraph V} {r : V} (h : T1 H0 r .L2) : ¬Centre H0 r := by
  obtain ⟨u, hu, -, hb⟩ := h
  exact not_centre_of_big hu hb

theorem centre_T2 {H0 H1 : SimpleGraph V} (h4 : NoP4 H1) {r : V} {s : S2}
    (h : T2 H0 H1 r s) (hs : s ≠ .L2) : Centre H1 r := by
  cases s
  · exact centre_of_iso h
  · obtain ⟨u, -, hl, hl', -⟩ := h
    exact centre_of_leaf hl hl'
  · obtain ⟨u, -, hl, hl', -⟩ := h
    exact centre_of_leaf hl hl'
  · exact absurd rfl hs
  · exact centre_of_big h4 h

theorem not_centre_T2 {H0 H1 : SimpleGraph V} {r : V} (h : T2 H0 H1 r .L2) :
    ¬Centre H1 r := by
  obtain ⟨u, hu, -, hb⟩ := h
  exact not_centre_of_big hu hb

/-! ### Restriction to a vertex set -/

/-- The edges of `H` with both ends in `S`, on the same vertex type. -/
def restr (H : SimpleGraph V) (S : Set V) : SimpleGraph V where
  Adj x y := H.Adj x y ∧ x ∈ S ∧ y ∈ S
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h => H.irrefl h.1⟩

theorem restr_adj {H : SimpleGraph V} {S : Set V} {x y : V} :
    (restr H S).Adj x y ↔ H.Adj x y ∧ x ∈ S ∧ y ∈ S :=
  Iff.rfl

/-- Restriction of a triple. -/
def restr3 (H : Fin 3 → SimpleGraph V) (S : Set V) : Fin 3 → SimpleGraph V :=
  fun i => restr (H i) S

theorem iso_restr {H : SimpleGraph V} {S : Set V} {x : V} (h : Iso H x) : Iso (restr H S) x :=
  fun w hw => h w hw.1

theorem big_of_restr {H : SimpleGraph V} {S : Set V} {x : V} (h : Big (restr H S) x) :
    Big H x := by
  obtain ⟨a, b, ha, hb, hab⟩ := h
  exact ⟨a, b, ha.1, hb.1, hab⟩

theorem noP4_restr {H : SimpleGraph V} (h4 : NoP4 H) (S : Set V) : NoP4 (restr H S) :=
  fun a b c d hab hbc hcd hac hbd => h4 a b c d hab.1 hbc.1 hcd.1 hac hbd

/-- Goodness passes to a restriction. -/
theorem good_restr {H : Fin 3 → SimpleGraph V} (hg : Good3 H) (S : Set V) :
    Good3 (restr3 H S) := by
  obtain ⟨h0, h1, hl, hm, h4⟩ := hg
  refine ⟨noP4_restr h0 S, noP4_restr h1 S, fun x y hxy hy => ?_, fun x a b ha hb =>
    hm x a b ha.1 hb.1, fun u v huv => ?_⟩
  · exact iso_restr (hl x y hxy.1 (big_of_restr hy))
  · rcases h4 u v huv.1 with h | h
    · exact Or.inl (iso_restr h)
    · exact Or.inr (iso_restr h)

/-! ### Copies -/

/-- `φ` maps `K` isomorphically onto the edges of `H`, and every edge of `H` lies in its
image. -/
structure IsCopy (φ : W → V) (K : SimpleGraph W) (H : SimpleGraph V) : Prop where
  inj : Function.Injective φ
  adj : ∀ x y, K.Adj x y ↔ H.Adj (φ x) (φ y)
  rng : ∀ v w, H.Adj v w → ∃ x, φ x = v

namespace IsCopy

variable {φ : W → V} {K : SimpleGraph W} {H : SimpleGraph V}

theorem iso_iff (hc : IsCopy φ K H) {x : W} : Iso K x ↔ Iso H (φ x) := by
  constructor
  · intro hi w hw
    obtain ⟨y, rfl⟩ := hc.rng _ _ hw.symm
    exact hi y ((hc.adj x y).mpr hw)
  · intro hi y hy
    exact hi (φ y) ((hc.adj x y).mp hy)

theorem leaf_iff (hc : IsCopy φ K H) {x y : W} : Leaf K x y ↔ Leaf H (φ x) (φ y) := by
  constructor
  · intro hl w hw
    obtain ⟨z, rfl⟩ := hc.rng _ _ hw.symm
    rw [hl z ((hc.adj x z).mpr hw)]
  · intro hl z hz
    exact hc.inj (hl (φ z) ((hc.adj x z).mp hz))

theorem big_iff (hc : IsCopy φ K H) {x : W} : Big K x ↔ Big H (φ x) := by
  constructor
  · rintro ⟨a, b, ha, hb, hab⟩
    exact ⟨φ a, φ b, (hc.adj x a).mp ha, (hc.adj x b).mp hb, fun h => hab (hc.inj h)⟩
  · rintro ⟨a, b, ha, hb, hab⟩
    obtain ⟨a', rfl⟩ := hc.rng _ _ ha.symm
    obtain ⟨b', rfl⟩ := hc.rng _ _ hb.symm
    exact ⟨a', b', (hc.adj x a').mpr ha, (hc.adj x b').mpr hb, fun h => hab (h ▸ rfl)⟩

theorem ex_iff (hc : IsCopy φ K H) {x : W} {P : W → Prop} {Q : V → Prop}
    (hPQ : ∀ u, P u ↔ Q (φ u)) : (∃ u, K.Adj x u ∧ P u) ↔ ∃ w, H.Adj (φ x) w ∧ Q w := by
  constructor
  · rintro ⟨u, hu, hp⟩
    exact ⟨φ u, (hc.adj x u).mp hu, (hPQ u).mp hp⟩
  · rintro ⟨w, hw, hq⟩
    obtain ⟨u, rfl⟩ := hc.rng _ _ hw.symm
    exact ⟨u, (hc.adj x u).mpr hw, (hPQ u).mpr hq⟩

theorem noP4_iff (hc : IsCopy φ K H) : NoP4 K ↔ NoP4 H := by
  constructor
  · intro h4 a b c d hab hbc hcd hac hbd
    obtain ⟨a', rfl⟩ := hc.rng _ _ hab
    obtain ⟨b', rfl⟩ := hc.rng _ _ hbc
    obtain ⟨c', rfl⟩ := hc.rng _ _ hcd
    obtain ⟨d', rfl⟩ := hc.rng _ _ hcd.symm
    exact h4 a' b' c' d' ((hc.adj _ _).mpr hab) ((hc.adj _ _).mpr hbc) ((hc.adj _ _).mpr hcd)
      (fun h => hac (h ▸ rfl)) (fun h => hbd (h ▸ rfl))
  · intro h4 a b c d hab hbc hcd hac hbd
    exact h4 _ _ _ _ ((hc.adj _ _).mp hab) ((hc.adj _ _).mp hbc) ((hc.adj _ _).mp hcd)
      (fun h => hac (hc.inj h)) (fun h => hbd (hc.inj h))

end IsCopy

section Copy3

variable {φ : W → V} {K : Fin 3 → SimpleGraph W} {H : Fin 3 → SimpleGraph V}

theorem T1_copy (hc : IsCopy φ (K 0) (H 0)) (x : W) (s : S1) :
    T1 (K 0) x s ↔ T1 (H 0) (φ x) s := by
  cases s
  · exact hc.iso_iff
  · exact hc.ex_iff fun u => and_congr hc.leaf_iff hc.leaf_iff
  · exact hc.ex_iff fun u => and_congr hc.leaf_iff hc.big_iff
  · exact hc.big_iff

theorem T2_copy (hc0 : IsCopy φ (K 0) (H 0)) (hc1 : IsCopy φ (K 1) (H 1)) (x : W) (s : S2) :
    T2 (K 0) (K 1) x s ↔ T2 (H 0) (H 1) (φ x) s := by
  cases s
  · exact hc1.iso_iff
  · exact hc1.ex_iff fun u => and_congr hc1.leaf_iff (and_congr hc1.leaf_iff hc0.iso_iff)
  · exact hc1.ex_iff fun u => and_congr hc1.leaf_iff (and_congr hc1.leaf_iff
      (not_congr hc0.iso_iff))
  · exact hc1.ex_iff fun u => and_congr hc1.leaf_iff hc1.big_iff
  · exact hc1.big_iff

theorem T3_copy (hc1 : IsCopy φ (K 1) (H 1)) (hc2 : IsCopy φ (K 2) (H 2)) (x : W) (s : S3) :
    T3 (K 1) (K 2) x s ↔ T3 (H 1) (H 2) (φ x) s := by
  cases s
  · exact hc2.iso_iff
  · exact hc2.ex_iff fun u => and_congr hc2.leaf_iff hc1.iso_iff
  · exact hc2.ex_iff fun u => and_congr hc2.leaf_iff (not_congr hc1.iso_iff)

theorem RS_copy (hc : ∀ i, IsCopy φ (K i) (H i)) (x : W) (s : RootState) :
    RS K x s ↔ RS H (φ x) s :=
  and_congr (T1_copy (hc 0) x s.1)
    (and_congr (T2_copy (hc 0) (hc 1) x s.2.1) (T3_copy (hc 1) (hc 2) x s.2.2))

theorem good_copy (hc : ∀ i, IsCopy φ (K i) (H i)) : Good3 K ↔ Good3 H := by
  constructor
  · rintro ⟨h0, h1, hl, hm, h4⟩
    refine ⟨(hc 0).noP4_iff.mp h0, (hc 1).noP4_iff.mp h1, fun x y hxy hy => ?_,
      fun x a b ha hb => ?_, fun u v huv => ?_⟩
    · obtain ⟨x', rfl⟩ := (hc 1).rng _ _ hxy
      obtain ⟨y', rfl⟩ := (hc 1).rng _ _ hxy.symm
      exact (hc 0).iso_iff.mp (hl x' y' (((hc 1).adj _ _).mpr hxy) ((hc 1).big_iff.mpr hy))
    · obtain ⟨x', rfl⟩ := (hc 2).rng _ _ ha
      obtain ⟨a', rfl⟩ := (hc 2).rng _ _ ha.symm
      obtain ⟨b', rfl⟩ := (hc 2).rng _ _ hb.symm
      rw [hm x' a' b' (((hc 2).adj _ _).mpr ha) (((hc 2).adj _ _).mpr hb)]
    · obtain ⟨u', rfl⟩ := (hc 2).rng _ _ huv
      obtain ⟨v', rfl⟩ := (hc 2).rng _ _ huv.symm
      rcases h4 u' v' (((hc 2).adj _ _).mpr huv) with h | h
      · exact Or.inl ((hc 1).iso_iff.mp h)
      · exact Or.inr ((hc 1).iso_iff.mp h)
  · rintro ⟨h0, h1, hl, hm, h4⟩
    refine ⟨(hc 0).noP4_iff.mpr h0, (hc 1).noP4_iff.mpr h1, fun x y hxy hy => ?_,
      fun x a b ha hb => ?_, fun u v huv => ?_⟩
    · exact (hc 0).iso_iff.mpr (hl _ _ (((hc 1).adj _ _).mp hxy) ((hc 1).big_iff.mp hy))
    · exact (hc 2).inj (hm _ _ _ (((hc 2).adj _ _).mp ha) (((hc 2).adj _ _).mp hb))
    · rcases h4 _ _ (((hc 2).adj _ _).mp huv) with h | h
      · exact Or.inl ((hc 1).iso_iff.mpr h)
      · exact Or.inr ((hc 1).iso_iff.mpr h)

end Copy3

/-- An induced copy of `K` in `G` gives copies of the colour classes, onto the restriction of
`G`'s classes to the image, for any colouring `d` of `K` that agrees with `c` on edges. -/
theorem copy_colour {K : SimpleGraph W} {G : SimpleGraph V} {φ : W → V}
    (hinj : Function.Injective φ) (hadj : ∀ x y, K.Adj x y ↔ G.Adj (φ x) (φ y))
    (d : Sym2 W → Fin 3) (c : Sym2 V → Fin 3) (hd : ∀ x y, K.Adj x y → d s(x, y) = c s(φ x, φ y))
    (i : Fin 3) :
    IsCopy φ (colourClass K d i) (restr (colourClass G c i) (Set.range φ)) := by
  refine ⟨hinj, fun x y => ?_, fun v w h => h.2.1⟩
  rw [colourClass_adj, restr_adj, colourClass_adj]
  constructor
  · rintro ⟨h, hc⟩
    exact ⟨⟨(hadj x y).mp h, (hd x y h) ▸ hc⟩, ⟨x, rfl⟩, ⟨y, rfl⟩⟩
  · rintro ⟨⟨h, hc⟩, -, -⟩
    have h' := (hadj x y).mpr h
    exact ⟨h', (hd x y h').symm ▸ hc⟩

theorem restr_colour (G : SimpleGraph V) (c : Sym2 V → Fin 3) (S : Set V) (i : Fin 3) :
    restr3 (colourClass G c) S i = restr (colourClass G c i) S :=
  rfl

end CFH

end ReadabilityThreeBipartiteNpComplete
