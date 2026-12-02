/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.StatesBase

set_option autoImplicit false

/-! The gluing lemmas behind the automaton, on one vertex type. `Split H A B r`: every edge of
the triple `H` lies inside `A` or inside `B`, and `A ∩ B = {r}`. Then `H` is good iff both
restrictions are good and their root states at `r` merge (`good_merge`, `merge_of_good`), and
the merged state is the root state of `H` (`RS_merge`). A `lift` is the merge of a tree with
one pendant edge `r' - r`; `RS_lift` computes the state at the new root `r'`. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete

namespace CFH

variable {V : Type*}

/-! ### Finite facts of the merge and lift rules -/

theorem m1_none : ∀ a b : S1, merge1 a b = none →
    (a ≠ .zero ∧ b ≠ .zero) ∧ (a = .L2 ∨ b = .L2) := by decide

theorem m1_some : ∀ a b x : S1, merge1 a b = some x →
    (a ≠ .zero → b ≠ .L2) ∧ (b ≠ .zero → a ≠ .L2) ∧ (a = .zero → x = b) ∧
      (b = .zero → x = a) ∧ (a ≠ .zero → b ≠ .zero → x = .C) := by decide

theorem m2_none : ∀ a b : S2, merge2 a b = none →
    (a ≠ .zero ∧ b ≠ .zero) ∧ (a = .L2 ∨ b = .L2 ∨ a = .L1L ∨ b = .L1L) := by decide

theorem m2_some : ∀ a b x : S2, merge2 a b = some x →
    (a ≠ .zero → b ≠ .L2) ∧ (b ≠ .zero → a ≠ .L2) ∧ (a ≠ .zero → b ≠ .L1L) ∧
      (b ≠ .zero → a ≠ .L1L) ∧ (a = .zero → x = b) ∧ (b = .zero → x = a) ∧
      (a ≠ .zero → b ≠ .zero → x = .C) := by decide

theorem m3_none : ∀ a b : S3, merge3 a b = none → a ≠ .zero ∧ b ≠ .zero := by decide

theorem m3_some : ∀ a b x : S3, merge3 a b = some x →
    (a = .zero → x = b) ∧ (b = .zero → x = a) ∧ (a = .zero ∨ b = .zero) := by decide

theorem m2_comm : ∀ a b : S2, merge2 a b = merge2 b a := by decide

theorem mergeState_some {a b x : RootState} (h : mergeState a b = some x) :
    merge1 a.1 b.1 = some x.1 ∧ merge2 a.2.1 b.2.1 = some x.2.1 ∧
      merge3 a.2.2 b.2.2 = some x.2.2 ∧ x.Valid := by
  unfold mergeState at h
  revert h
  cases merge1 a.1 b.1 <;> cases merge2 a.2.1 b.2.1 <;> cases merge3 a.2.2 b.2.2 <;>
    intro h <;> dsimp only at h
  all_goals simp at h
  obtain ⟨hv, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, hv⟩

theorem mergeState_of {a b : RootState} {x1 : S1} {x2 : S2} {x3 : S3}
    (h1 : merge1 a.1 b.1 = some x1) (h2 : merge2 a.2.1 b.2.1 = some x2)
    (h3 : merge3 a.2.2 b.2.2 = some x3) (hv : RootState.Valid (x1, x2, x3)) :
    mergeState a b = some (x1, x2, x3) := by
  unfold mergeState
  rw [h1, h2, h3]
  simp [hv]

/-- The state of a single edge of colour `k` at either end. -/
def edgeSt (k : Fin 3) : RootState :=
  if k = 0 then (.L1, .zero, .zero) else if k = 1 then (.zero, .L1F, .zero)
  else (.zero, .zero, .MF)

/-- The state of the new root of a `lift`, from the new edge's colour `k` and the old state. -/
def liftComp (k : Fin 3) (u : RootState) : RootState :=
  if k = 0 then (if u.1 = .zero then .L1 else .L2, .zero, .zero)
  else if k = 1 then
    (.zero, if u.2.1 = .zero then (if u.1 = .zero then .L1F else .L1L) else .L2, .zero)
  else (.zero, .zero, if u.2.1 = .zero then .MF else .ML)

theorem liftStates_of (k : Fin 3) (u : RootState) (h : (mergeState u (edgeSt k)).isSome) :
    liftComp k u ∈ liftStates u := by
  revert h
  obtain ⟨u1, u2, u3⟩ := u
  fin_cases k <;> cases u1 <;> cases u2 <;> cases u3 <;> decide

theorem liftStates_inv (u : RootState) (hv : u.Valid) :
    ∀ s ∈ liftStates u, ∃ k : Fin 3, (mergeState u (edgeSt k)).isSome ∧ s = liftComp k u := by
  revert hv
  obtain ⟨u1, u2, u3⟩ := u
  cases u1 <;> cases u2 <;> cases u3 <;> decide

theorem fin3_cases (k : Fin 3) : k = 0 ∨ k = 1 ∨ k = 2 := by
  fin_cases k <;> simp

/-! ### Small facts on local states -/

theorem T2_eq_L2 {H0 H1 : SimpleGraph V} (h4 : NoP4 H1) {r y : V} {s : S2}
    (h : T2 H0 H1 r s) (hy : H1.Adj r y) (hb : Big H1 y) : s = .L2 := by
  cases s
  · exact absurd hy (h y)
  · obtain ⟨u, -, hl, hl', -⟩ := h
    obtain rfl := hl y hy
    exact absurd hb (not_big_of_leaf hl')
  · obtain ⟨u, -, hl, hl', -⟩ := h
    obtain rfl := hl y hy
    exact absurd hb (not_big_of_leaf hl')
  · rfl
  · exact absurd (centre_of_big h4 h) (not_centre_of_big hy hb)

theorem T3_match {H1 H2 : SimpleGraph V} {r p q : V} {s : S3} (h : T3 H1 H2 r s)
    (hp : H2.Adj r p) (hq : H2.Adj r q) : p = q := by
  cases s
  · exact absurd hp (h p)
  · obtain ⟨u, -, hl, -⟩ := h
    exact (hl p hp).trans (hl q hq).symm
  · obtain ⟨u, -, hl, -⟩ := h
    exact (hl p hp).trans (hl q hq).symm

theorem T3_cond4 {H0 H1 H2 : SimpleGraph V} {r v : V} {s : RootState} (hv : s.Valid)
    (h2 : T2 H0 H1 r s.2.1) (h3 : T3 H1 H2 r s.2.2) (hrv : H2.Adj r v) :
    Iso H1 r ∨ Iso H1 v := by
  obtain ⟨s1, s2, s3⟩ := s
  cases s3
  · exact absurd hrv (h3 v)
  · obtain ⟨u, -, hl, hi⟩ := h3
    obtain rfl := hl v hrv
    exact Or.inr hi
  · exact Or.inl ((T2_zero_iff h2).mp (hv.2 rfl))

/-! ### Splits -/

/-- Every edge of `H` lies inside `A` or inside `B`, and `A ∩ B = {r}`. -/
structure Split (H : Fin 3 → SimpleGraph V) (A B : Set V) (r : V) : Prop where
  memA : r ∈ A
  memB : r ∈ B
  inter : ∀ v, v ∈ A → v ∈ B → v = r
  edge : ∀ i x y, (H i).Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B)

namespace Split

variable {H : Fin 3 → SimpleGraph V} {A B : Set V} {r : V} (hs : Split H A B r)
include hs

theorem swap : Split H B A r :=
  ⟨hs.memB, hs.memA, fun v hb ha => hs.inter v ha hb, fun i x y h => (hs.edge i x y h).symm⟩

theorem adjA {i : Fin 3} {v w : V} (hv : v ∈ A) (hvr : v ≠ r) :
    (H i).Adj v w ↔ (restr (H i) A).Adj v w := by
  constructor
  · intro h
    rcases hs.edge i v w h with ⟨-, hw⟩ | ⟨hvB, -⟩
    · exact ⟨h, hv, hw⟩
    · exact absurd (hs.inter v hv hvB) hvr
  · exact fun h => h.1

theorem adj_r {i : Fin 3} {w : V} :
    (H i).Adj r w ↔ (restr (H i) A).Adj r w ∨ (restr (H i) B).Adj r w := by
  constructor
  · intro h
    rcases hs.edge i r w h with ⟨ha, hw⟩ | ⟨hb, hw⟩
    · exact Or.inl ⟨h, ha, hw⟩
    · exact Or.inr ⟨h, hb, hw⟩
  · rintro (h | h)
    · exact h.1
    · exact h.1

theorem nbrA {i : Fin 3} {w : V} (h : (restr (H i) A).Adj r w) : w ∈ A ∧ w ∉ B ∧ w ≠ r := by
  have hwr : w ≠ r := by
    rintro rfl
    exact (H i).irrefl h.1
  exact ⟨h.2.2, fun hb => hwr (hs.inter w h.2.2 hb), hwr⟩

theorem isoA {i : Fin 3} {v : V} (hv : v ∈ A) (hvr : v ≠ r) :
    Iso (H i) v ↔ Iso (restr (H i) A) v :=
  forall_congr' fun _ => not_congr (hs.adjA hv hvr)

theorem leafA {i : Fin 3} {v y : V} (hv : v ∈ A) (hvr : v ≠ r) :
    Leaf (H i) v y ↔ Leaf (restr (H i) A) v y :=
  forall_congr' fun _ => imp_congr (hs.adjA hv hvr) Iff.rfl

theorem bigA {i : Fin 3} {v : V} (hv : v ∈ A) (hvr : v ≠ r) :
    Big (H i) v ↔ Big (restr (H i) A) v :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr (hs.adjA hv hvr) (and_congr (hs.adjA hv hvr) Iff.rfl)

theorem big_r {i : Fin 3} (ha : ¬Iso (restr (H i) A) r) (hb : ¬Iso (restr (H i) B) r) :
    Big (H i) r := by
  obtain ⟨a, ha⟩ := exists_adj_of_not_iso ha
  obtain ⟨b, hb⟩ := exists_adj_of_not_iso hb
  refine ⟨a, b, ha.1, hb.1, fun e => (hs.nbrA ha).2.1 ?_⟩
  rw [e]
  exact hb.2.2

theorem adj_r_of_isoA {i : Fin 3} (hi : Iso (restr (H i) A) r) {w : V} :
    (H i).Adj r w ↔ (restr (H i) B).Adj r w := by
  rw [hs.adj_r]
  exact ⟨fun h => h.resolve_left (hi w), Or.inr⟩

theorem iso_r_of_isoA {i : Fin 3} (hi : Iso (restr (H i) A) r) :
    Iso (H i) r ↔ Iso (restr (H i) B) r :=
  forall_congr' fun _ => not_congr (hs.adj_r_of_isoA hi)

theorem leaf_r_of_isoA {i : Fin 3} (hi : Iso (restr (H i) A) r) {u : V} :
    Leaf (H i) r u ↔ Leaf (restr (H i) B) r u :=
  forall_congr' fun _ => imp_congr (hs.adj_r_of_isoA hi) Iff.rfl

theorem big_r_of_isoA {i : Fin 3} (hi : Iso (restr (H i) A) r) :
    Big (H i) r ↔ Big (restr (H i) B) r :=
  exists_congr fun _ => exists_congr fun _ =>
    and_congr (hs.adj_r_of_isoA hi) (and_congr (hs.adj_r_of_isoA hi) Iff.rfl)

/-! #### States of the glued graph -/

theorem T1_of_isoA (hi : Iso (restr (H 0) A) r) {b : S1} (h : T1 (restr (H 0) B) r b) :
    T1 (H 0) r b := by
  cases b
  · exact (hs.iso_r_of_isoA hi).mpr h
  · obtain ⟨u, hu, hl, hl'⟩ := h
    have hu' := hs.swap.nbrA hu
    exact ⟨u, hu.1, (hs.leaf_r_of_isoA hi).mpr hl, (hs.swap.leafA hu'.1 hu'.2.2).mpr hl'⟩
  · obtain ⟨u, hu, hl, hb⟩ := h
    have hu' := hs.swap.nbrA hu
    exact ⟨u, hu.1, (hs.leaf_r_of_isoA hi).mpr hl, (hs.swap.bigA hu'.1 hu'.2.2).mpr hb⟩
  · exact (hs.big_r_of_isoA hi).mpr h

theorem T2_of_isoA (hi : Iso (restr (H 1) A) r) {b : S2}
    (h : T2 (restr (H 0) B) (restr (H 1) B) r b) : T2 (H 0) (H 1) r b := by
  cases b
  · exact (hs.iso_r_of_isoA hi).mpr h
  · obtain ⟨u, hu, hl, hl', hz⟩ := h
    have hu' := hs.swap.nbrA hu
    exact ⟨u, hu.1, (hs.leaf_r_of_isoA hi).mpr hl, (hs.swap.leafA hu'.1 hu'.2.2).mpr hl',
      (hs.swap.isoA hu'.1 hu'.2.2).mpr hz⟩
  · obtain ⟨u, hu, hl, hl', hz⟩ := h
    have hu' := hs.swap.nbrA hu
    exact ⟨u, hu.1, (hs.leaf_r_of_isoA hi).mpr hl, (hs.swap.leafA hu'.1 hu'.2.2).mpr hl',
      fun h' => hz ((hs.swap.isoA hu'.1 hu'.2.2).mp h')⟩
  · obtain ⟨u, hu, hl, hb⟩ := h
    have hu' := hs.swap.nbrA hu
    exact ⟨u, hu.1, (hs.leaf_r_of_isoA hi).mpr hl, (hs.swap.bigA hu'.1 hu'.2.2).mpr hb⟩
  · exact (hs.big_r_of_isoA hi).mpr h

theorem T3_of_isoA (hi : Iso (restr (H 2) A) r) {b : S3}
    (h : T3 (restr (H 1) B) (restr (H 2) B) r b) : T3 (H 1) (H 2) r b := by
  cases b
  · exact (hs.iso_r_of_isoA hi).mpr h
  · obtain ⟨u, hu, hl, hz⟩ := h
    have hu' := hs.swap.nbrA hu
    exact ⟨u, hu.1, (hs.leaf_r_of_isoA hi).mpr hl, (hs.swap.isoA hu'.1 hu'.2.2).mpr hz⟩
  · obtain ⟨u, hu, hl, hz⟩ := h
    have hu' := hs.swap.nbrA hu
    exact ⟨u, hu.1, (hs.leaf_r_of_isoA hi).mpr hl,
      fun h' => hz ((hs.swap.isoA hu'.1 hu'.2.2).mp h')⟩

theorem T1_merge {a b x : S1} (ha : T1 (restr (H 0) A) r a) (hb : T1 (restr (H 0) B) r b)
    (hm : merge1 a b = some x) : T1 (H 0) r x := by
  obtain ⟨-, -, hza, hzb, hnz⟩ := m1_some a b x hm
  by_cases hA0 : a = .zero
  · rw [hza hA0]
    exact hs.T1_of_isoA ((T1_zero_iff ha).mp hA0) hb
  by_cases hB0 : b = .zero
  · rw [hzb hB0]
    exact hs.swap.T1_of_isoA ((T1_zero_iff hb).mp hB0) ha
  rw [hnz hA0 hB0]
  exact hs.big_r (fun h => hA0 ((T1_zero_iff ha).mpr h)) (fun h => hB0 ((T1_zero_iff hb).mpr h))

theorem T2_merge {a b x : S2} (ha : T2 (restr (H 0) A) (restr (H 1) A) r a)
    (hb : T2 (restr (H 0) B) (restr (H 1) B) r b) (hm : merge2 a b = some x) :
    T2 (H 0) (H 1) r x := by
  obtain ⟨-, -, -, -, hza, hzb, hnz⟩ := m2_some a b x hm
  by_cases hA0 : a = .zero
  · rw [hza hA0]
    exact hs.T2_of_isoA ((T2_zero_iff ha).mp hA0) hb
  by_cases hB0 : b = .zero
  · rw [hzb hB0]
    exact hs.swap.T2_of_isoA ((T2_zero_iff hb).mp hB0) ha
  rw [hnz hA0 hB0]
  exact hs.big_r (fun h => hA0 ((T2_zero_iff ha).mpr h)) (fun h => hB0 ((T2_zero_iff hb).mpr h))

theorem T3_merge {a b x : S3} (ha : T3 (restr (H 1) A) (restr (H 2) A) r a)
    (hb : T3 (restr (H 1) B) (restr (H 2) B) r b) (hm : merge3 a b = some x) :
    T3 (H 1) (H 2) r x := by
  obtain ⟨hza, hzb, hz⟩ := m3_some a b x hm
  rcases hz with hA0 | hB0
  · rw [hza hA0]
    exact hs.T3_of_isoA ((T3_zero_iff ha).mp hA0) hb
  · rw [hzb hB0]
    exact hs.swap.T3_of_isoA ((T3_zero_iff hb).mp hB0) ha

/-- The merged state is the root state of the glued graph. -/
theorem RS_merge {a b x : RootState} (ha : RS (restr3 H A) r a) (hb : RS (restr3 H B) r b)
    (hm : mergeState a b = some x) : RS H r x := by
  obtain ⟨h1, h2, h3, -⟩ := mergeState_some hm
  exact ⟨hs.T1_merge ha.1 hb.1 h1, hs.T2_merge ha.2.1 hb.2.1 h2, hs.T3_merge ha.2.2 hb.2.2 h3⟩

/-! #### Goodness of the glued graph -/

theorem noP4_mid {i : Fin 3} (hA4 : NoP4 (restr (H i) A))
    (hc : ¬Iso (restr (H i) B) r → Centre (restr (H i) A) r)
    {p q s t : V} (hpq : (H i).Adj p q) (hqs : (H i).Adj q s) (hst : (H i).Adj s t)
    (hps : p ≠ s) (hqt : q ≠ t) (hq : q ∈ A) (hsA : s ∈ A) : False := by
  by_cases hqr : q = r
  · subst hqr
    have hsr : s ≠ q := by
      rintro rfl
      exact (H i).irrefl hqs
    have hst' := (hs.adjA hsA hsr).mp hst
    have hqs' : (restr (H i) A).Adj q s := ⟨hqs, hq, hsA⟩
    rcases hs.adj_r.mp hpq.symm with h | h
    · exact hA4 p q s t h.symm hqs' hst' hps hqt
    · exact hqt (hc (not_iso_of_adj h) s t hqs' hst').symm
  · have hpq' := ((hs.adjA hq hqr).mp hpq.symm).symm
    by_cases hsr : s = r
    · subst hsr
      have hqs' : (restr (H i) A).Adj q s := ⟨hqs, hq, hsA⟩
      rcases hs.adj_r.mp hst with h | h
      · exact hA4 p q s t hpq' hqs' h hps hqt
      · exact hps (hc (not_iso_of_adj h) q p hqs'.symm hpq'.symm)
    · exact hA4 p q s t hpq' ⟨hqs, hq, hsA⟩ ((hs.adjA hsA hsr).mp hst) hps hqt

theorem noP4_merge {i : Fin 3} (hA4 : NoP4 (restr (H i) A)) (hB4 : NoP4 (restr (H i) B))
    (hcA : ¬Iso (restr (H i) B) r → Centre (restr (H i) A) r)
    (hcB : ¬Iso (restr (H i) A) r → Centre (restr (H i) B) r) : NoP4 (H i) := by
  intro p q s t hpq hqs hst hps hqt
  rcases hs.edge i q s hqs with ⟨hq, hsA⟩ | ⟨hq, hsB⟩
  · exact hs.noP4_mid hA4 hcA hpq hqs hst hps hqt hq hsA
  · exact hs.swap.noP4_mid hB4 hcB hpq hqs hst hps hqt hq hsB

theorem leaf_mid (hgA : Good3 (restr3 H A)) {a b x2 : S2}
    (ha : T2 (restr (H 0) A) (restr (H 1) A) r a)
    (hb : T2 (restr (H 0) B) (restr (H 1) B) r b) (hm : merge2 a b = some x2)
    {x y : V} (hxy : (H 1).Adj x y) (hy : Big (H 1) y) (hx : x ∈ A) (hyA : y ∈ A)
    (hxr : x ≠ r) : Iso (H 0) x := by
  rw [hs.isoA hx hxr]
  have hxy' : (restr (H 1) A).Adj x y := ⟨hxy, hx, hyA⟩
  by_cases hyr : y = r
  · subst hyr
    by_cases hbA : Big (restr (H 1) A) y
    · exact hgA.2.2.1 x y hxy' hbA
    · have hl := leaf_of_not_big hxy'.symm hbA
      have hnB : ¬Iso (restr (H 1) B) y := fun hi => hbA ((hs.swap.big_r_of_isoA hi).mp hy)
      have hb0 : b ≠ .zero := fun e => hnB ((T2_zero_iff hb).mp e)
      obtain ⟨-, hnL2, -, hnL1L, -⟩ := m2_some a b x2 hm
      cases a
      · exact absurd hxy'.symm (ha x)
      · obtain ⟨u, hu, -, -, hiso⟩ := ha
        obtain rfl := hl u hu
        exact hiso
      · exact absurd rfl (hnL1L hb0)
      · exact absurd rfl (hnL2 hb0)
      · exact absurd ha hbA
  · exact hgA.2.2.1 x y hxy' ((hs.bigA hyA hyr).mp hy)

/-- Gluing two good partitions whose root states merge gives a good partition. -/
theorem good_merge (hgA : Good3 (restr3 H A)) (hgB : Good3 (restr3 H B)) {a b x : RootState}
    (ha : RS (restr3 H A) r a) (hb : RS (restr3 H B) r b) (hm : mergeState a b = some x) :
    Good3 H := by
  obtain ⟨h1, h2, -, hv⟩ := mergeState_some hm
  have hx := hs.RS_merge ha hb hm
  obtain ⟨hn1A, hn1B, -, -, -⟩ := m1_some a.1 b.1 x.1 h1
  obtain ⟨hn2A, hn2B, -, -, -⟩ := m2_some a.2.1 b.2.1 x.2.1 h2
  have h40 : NoP4 (H 0) := hs.noP4_merge hgA.1 hgB.1
    (fun h => centre_T1 hgA.1 ha.1 (hn1B fun e => h ((T1_zero_iff hb.1).mp e)))
    (fun h => centre_T1 hgB.1 hb.1 (hn1A fun e => h ((T1_zero_iff ha.1).mp e)))
  have h41 : NoP4 (H 1) := hs.noP4_merge hgA.2.1 hgB.2.1
    (fun h => centre_T2 hgA.2.1 ha.2.1 (hn2B fun e => h ((T2_zero_iff hb.2.1).mp e)))
    (fun h => centre_T2 hgB.2.1 hb.2.1 (hn2A fun e => h ((T2_zero_iff ha.2.1).mp e)))
  refine ⟨h40, h41, fun x' y hxy hy => ?_, fun v p q hp hq => ?_, fun u v huv => ?_⟩
  · by_cases hxr : x' = r
    · subst hxr
      have e := T2_eq_L2 h41 hx.2.1 hxy hy
      exact (T1_zero_iff hx.1).mp (hv.1 e)
    · rcases hs.edge 1 x' y hxy with ⟨hxA, hyA⟩ | ⟨hxB, hyB⟩
      · exact hs.leaf_mid hgA ha.2.1 hb.2.1 h2 hxy hy hxA hyA hxr
      · exact hs.swap.leaf_mid hgB hb.2.1 ha.2.1 ((m2_comm _ _).symm.trans h2) hxy hy hxB hyB
          hxr
  · by_cases hvr : v = r
    · subst hvr
      exact T3_match hx.2.2 hp hq
    · rcases hs.edge 2 v p hp with ⟨hvA, -⟩ | ⟨hvB, -⟩
      · exact hgA.2.2.2.1 v p q ((hs.adjA hvA hvr).mp hp) ((hs.adjA hvA hvr).mp hq)
      · exact hgB.2.2.2.1 v p q ((hs.swap.adjA hvB hvr).mp hp) ((hs.swap.adjA hvB hvr).mp hq)
  · by_cases hur : u = r
    · subst hur
      exact T3_cond4 hv hx.2.1 hx.2.2 huv
    by_cases hvr : v = r
    · subst hvr
      exact (T3_cond4 hv hx.2.1 hx.2.2 huv.symm).symm
    rcases hs.edge 2 u v huv with ⟨huA, hvA⟩ | ⟨huB, hvB⟩
    · rcases hgA.2.2.2.2 u v ⟨huv, huA, hvA⟩ with h | h
      · exact Or.inl ((hs.isoA huA hur).mpr h)
      · exact Or.inr ((hs.isoA hvA hvr).mpr h)
    · rcases hgB.2.2.2.2 u v ⟨huv, huB, hvB⟩ with h | h
      · exact Or.inl ((hs.swap.isoA huB hur).mpr h)
      · exact Or.inr ((hs.swap.isoA hvB hvr).mpr h)

theorem centreA_of {i : Fin 3} (h4 : NoP4 (H i)) (hnb : ¬Iso (restr (H i) B) r) :
    Centre (restr (H i) A) r := by
  intro w d hw hd
  by_contra hdr
  obtain ⟨p, hp⟩ := exists_adj_of_not_iso hnb
  have hp' := hs.swap.nbrA hp
  exact h4 p r w d hp.1.symm hw.1 hd.1 (fun e => hp'.2.1 (e ▸ hw.2.2)) (Ne.symm hdr)

/-- A good partition of the glued graph restricts to root states that merge. -/
theorem merge_of_good (hg : Good3 H) {a b : RootState} (ha : RS (restr3 H A) r a)
    (hb : RS (restr3 H B) r b) : ∃ x, mergeState a b = some x ∧ RS H r x := by
  have hgA := good_restr hg A
  have hgB := good_restr hg B
  obtain ⟨x1, h1⟩ : ∃ x1, merge1 a.1 b.1 = some x1 := by
    cases e : merge1 a.1 b.1 with
    | some x1 => exact ⟨x1, rfl⟩
    | none =>
      obtain ⟨⟨ha0, hb0⟩, hL⟩ := m1_none _ _ e
      rcases hL with hL | hL
      · have hc := hs.centreA_of hg.1 fun h => hb0 ((T1_zero_iff hb.1).mpr h)
        exact absurd hc (not_centre_T1 (hL ▸ ha.1))
      · have hc := hs.swap.centreA_of hg.1 fun h => ha0 ((T1_zero_iff ha.1).mpr h)
        exact absurd hc (not_centre_T1 (hL ▸ hb.1))
  obtain ⟨x2, h2⟩ : ∃ x2, merge2 a.2.1 b.2.1 = some x2 := by
    cases e : merge2 a.2.1 b.2.1 with
    | some x2 => exact ⟨x2, rfl⟩
    | none =>
      obtain ⟨⟨ha0, hb0⟩, hL⟩ := m2_none _ _ e
      have hnA : ¬Iso (restr (H 1) A) r := fun h => ha0 ((T2_zero_iff ha.2.1).mpr h)
      have hnB : ¬Iso (restr (H 1) B) r := fun h => hb0 ((T2_zero_iff hb.2.1).mpr h)
      rcases hL with hL | hL | hL | hL
      · exact absurd (hs.centreA_of hg.2.1 hnB) (not_centre_T2 (hL ▸ ha.2.1))
      · exact absurd (hs.swap.centreA_of hg.2.1 hnA) (not_centre_T2 (hL ▸ hb.2.1))
      · have h' := ha.2.1
        rw [hL] at h'
        obtain ⟨u, hu, -, -, hni⟩ := h'
        obtain ⟨p, hp⟩ := exists_adj_of_not_iso hnB
        have hbig : Big (H 1) r :=
          ⟨u, p, hu.1, hp.1, fun e => (hs.nbrA hu).2.1 (e ▸ hp.2.2)⟩
        exact (hni (iso_restr (hg.2.2.1 u r hu.1.symm hbig))).elim
      · have h' := hb.2.1
        rw [hL] at h'
        obtain ⟨u, hu, -, -, hni⟩ := h'
        obtain ⟨p, hp⟩ := exists_adj_of_not_iso hnA
        have hbig : Big (H 1) r :=
          ⟨u, p, hu.1, hp.1, fun e => (hs.swap.nbrA hu).2.1 (e ▸ hp.2.2)⟩
        exact (hni (iso_restr (hg.2.2.1 u r hu.1.symm hbig))).elim
  obtain ⟨x3, h3⟩ : ∃ x3, merge3 a.2.2 b.2.2 = some x3 := by
    cases e : merge3 a.2.2 b.2.2 with
    | some x3 => exact ⟨x3, rfl⟩
    | none =>
      obtain ⟨ha0, hb0⟩ := m3_none _ _ e
      obtain ⟨u, hu⟩ := exists_adj_of_not_iso fun h => ha0 ((T3_zero_iff ha.2.2).mpr h)
      obtain ⟨p, hp⟩ := exists_adj_of_not_iso fun h => hb0 ((T3_zero_iff hb.2.2).mpr h)
      have := hg.2.2.2.1 r u p hu.1 hp.1
      subst this
      exact ((hs.nbrA hu).2.1 hp.2.2).elim
  have hx : RS H r (x1, x2, x3) :=
    ⟨hs.T1_merge ha.1 hb.1 h1, hs.T2_merge ha.2.1 hb.2.1 h2, hs.T3_merge ha.2.2 hb.2.2 h3⟩
  exact ⟨(x1, x2, x3), mergeState_of h1 h2 h3 (valid_of_good hg hx), hx⟩

end Split

/-! ### One pendant edge -/

section Lift

variable {G : SimpleGraph V} {c : Sym2 V → Fin 3} {A : Set V} {r r' : V}

theorem edge_adj (hadj : G.Adj r' r) {i : Fin 3} {x y : V} :
    (restr (colourClass G c i) {r', r}).Adj x y ↔
      ((x = r' ∧ y = r) ∨ (x = r ∧ y = r')) ∧ c s(r', r) = i := by
  rw [restr_adj, colourClass_adj]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨h, hc⟩, hx, hy⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact absurd h (G.irrefl)
    · exact ⟨Or.inl ⟨rfl, rfl⟩, hc⟩
    · exact ⟨Or.inr ⟨rfl, rfl⟩, by rw [Sym2.eq_swap]; exact hc⟩
    · exact absurd h (G.irrefl)
  · rintro ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, hc⟩
    · exact ⟨⟨hadj, hc⟩, Or.inl rfl, Or.inr rfl⟩
    · exact ⟨⟨hadj.symm, by rw [Sym2.eq_swap]; exact hc⟩, Or.inr rfl, Or.inl rfl⟩

/-- A single edge is good. -/
theorem good_edge (hne : r' ≠ r) (hadj : G.Adj r' r) :
    Good3 (restr3 (colourClass G c) {r', r}) := by
  have two : ∀ i : Fin 3, ∀ v a b, (restr (colourClass G c i) {r', r}).Adj v a →
      (restr (colourClass G c i) {r', r}).Adj v b → a = b := by
    intro i v a b ha hb
    rw [edge_adj hadj] at ha hb
    rcases ha.1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases hb.1 with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
    all_goals first | rfl | exact absurd h1 hne | exact absurd h1 (Ne.symm hne)
  have nobig : ∀ i : Fin 3, ∀ v, ¬Big (restr (colourClass G c i) {r', r}) v := by
    rintro i v ⟨a, b, ha, hb, hab⟩
    exact hab (two i v a b ha hb)
  refine ⟨fun a b c' d hab hbc hcd hac hbd => hac (two 0 b a c' hab.symm hbc),
    fun a b c' d hab hbc hcd hac hbd => hac (two 1 b a c' hab.symm hbc),
    fun x y _ hy => absurd hy (nobig 1 y), fun v a b ha hb => two 2 v a b ha hb,
    fun u v huv => Or.inl fun w hw => ?_⟩
  have h2 := ((edge_adj hadj).mp huv).2
  have h1 := ((edge_adj hadj).mp hw).2
  rw [h2] at h1
  exact absurd h1 (by decide)

theorem edge_iso (hadj : G.Adj r' r) {i : Fin 3} (hk : c s(r', r) ≠ i) (v : V) :
    Iso (restr (colourClass G c i) {r', r}) v := fun _ hw => hk ((edge_adj hadj).mp hw).2

/-- The state of the edge at `r`. -/
theorem RS_edge (hne : r' ≠ r) (hadj : G.Adj r' r) :
    RS (restr3 (colourClass G c) {r', r}) r (edgeSt (c s(r', r))) := by
  have hadj' : ∀ i, c s(r', r) = i → (restr (colourClass G c i) {r', r}).Adj r r' :=
    fun i hk => (edge_adj hadj).mpr ⟨Or.inr ⟨rfl, rfl⟩, hk⟩
  have hleaf : ∀ i : Fin 3, Leaf (restr (colourClass G c i) {r', r}) r r' := by
    intro i w hw
    rcases ((edge_adj hadj).mp hw).1 with ⟨rfl, -⟩ | ⟨-, rfl⟩
    · exact absurd rfl hne
    · rfl
  have hleaf' : ∀ i : Fin 3, Leaf (restr (colourClass G c i) {r', r}) r' r := by
    intro i w hw
    rcases ((edge_adj hadj).mp hw).1 with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · rfl
    · exact absurd rfl hne
  rcases fin3_cases (c s(r', r)) with hk | hk | hk
  · rw [hk, show edgeSt 0 = (.L1, .zero, .zero) by decide]
    exact ⟨⟨r', hadj' 0 hk, hleaf 0, hleaf' 0⟩, edge_iso hadj (by rw [hk]; decide) r,
      edge_iso hadj (by rw [hk]; decide) r⟩
  · rw [hk, show edgeSt 1 = (.zero, .L1F, .zero) by decide]
    exact ⟨edge_iso hadj (by rw [hk]; decide) r, ⟨r', hadj' 1 hk, hleaf 1, hleaf' 1,
      edge_iso hadj (by rw [hk]; decide) r'⟩, edge_iso hadj (by rw [hk]; decide) r⟩
  · rw [hk, show edgeSt 2 = (.zero, .zero, .MF) by decide]
    exact ⟨edge_iso hadj (by rw [hk]; decide) r, edge_iso hadj (by rw [hk]; decide) r,
      ⟨r', hadj' 2 hk, hleaf 2, edge_iso hadj (by rw [hk]; decide) r'⟩⟩

section Pendant

variable (hs : Split (colourClass G c) A {r', r} r) (hne : r' ≠ r) (hadj : G.Adj r' r)
include hs hne hadj

omit hadj in
theorem notMem_A : r' ∉ A := fun h => hne (hs.inter r' h (Set.mem_insert r' _))

theorem adj_new {i : Fin 3} {w : V} :
    (colourClass G c i).Adj r' w ↔ w = r ∧ c s(r', r) = i := by
  rw [hs.swap.adjA (Set.mem_insert r' _) hne, edge_adj hadj]
  constructor
  · rintro ⟨⟨-, rfl⟩ | ⟨h, -⟩, hk⟩
    · exact ⟨rfl, hk⟩
    · exact absurd h hne
  · rintro ⟨rfl, hk⟩
    exact ⟨Or.inl ⟨rfl, rfl⟩, hk⟩

theorem adj_old {i : Fin 3} {w : V} :
    (colourClass G c i).Adj r w ↔
      (restr (colourClass G c i) A).Adj r w ∨ (w = r' ∧ c s(r', r) = i) := by
  rw [hs.adj_r, edge_adj hadj]
  constructor
  · rintro (h | ⟨⟨h, -⟩ | ⟨-, rfl⟩, hk⟩)
    · exact Or.inl h
    · exact absurd h.symm hne
    · exact Or.inr ⟨rfl, hk⟩
  · rintro (h | ⟨rfl, hk⟩)
    · exact Or.inl h
    · exact Or.inr ⟨Or.inr ⟨rfl, rfl⟩, hk⟩

theorem iso_old {i : Fin 3} :
    Iso (colourClass G c i) r ↔ Iso (restr (colourClass G c i) A) r ∧ c s(r', r) ≠ i := by
  constructor
  · intro h
    exact ⟨iso_restr h, fun hk => h r' ((adj_old hs hne hadj).mpr (Or.inr ⟨rfl, hk⟩))⟩
  · rintro ⟨hi, hk⟩ w hw
    rcases (adj_old hs hne hadj).mp hw with h | h
    · exact hi w h
    · exact hk h.2

theorem leaf_new {i : Fin 3} : Leaf (colourClass G c i) r' r :=
  fun _ hw => ((adj_new hs hne hadj).mp hw).1

theorem leaf_old {i : Fin 3} (hi : Iso (restr (colourClass G c i) A) r) :
    Leaf (colourClass G c i) r r' := fun w hw =>
  ((adj_old hs hne hadj).mp hw).elim (fun h => absurd h (hi w)) fun h => h.1

theorem big_old {i : Fin 3} (hk : c s(r', r) = i) (hni : ¬Iso (restr (colourClass G c i) A) r) :
    Big (colourClass G c i) r := by
  obtain ⟨w, hw⟩ := exists_adj_of_not_iso hni
  refine ⟨r', w, (adj_old hs hne hadj).mpr (Or.inr ⟨rfl, hk⟩), hw.1, fun e => ?_⟩
  apply notMem_A hs hne
  rw [e]
  exact hw.2.2

/-- The state at the new root of a pendant edge. -/
theorem RS_lift {u : RootState} (hu : RS (restr3 (colourClass G c) A) r u) :
    RS (colourClass G c) r' (liftComp (c s(r', r)) u) := by
  have anew : ∀ i, c s(r', r) = i → (colourClass G c i).Adj r' r :=
    fun i hk => (adj_new hs hne hadj).mpr ⟨rfl, hk⟩
  have inew : ∀ i, c s(r', r) ≠ i → Iso (colourClass G c i) r' :=
    fun i hk w hw => hk ((adj_new hs hne hadj).mp hw).2
  have hA0 : u.1 = .zero ↔ Iso (restr (colourClass G c 0) A) r := T1_zero_iff hu.1
  have hA1 : u.2.1 = .zero ↔ Iso (restr (colourClass G c 1) A) r := T2_zero_iff hu.2.1
  rcases fin3_cases (c s(r', r)) with hk | hk | hk
  · rw [hk, show liftComp 0 u = (if u.1 = .zero then .L1 else .L2, .zero, .zero) by
      simp [liftComp]]
    refine ⟨?_, inew 1 (by rw [hk]; decide), inew 2 (by rw [hk]; decide)⟩
    show T1 _ r' (if u.1 = .zero then .L1 else .L2)
    split_ifs with h1
    · exact ⟨r, anew 0 hk, leaf_new hs hne hadj, leaf_old hs hne hadj (hA0.mp h1)⟩
    · exact ⟨r, anew 0 hk, leaf_new hs hne hadj,
        big_old hs hne hadj hk fun h => h1 (hA0.mpr h)⟩
  · rw [hk, show liftComp 1 u = (.zero, if u.2.1 = .zero then (if u.1 = .zero then .L1F
      else .L1L) else .L2, .zero) by simp [liftComp]]
    refine ⟨inew 0 (by rw [hk]; decide), ?_, inew 2 (by rw [hk]; decide)⟩
    show T2 _ _ r' (if u.2.1 = .zero then (if u.1 = .zero then .L1F else .L1L) else .L2)
    have i0 : Iso (colourClass G c 0) r ↔ u.1 = .zero := by
      rw [iso_old hs hne hadj, hA0, hk]
      exact ⟨fun h => h.1, fun h => ⟨h, by decide⟩⟩
    split_ifs with h2 h1
    · exact ⟨r, anew 1 hk, leaf_new hs hne hadj, leaf_old hs hne hadj (hA1.mp h2), i0.mpr h1⟩
    · exact ⟨r, anew 1 hk, leaf_new hs hne hadj, leaf_old hs hne hadj (hA1.mp h2),
        fun h => h1 (i0.mp h)⟩
    · exact ⟨r, anew 1 hk, leaf_new hs hne hadj,
        big_old hs hne hadj hk fun h => h2 (hA1.mpr h)⟩
  · rw [hk, show liftComp 2 u = (.zero, .zero, if u.2.1 = .zero then .MF else .ML) by
      simp [liftComp]]
    refine ⟨inew 0 (by rw [hk]; decide), inew 1 (by rw [hk]; decide), ?_⟩
    show T3 _ _ r' (if u.2.1 = .zero then .MF else .ML)
    have i1 : Iso (colourClass G c 1) r ↔ u.2.1 = .zero := by
      rw [iso_old hs hne hadj, hA1, hk]
      exact ⟨fun h => h.1, fun h => ⟨h, by decide⟩⟩
    split_ifs with h2
    · exact ⟨r, anew 2 hk, leaf_new hs hne hadj, i1.mpr h2⟩
    · exact ⟨r, anew 2 hk, leaf_new hs hne hadj, fun h => h2 (i1.mp h)⟩

end Pendant

end Lift

end CFH

end ReadabilityThreeBipartiteNpComplete
