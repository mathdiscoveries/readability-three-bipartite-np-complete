/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Theorem1
public import ReadabilityThreeBipartiteNpComplete.Padding

set_option autoImplicit false

/-! Theorem 1 (⇒) and Theorem 1. From a labeling by strings of length exactly 3 (padding),
write the string of `x` as a triple `t x`. The overlap of `u ∈ V_s` onto `v ∈ V_p` of length 1,
2 or 3 is equality of the keys `key1`, `key2` or `t` (for `u` the last symbol and the last two,
for `v` the first symbol and the first two). An edge gets colour 2 if `t` agrees, else 1 if `key2`
agrees, else 0 (the longest overlap). The endpoints of each edge have equal keys for the overlap
length assigned to that edge, so two edges `a - b`, `c - d` of one class with `b - c` in it give
`a - d` in `G`, and `C₄`-freeness rules out
`P₄`s; twin-freeness makes `E₃` a matching; the leaf rule and condition (4) are the source's two
4-cycles. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete

namespace CFH

variable {V : Type*}

section Nec

variable {G : SimpleGraph V} {side : V → Bool} {t : V → ℕ × ℕ × ℕ}

/-- The overlap key of length 1. -/
def key1 (side : V → Bool) (t : V → ℕ × ℕ × ℕ) (x : V) : ℕ :=
  if side x = false then (t x).2.2 else (t x).1

/-- The overlap key of length 2. -/
def key2 (side : V → Bool) (t : V → ℕ × ℕ × ℕ) (x : V) : ℕ × ℕ :=
  if side x = false then ((t x).2.1, (t x).2.2) else ((t x).1, (t x).2.1)

/-- The colour of an edge: its longest overlap. -/
def colf (side : V → Bool) (t : V → ℕ × ℕ × ℕ) (x y : V) : Fin 3 :=
  if t x = t y then 2 else if key2 side t x = key2 side t y then 1 else 0

theorem colf_comm (side : V → Bool) (t : V → ℕ × ℕ × ℕ) (x y : V) :
    colf side t x y = colf side t y x := by
  unfold colf
  simp only [@eq_comm _ (t x), @eq_comm _ (key2 side t x)]

/-- The partition by longest overlap. -/
def necCol (side : V → Bool) (t : V → ℕ × ℕ × ℕ) : Sym2 V → Fin 3 :=
  Sym2.lift ⟨colf side t, colf_comm side t⟩

/-- `t` is a labeling by triples. -/
def IsTriLab (G : SimpleGraph V) (side : V → Bool) (t : V → ℕ × ℕ × ℕ) : Prop :=
  ∀ u v, side u = false → side v = true → (G.Adj u v ↔ (t u).2.2 = (t v).1 ∨
    ((t u).2.1 = (t v).1 ∧ (t u).2.2 = (t v).2.1) ∨
    ((t u).1 = (t v).1 ∧ (t u).2.1 = (t v).2.1 ∧ (t u).2.2 = (t v).2.2))

theorem key_iff (HT : IsTriLab G side t) {x y : V} (hs : side x ≠ side y) :
    G.Adj x y ↔ key1 side t x = key1 side t y ∨ key2 side t x = key2 side t y ∨ t x = t y := by
  cases hx : side x
  · have hy : side y = true := by
      rw [hx] at hs
      exact bool_ne hs
    rw [HT x y hx hy]
    simp [key1, key2, hx, hy, Prod.ext_iff]
  · have hy : side y = false := by
      rw [hx] at hs
      exact bool_ne hs
    rw [G.adj_comm, HT y x hy hx]
    simp only [key1, key2, hx, hy, Prod.ext_iff, Bool.true_eq_false, ite_false, ite_true]
    constructor
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, h3.symm⟩)
    · rintro (h | ⟨h1, h2⟩ | ⟨h1, h2, h3⟩)
      · exact Or.inl h.symm
      · exact Or.inr (Or.inl ⟨h1.symm, h2.symm⟩)
      · exact Or.inr (Or.inr ⟨h1.symm, h2.symm, h3.symm⟩)

theorem necCol_adj {i : Fin 3} {x y : V} :
    (colourClass G (necCol side t) i).Adj x y ↔ G.Adj x y ∧ colf side t x y = i := by
  rw [colourClass_adj]
  rfl

theorem e3_key {x y : V} (h : (colourClass G (necCol side t) 2).Adj x y) : t x = t y := by
  obtain ⟨-, h⟩ := necCol_adj.mp h
  unfold colf at h
  split_ifs at h with h1 h2
  · exact h1
  · exact absurd h (by decide)
  · exact absurd h (by decide)

theorem e2_key {x y : V} (h : (colourClass G (necCol side t) 1).Adj x y) :
    t x ≠ t y ∧ key2 side t x = key2 side t y := by
  obtain ⟨-, h⟩ := necCol_adj.mp h
  unfold colf at h
  split_ifs at h with h1 h2
  · exact absurd h (by decide)
  · exact ⟨h1, h2⟩
  · exact absurd h (by decide)

theorem e1_key (hb : IsBip G side) (HT : IsTriLab G side t) {x y : V}
    (h : (colourClass G (necCol side t) 0).Adj x y) : key1 side t x = key1 side t y := by
  obtain ⟨hG, h⟩ := necCol_adj.mp h
  unfold colf at h
  split_ifs at h with h1 h2
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rcases (key_iff HT (side_ne hb hG)).mp hG with k | k | k
    · exact k
    · exact absurd k h2
    · exact absurd k h1

theorem key1_of_key2 {x y : V} (hs : side x = side y) (h : key2 side t x = key2 side t y) :
    key1 side t x = key1 side t y := by
  unfold key1
  unfold key2 at h
  rw [← hs] at h ⊢
  cases hx : side x <;> simp only [hx, ite_true, Bool.true_eq_false, ite_false, Prod.mk.injEq] at h ⊢
  · exact h.2
  · exact h.1

/-- An edge class on which a key is constant has no `P₄`, on a `C₄`-free graph. -/
theorem noP4_of_key {α : Type*} (hb : IsBip G side) (h4 : C4Free G) {H : SimpleGraph V}
    (hle : ∀ x y, H.Adj x y → G.Adj x y) (K : V → α) (hK : ∀ x y, H.Adj x y → K x = K y)
    (hKG : ∀ x y, side x ≠ side y → K x = K y → G.Adj x y) : NoP4 H := by
  intro a b c d hab hbc hcd hac hbd
  have s1 := bool_ne (side_ne hb (hle _ _ hab))
  have s2 := bool_ne (side_ne hb (hle _ _ hbc))
  have s3 := bool_ne (side_ne hb (hle _ _ hcd))
  rw [s1, Bool.not_not] at s2
  rw [s2] at s3
  have hda : G.Adj d a := (hKG a d (by rw [s3]; cases side a <;> decide)
    (((hK _ _ hab).trans (hK _ _ hbc)).trans (hK _ _ hcd))).symm
  exact not_c4Free (hle _ _ hab) (hle _ _ hbc) (hle _ _ hcd) hda hac hbd h4

theorem necCol_good (hb : IsBip G side) (ht : TwinFree G side) (h4 : C4Free G)
    (HT : IsTriLab G side t) : IsGoodPartition G (necCol side t) := by
  have k1G : ∀ x y, side x ≠ side y → key1 side t x = key1 side t y → G.Adj x y :=
    fun x y hs h => (key_iff HT hs).mpr (Or.inl h)
  have k2G : ∀ x y, side x ≠ side y → key2 side t x = key2 side t y → G.Adj x y :=
    fun x y hs h => (key_iff HT hs).mpr (Or.inr (Or.inl h))
  refine ⟨?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · exact isStarForest_of_noP4 (noP4_of_key hb h4 (fun _ _ h => adj_of_class h) (key1 side t)
      (fun _ _ h => e1_key hb HT h) k1G)
  · exact isStarForest_of_noP4 (noP4_of_key hb h4 (fun _ _ h => adj_of_class h) (key2 side t)
      (fun _ _ h => (e2_key h).2) k2G)
  · -- the leaf rule
    intro x y hxy hy
    obtain ⟨a, b, ha, hb', hab⟩ := big_of_two_le_encard hy
    obtain ⟨x', hx', hxx'⟩ : ∃ x', (colourClass G (necCol side t) 1).Adj y x' ∧ x' ≠ x := by
      by_cases hax : a = x
      · exact ⟨b, hb', fun h => hab (hax.trans h.symm)⟩
      · exact ⟨a, ha, hax⟩
    ext z
    simp only [SimpleGraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
    intro hz
    have sx := side_ne hb (adj_of_class hxy)
    have sx' := side_ne hb (adj_of_class hx')
    have hsxx : side x = side x' := bool_three sx sx'.symm
    have k : key1 side t x = key1 side t x' :=
      key1_of_key2 hsxx ((e2_key hxy).2.trans (e2_key hx').2)
    have hzx' : G.Adj z x' := k1G z x' (by
        rw [← hsxx]
        exact (side_ne hb (adj_of_class hz)).symm)
      ((e1_key hb HT hz).symm.trans k)
    have hyz : y ≠ z := by
      rintro rfl
      have h0 := (necCol_adj.mp hz).2
      have h1 := (necCol_adj.mp hxy).2
      rw [h0] at h1
      exact absurd h1 (by decide)
    exact not_c4Free (adj_of_class hxy) (adj_of_class hx') hzx'.symm (adj_of_class hz).symm
      (Ne.symm hxx') hyz h4
  · -- `E₃` is a matching
    intro x a ha b hb2
    have ka := e3_key ha
    have kb := e3_key hb2
    have sa := side_ne hb (adj_of_class ha)
    have sb := side_ne hb (adj_of_class hb2)
    have hsab : side a = side b := bool_three sa.symm sb.symm
    have tab : t a = t b := ka.symm.trans kb
    refine ht a b hsab (Set.ext fun w => ?_)
    simp only [SimpleGraph.mem_neighborSet]
    by_cases hw : side a = side w
    · constructor
      · intro h
        exact absurd hw (side_ne hb h)
      · intro h
        rw [hsab] at hw
        exact absurd hw (side_ne hb h)
    · have hw' : side b ≠ side w := by
        rw [← hsab]
        exact hw
      rw [key_iff HT hw, key_iff HT hw']
      have e1 : key1 side t a = key1 side t b := by
        unfold key1
        rw [hsab, tab]
      have e2 : key2 side t a = key2 side t b := by
        unfold key2
        rw [hsab, tab]
      rw [e1, e2, tab]
  · -- condition (4)
    intro u v huv
    by_contra hcon
    simp only [not_or] at hcon
    obtain ⟨hu, hv⟩ := hcon
    obtain ⟨v', hv'⟩ := Set.nonempty_iff_ne_empty.mpr hu
    obtain ⟨u', hu'⟩ := Set.nonempty_iff_ne_empty.mpr hv
    have huv' : (colourClass G (necCol side t) 1).Adj u v' := hv'
    have hvu' : (colourClass G (necCol side t) 1).Adj v u' := hu'
    have e3 := e3_key huv
    have k1 := (e2_key huv').2
    have k2 := (e2_key hvu').2
    have s1 := side_ne hb (adj_of_class huv)
    have s2 := side_ne hb (adj_of_class huv')
    have s3 := side_ne hb (adj_of_class hvu')
    have hsv : side v' = side v := bool_three s2.symm s1.symm
    have hsu : side u' = side u := bool_three s3.symm s1
    have key : key1 side t u' = key1 side t v' := by
      unfold key2 at k1 k2
      unfold key1
      rw [hsv] at k1
      rw [hsu] at k2
      rw [hsu, hsv]
      cases hu0 : side u
      · have hv0 : side v = true := by
          rw [hu0] at s1
          exact bool_ne s1
        simp only [hu0, hv0, ite_true, Bool.true_eq_false, ite_false, Prod.mk.injEq] at k1 k2 ⊢
        rw [← k1.1, ← k2.2, e3]
      · have hv0 : side v = false := by
          rw [hu0] at s1
          exact bool_ne s1
        simp only [hu0, hv0, ite_true, Bool.true_eq_false, ite_false, Prod.mk.injEq] at k1 k2 ⊢
        rw [← k1.2, ← k2.1, e3]
    have hG : G.Adj u' v' := k1G u' v' (by rw [hsu, hsv]; exact s1) key
    have hne1 : u ≠ u' := by
      rintro rfl
      have h0 := (necCol_adj.mp huv).2
      have h1 := (necCol_adj.mp hvu'.symm).2
      rw [h0] at h1
      exact absurd h1 (by decide)
    have hne2 : v' ≠ v := by
      rintro rfl
      have h0 := (necCol_adj.mp huv).2
      have h1 := (necCol_adj.mp huv').2
      rw [h0] at h1
      exact absurd h1 (by decide)
    exact not_c4Free (adj_of_class huv') hG.symm (adj_of_class hvu').symm (adj_of_class huv).symm
      hne1 hne2 h4

end Nec

theorem exists3 {l : List ℕ} (h : l.length = 3) : ∃ a b c, l = [a, b, c] := by
  match l, h with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

end CFH

open CFH in
/-- Theorem 1 (⇒). -/
theorem thm1_nec_aux {V : Type*} [Finite V] (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) (ht : TwinFree G side) (h4 : C4Free G) (h : ReadLe G side 3) :
    ∃ c, IsGoodPartition G c := by
  obtain ⟨ℓ, hl, hlen⟩ := (padding_aux G side).mp h
  let t : V → ℕ × ℕ × ℕ := fun x => ((ℓ x).getD 0 0, (ℓ x).getD 1 0, (ℓ x).getD 2 0)
  have hℓ : ∀ x, ℓ x = [(t x).1, (t x).2.1, (t x).2.2] := fun x => by
    obtain ⟨a, b, c, h⟩ := exists3 (hlen x)
    simp [t, h]
  refine ⟨necCol side t, necCol_good hb ht h4 fun u v hu hv => ?_⟩
  rw [hl u v hu hv, hℓ u, hℓ v, overlaps3]

/-- Girth at least 8 excludes `C₄`. -/
theorem c4Free_of_girth {V : Type*} {G : SimpleGraph V} (h8 : (8 : ℕ∞) ≤ G.egirth) :
    C4Free G := by
  intro hc
  obtain ⟨v, p, hp, hl⟩ := (SimpleGraph.cycleGraph_isContained_iff (by norm_num : 2 < 4)).mp hc
  have := h8.trans hp.egirth_le_length
  rw [hl] at this
  exact CFH.eight_le_false this (by norm_num)

/-- Theorem 1. -/
theorem thm1_aux {V : Type*} [Finite V] (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) (ht : TwinFree G side) (h8 : (8 : ℕ∞) ≤ G.egirth) :
    ReadLe G side 3 ↔ ∃ c, IsGoodPartition G c :=
  ⟨thm1_nec_aux G side hb ht (c4Free_of_girth h8), thm1_suf_aux G side hb h8⟩

end ReadabilityThreeBipartiteNpComplete
