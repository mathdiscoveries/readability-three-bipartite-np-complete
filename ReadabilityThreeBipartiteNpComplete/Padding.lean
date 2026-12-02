/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Defs

set_option autoImplicit false

/-! Lemma 1 (padding), Proposition 1 (a certificate over `3|V|` symbols) and the readability
number.

* Padding: a `V_s`-string is padded on the left with a fresh symbol `M` and a `V_p`-string on
  the right with a second fresh symbol `M + 1`. An overlap of the padded strings that reached
  into a padding would contain a symbol the other string lacks.
* Certificate: after padding, the at most `3|V|` symbols in use are renamed injectively into
  `0, …, 3|V| - 1`; an injective renaming keeps overlaps.
* Every finite graph with parts has an overlap labeling. The `V_s`-vertices are added one at a
  time; adding `u` with `V_p`-neighbours `v₁, …, v_d` appends to `ℓ vᵢ` the fresh symbol `f`
  followed by `ℓ v_{i+1} f ⋯ ℓ v_d f`, and gives `u` the string `ℓ v₁ f ⋯ ℓ v_d f`. Every new
  `ℓ vᵢ` is then a suffix of the string of `u`; every nonempty suffix of `u` ends in `f`, which no
  other `V_p`-string contains; and the old vertices miss `f`, so they see only the old prefixes.
  Hence `readability` is the least `k` with `r(G) ≤ k`. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete

/-! ### Lists -/

/-- An overlap survives lengthening the first string on the left and the second on the
right. -/
theorem overlaps_of_suffix_prefix {x y x' y' : List ℕ} (hx : x <:+ x') (hy : y <+: y')
    (h : Overlaps x y) : Overlaps x' y' := by
  obtain ⟨z, hz, h1, h2⟩ := h
  exact ⟨z, hz, h1.trans hx, h2.trans hy⟩

theorem le_sum_of_mem_aux : ∀ {l : List ℕ} {s : ℕ}, s ∈ l → s ≤ l.sum
  | a :: l, s, h => by
    rcases List.mem_cons.mp h with rfl | h
    · simp
    · have := le_sum_of_mem_aux h
      simp only [List.sum_cons]
      omega

/-- Finitely many strings use only finitely many symbols. -/
theorem exists_fresh {V : Type*} [Finite V] (ℓ : V → List ℕ) :
    ∃ M, ∀ x, ∀ s ∈ ℓ x, s < M := by
  have := Fintype.ofFinite V
  refine ⟨Finset.univ.sup (fun x => (ℓ x).sum) + 1, fun x s hs => ?_⟩
  have h1 := le_sum_of_mem_aux hs
  have h2 : (ℓ x).sum ≤ Finset.univ.sup (fun x => (ℓ x).sum) :=
    Finset.le_sup (f := fun x => (ℓ x).sum) (Finset.mem_univ x)
  omega

/-- A suffix of `aⁿ x` that does not contain `a` is a suffix of `x`. -/
theorem suffix_of_replicate_append {a n : ℕ} {x z : List ℕ}
    (h : z <:+ List.replicate n a ++ x) (ha : a ∉ z) : z <:+ x := by
  by_cases hl : z.length ≤ x.length
  · exact List.suffix_of_suffix_length_le h (List.suffix_append _ _) hl
  · exfalso
    have hlen := h.length_le
    simp only [List.length_append, List.length_replicate] at hlen
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h2 : a :: x <:+ List.replicate (m + 1) a ++ x :=
      ⟨List.replicate m a, by simp [List.replicate_succ']⟩
    have h3 : a :: x <:+ z :=
      List.suffix_of_suffix_length_le h2 h (by simp only [List.length_cons]; omega)
    exact ha (h3.subset (by simp))

/-- A prefix of `y bⁿ` that does not contain `b` is a prefix of `y`. -/
theorem prefix_of_append_replicate {b n : ℕ} {y z : List ℕ}
    (h : z <+: y ++ List.replicate n b) (hb : b ∉ z) : z <+: y := by
  by_cases hl : z.length ≤ y.length
  · exact List.prefix_of_prefix_length_le h (List.prefix_append _ _) hl
  · exfalso
    have hlen := h.length_le
    simp only [List.length_append, List.length_replicate] at hlen
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have h2 : y ++ [b] <+: y ++ List.replicate (m + 1) b :=
      ⟨List.replicate m b, by simp [List.replicate_succ]⟩
    have h3 : y ++ [b] <+: z :=
      List.prefix_of_prefix_length_le h2 h
        (by simp only [List.length_append, List.length_singleton]; omega)
    exact hb (h3.subset (by simp))

/-- Padding with fresh symbols keeps overlaps. -/
theorem overlaps_pad {a b n m : ℕ} {x y : List ℕ} (hab : a ≠ b) (hay : a ∉ y) (hbx : b ∉ x) :
    Overlaps (List.replicate n a ++ x) (y ++ List.replicate m b) ↔ Overlaps x y := by
  constructor
  · rintro ⟨z, hz, h1, h2⟩
    have ha : a ∉ z := fun h => by
      have := h2.subset h
      simp only [List.mem_append, List.mem_replicate] at this
      rcases this with h | ⟨_, h⟩
      · exact hay h
      · exact hab h
    have hb : b ∉ z := fun h => by
      have := h1.subset h
      simp only [List.mem_append, List.mem_replicate] at this
      rcases this with ⟨_, h⟩ | h
      · exact hab h.symm
      · exact hbx h
    exact ⟨z, hz, suffix_of_replicate_append h1 ha, prefix_of_append_replicate h2 hb⟩
  · exact overlaps_of_suffix_prefix (List.suffix_append _ _) (List.prefix_append _ _)

/-- Appending a fresh symbol and more to the second string keeps overlaps. -/
theorem overlaps_append_fresh {f : ℕ} {x y r : List ℕ} (hf : f ∉ x) :
    Overlaps x (y ++ f :: r) ↔ Overlaps x y := by
  constructor
  · rintro ⟨z, hz, h1, h2⟩
    refine ⟨z, hz, h1, ?_⟩
    by_cases hl : z.length ≤ y.length
    · exact List.prefix_of_prefix_length_le h2 (List.prefix_append _ _) hl
    · exfalso
      have h3 : y ++ [f] <+: y ++ f :: r := ⟨r, by simp⟩
      have h4 : y ++ [f] <+: z :=
        List.prefix_of_prefix_length_le h3 h2
          (by simp only [List.length_append, List.length_singleton]; omega)
      exact hf (h1.subset (h4.subset (by simp)))
  · exact overlaps_of_suffix_prefix (List.suffix_refl _) (List.prefix_append _ _)

/-- A nonempty suffix of a string ending in `f` contains `f`. -/
theorem mem_of_suffix_concat {f : ℕ} {X z : List ℕ} (h : z <:+ X ++ [f]) (hz : z ≠ []) :
    f ∈ z := by
  have hz1 : [f].length ≤ z.length := by
    cases z with
    | nil => exact absurd rfl hz
    | cons _ _ => simp
  have h2 : [f] <:+ z := List.suffix_of_suffix_length_le (List.suffix_append X [f]) h hz1
  exact h2.subset (by simp)

/-! ### Lemma 1 (padding) -/

section Graphs

variable {V : Type*}

/-- The padded labeling: `V_s`-strings padded on the left with `M`, `V_p`-strings on the right
with `M + 1`, up to length 3. -/
def padLabel (side : V → Bool) (ℓ : V → List ℕ) (M : ℕ) (x : V) : List ℕ :=
  if side x = false then List.replicate (3 - (ℓ x).length) M ++ ℓ x
  else ℓ x ++ List.replicate (3 - (ℓ x).length) (M + 1)

theorem padding_aux [Finite V] (G : SimpleGraph V) (side : V → Bool) :
    ReadLe G side 3 ↔ ∃ ℓ : V → List ℕ, IsLabeling G side ℓ ∧ ∀ x, (ℓ x).length = 3 := by
  constructor
  · rintro ⟨ℓ, hl, hlen⟩
    obtain ⟨M, hM⟩ := exists_fresh ℓ
    refine ⟨padLabel side ℓ M, fun u v hu hv => ?_, fun x => ?_⟩
    · have hv' : ¬side v = false := by simp [hv]
      have e1 : padLabel side ℓ M u = List.replicate (3 - (ℓ u).length) M ++ ℓ u := ite_eq_left hu
      have e2 : padLabel side ℓ M v = ℓ v ++ List.replicate (3 - (ℓ v).length) (M + 1) :=
        ite_eq_right hv'
      rw [e1, e2, overlaps_pad (by omega) (fun h => by have := hM v M h; omega)
        (fun h => by have := hM u (M + 1) h; omega)]
      exact hl u v hu hv
    · have := hlen x
      unfold padLabel
      by_cases hx : side x = false
      · rw [ite_eq_left hx, List.length_append, List.length_replicate]
        omega
      · rw [ite_eq_right hx, List.length_append, List.length_replicate]
        omega
  · rintro ⟨ℓ, hl, hlen⟩
    exact ⟨ℓ, hl, fun x => (hlen x).le⟩

/-! ### Proposition 1 (certificate) -/

/-- Lists over a set on which `g` is injective have injective images. -/
theorem map_inj_of_injOn {g : ℕ → ℕ} {S : Set ℕ} (hg : Set.InjOn g S) :
    ∀ {s t : List ℕ}, (∀ a ∈ s, a ∈ S) → (∀ a ∈ t, a ∈ S) → s.map g = t.map g → s = t
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: s, b :: t, hs, ht, h => by
    simp only [List.map_cons, List.cons.injEq] at h
    have hab : a = b := hg (hs a (by simp)) (ht b (by simp)) h.1
    rw [hab, map_inj_of_injOn hg (fun x hx => hs x (by simp [hx]))
      (fun x hx => ht x (by simp [hx])) h.2]

/-- Renaming symbols injectively keeps overlaps. -/
theorem overlaps_map_iff {g : ℕ → ℕ} {S : Set ℕ} (hg : Set.InjOn g S) {x y : List ℕ}
    (hx : ∀ a ∈ x, a ∈ S) (hy : ∀ a ∈ y, a ∈ S) :
    Overlaps (x.map g) (y.map g) ↔ Overlaps x y := by
  constructor
  · rintro ⟨z, hz, h1, h2⟩
    rw [List.suffix_iff_eq_drop, List.length_map, ← List.map_drop] at h1
    rw [List.prefix_iff_eq_take, ← List.map_take] at h2
    have e := h1.symm.trans h2
    have e' := map_inj_of_injOn hg (fun a ha => hx a ((List.drop_suffix _ _).subset ha))
      (fun a ha => hy a ((List.take_prefix _ _).subset ha)) e
    refine ⟨x.drop (x.length - z.length), ?_, List.drop_suffix _ _, ?_⟩
    · intro h0
      apply hz
      rw [h1, h0]
      rfl
    · rw [e']
      exact List.take_prefix _ _
  · rintro ⟨z, hz, h1, h2⟩
    exact ⟨z.map g, by simpa using hz, h1.map g, h2.map g⟩

theorem readLe_three_iff_certificate_aux [Fintype V] (G : SimpleGraph V) (side : V → Bool) :
    ReadLe G side 3 ↔ ∃ ℓ : V → List (Fin (3 * Fintype.card V)),
      IsLabeling G side (fun x => (ℓ x).map Fin.val) ∧ ∀ x, (ℓ x).length = 3 := by
  classical
  constructor
  · intro h
    obtain ⟨ℓ, hl, hlen⟩ := (padding_aux G side).mp h
    let S : Finset ℕ := Finset.univ.biUnion fun x => (ℓ x).toFinset
    have hS : ∀ x, ∀ s ∈ ℓ x, s ∈ S := fun x s hs =>
      Finset.mem_biUnion.mpr ⟨x, Finset.mem_univ x, List.mem_toFinset.mpr hs⟩
    have hcard : S.card ≤ 3 * Fintype.card V := by
      calc S.card ≤ ∑ x, ((ℓ x).toFinset).card := Finset.card_biUnion_le
        _ ≤ ∑ _x : V, 3 :=
          Finset.sum_le_sum fun x _ => (List.toFinset_card_le (ℓ x)).trans (hlen x).le
        _ = 3 * Fintype.card V := by
          rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]
    let g : ℕ → ℕ := fun s => if hs : s ∈ S then (S.equivFin ⟨s, hs⟩ : ℕ) else 0
    have hg : Set.InjOn g (S : Set ℕ) := by
      intro a ha b hb hab
      have ha' : a ∈ S := ha
      have hb' : b ∈ S := hb
      simp only [g, dite_eq_left ha', dite_eq_left hb'] at hab
      have := S.equivFin.injective (Fin.ext hab)
      exact congrArg Subtype.val this
    have hglt : ∀ s ∈ S, g s < 3 * Fintype.card V := fun s hs => by
      simp only [g, dite_eq_left hs]
      exact lt_of_lt_of_le (Fin.isLt _) hcard
    let ℓ' : V → List (Fin (3 * Fintype.card V)) := fun x =>
      (ℓ x).map fun s => ⟨g s % (3 * Fintype.card V), Nat.mod_lt _
        (by have := Fintype.card_pos_iff.mpr ⟨x⟩; omega)⟩
    have hmap : ∀ x, (ℓ' x).map Fin.val = (ℓ x).map g := by
      intro x
      simp only [ℓ', List.map_map]
      apply List.map_congr_left
      intro s hs
      exact Nat.mod_eq_of_lt (hglt s (hS x s hs))
    refine ⟨ℓ', fun u v hu hv => ?_, fun x => ?_⟩
    · show G.Adj u v ↔ Overlaps ((ℓ' u).map Fin.val) ((ℓ' v).map Fin.val)
      rw [hmap, hmap, overlaps_map_iff hg (fun a ha => hS u a ha) (fun a ha => hS v a ha)]
      exact hl u v hu hv
    · simp only [ℓ', List.length_map]
      exact hlen x
  · rintro ⟨ℓ, hl, hlen⟩
    exact ⟨_, hl, fun x => by rw [List.length_map]; exact (hlen x).le⟩

/-! ### Every finite graph with parts has an overlap labeling -/

/-- `ℓ` is an overlap labeling at the `V_s`-vertices of `A`. -/
def LabelsOn (G : SimpleGraph V) (side : V → Bool) (A : Finset V) (ℓ : V → List ℕ) : Prop :=
  ∀ u ∈ A, ∀ v, side u = false → side v = true → (G.Adj u v ↔ Overlaps (ℓ u) (ℓ v))

theorem flatMap_fresh_eq (f : ℕ) (ℓ : V → List ℕ) : ∀ L : List V,
    L.flatMap (fun w => ℓ w ++ [f]) = [] ∨ ∃ X, L.flatMap (fun w => ℓ w ++ [f]) = X ++ [f]
  | [] => Or.inl rfl
  | w :: L => by
    right
    rcases flatMap_fresh_eq f ℓ L with h | ⟨X, h⟩
    · exact ⟨ℓ w, by simp [List.flatMap_cons, h]⟩
    · exact ⟨ℓ w ++ [f] ++ X, by simp [List.flatMap_cons, h]⟩

theorem dropWhile_ne_of_mem [DecidableEq V] {x : V} : ∀ {L : List V}, x ∈ L →
    ∃ r, L.dropWhile (fun w => decide (w ≠ x)) = x :: r
  | w :: L, h => by
    by_cases hw : w = x
    · subst hw
      exact ⟨L, by simp⟩
    · rcases List.mem_cons.mp h with h | h
      · exact absurd h.symm hw
      · obtain ⟨r, hr⟩ := dropWhile_ne_of_mem h
        exact ⟨r, by rw [List.dropWhile_cons_of_pos (by simpa using hw)]; exact hr⟩

/-- Adding one vertex `u` to `A`. -/
theorem labelsOn_insert [Finite V] [DecidableEq V] (G : SimpleGraph V) (side : V → Bool)
    (A : Finset V) (u : V) (hnot : u ∉ A) (ℓ : V → List ℕ) (hA : LabelsOn G side A ℓ) :
    ∃ ℓ', LabelsOn G side (insert u A) ℓ' := by
  classical
  have := Fintype.ofFinite V
  by_cases hu : side u = false
  swap
  · refine ⟨ℓ, fun w hw v hw' hv => ?_⟩
    rcases Finset.mem_insert.mp hw with rfl | hw
    · exact absurd hw' hu
    · exact hA w hw v hw' hv
  obtain ⟨f, hf⟩ : ∃ f, ∀ x, f ∉ ℓ x := by
    obtain ⟨M, hM⟩ := exists_fresh ℓ
    exact ⟨M, fun x h => absurd (hM x M h) (lt_irrefl M)⟩
  let L : List V := (Finset.univ.filter fun v => side v = true ∧ G.Adj u v).toList
  have hL : ∀ x, x ∈ L ↔ side x = true ∧ G.Adj u x := fun x => by simp [L]
  let F : V → List ℕ := fun w => ℓ w ++ [f]
  let ℓ' : V → List ℕ := fun x =>
    if x = u then L.flatMap F
    else if x ∈ L then (L.dropWhile fun w => decide (w ≠ x)).flatMap F else ℓ x
  -- the new strings of the neighbours of `u`
  have hnew : ∀ x ∈ L, (∃ r, ℓ' x = ℓ x ++ f :: r) ∧ ℓ' x <:+ ℓ' u := by
    intro x hx
    have hxu : x ≠ u := fun h => by
      have := ((hL x).mp hx).1
      rw [h, hu] at this
      exact Bool.false_ne_true this
    have e : ℓ' x = (L.dropWhile fun w => decide (w ≠ x)).flatMap F := by
      simp only [ℓ', ite_eq_right hxu, ite_eq_left hx]
    have eu : ℓ' u = L.flatMap F := by simp only [ℓ', ite_eq_left rfl]
    obtain ⟨r, hr⟩ := dropWhile_ne_of_mem hx
    refine ⟨⟨r.flatMap F, ?_⟩, ?_⟩
    · rw [e, hr, List.flatMap_cons]
      simp [F]
    · rw [e, eu]
      obtain ⟨t, ht⟩ := List.dropWhile_suffix (l := L) (fun w => decide (w ≠ x))
      refine ⟨t.flatMap F, ?_⟩
      rw [← List.flatMap_append, ht]
  have hold : ∀ x, x ≠ u → x ∉ L → ℓ' x = ℓ x := fun x h1 h2 => by
    simp only [ℓ', ite_eq_right h1, ite_eq_right h2]
  refine ⟨ℓ', fun w hw v hw' hv => ?_⟩
  have hvu : v ≠ u := fun h => by
    rw [h, hu] at hv
    exact Bool.false_ne_true hv
  rcases Finset.mem_insert.mp hw with rfl | hw
  · -- the new vertex
    by_cases hvL : v ∈ L
    · have hadj := ((hL v).mp hvL).2
      obtain ⟨⟨r, hr⟩, hsuf⟩ := hnew v hvL
      refine iff_of_true hadj ⟨ℓ' v, ?_, hsuf, List.prefix_refl _⟩
      rw [hr]
      simp
    · have hadj : ¬G.Adj w v := fun h => hvL ((hL v).mpr ⟨hv, h⟩)
      refine iff_of_false hadj ?_
      rintro ⟨z, hz, h1, h2⟩
      rw [hold v hvu hvL] at h2
      have eu : ℓ' w = L.flatMap F := by simp only [ℓ', ite_eq_left rfl]
      rw [eu] at h1
      rcases flatMap_fresh_eq f ℓ L with h | ⟨X, h⟩
      · rw [h] at h1
        exact hz (List.eq_nil_of_suffix_nil h1)
      · rw [h] at h1
        exact hf v (h2.subset (mem_of_suffix_concat h1 hz))
  · -- an old vertex: it misses `f`, so it sees only the old prefixes
    have hwu : w ≠ u := fun h => hnot (h ▸ hw)
    have hwL : w ∉ L := fun h => by
      have := ((hL w).mp h).1
      rw [hw'] at this
      exact Bool.false_ne_true this
    rw [hold w hwu hwL]
    by_cases hvL : v ∈ L
    · obtain ⟨⟨r, hr⟩, _⟩ := hnew v hvL
      rw [hr, overlaps_append_fresh (hf w)]
      exact hA w hw v hw' hv
    · rw [hold v hvu hvL]
      exact hA w hw v hw' hv

/-- Every finite graph with parts has an overlap labeling. -/
theorem exists_labeling [Finite V] (G : SimpleGraph V) (side : V → Bool) :
    ∃ ℓ : V → List ℕ, IsLabeling G side ℓ := by
  classical
  have key : ∀ A : Finset V, ∃ ℓ, LabelsOn G side A ℓ := by
    intro A
    refine Finset.induction_on A ?_ ?_
    · exact ⟨fun _ => [], fun u hu => by simp at hu⟩
    · intro a A ha ih
      obtain ⟨ℓ, hℓ⟩ := ih
      exact labelsOn_insert G side A a ha ℓ hℓ
  have := Fintype.ofFinite V
  obtain ⟨ℓ, hℓ⟩ := key Finset.univ
  exact ⟨ℓ, fun u v hu hv => hℓ u (Finset.mem_univ u) v hu hv⟩

theorem readLe_mono {G : SimpleGraph V} {side : V → Bool} {k k' : ℕ} (h : ReadLe G side k)
    (hk : k ≤ k') : ReadLe G side k' := by
  obtain ⟨ℓ, hl, hlen⟩ := h
  exact ⟨ℓ, hl, fun x => (hlen x).trans hk⟩

/-- Some `k` has `r(G) ≤ k`. -/
theorem exists_readLe [Finite V] (G : SimpleGraph V) (side : V → Bool) :
    ∃ k, ReadLe G side k := by
  obtain ⟨ℓ, hℓ⟩ := exists_labeling G side
  have := Fintype.ofFinite V
  exact ⟨Finset.univ.sup (fun x => (ℓ x).length), ℓ, hℓ,
    fun x => Finset.le_sup (f := fun x => (ℓ x).length) (Finset.mem_univ x)⟩

theorem readLe_iff_readability_le_aux [Finite V] (G : SimpleGraph V) (side : V → Bool)
    (k : ℕ) : ReadLe G side k ↔ readability G side ≤ k := by
  constructor
  · intro h
    exact Nat.sInf_le h
  · intro h
    obtain ⟨k₀, hk₀⟩ := exists_readLe G side
    have hmem : readability G side ∈ {k | ReadLe G side k} := Nat.sInf_mem ⟨k₀, hk₀⟩
    exact readLe_mono hmem h

end Graphs

end ReadabilityThreeBipartiteNpComplete
