/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Gadget.Girth

set_option autoImplicit false

/-! Structure of `G(Φ)` for `g ≥ 8`: maximum degree at most 4, twin-free, and girth at least `g`
(`GPhi_structure_aux`). -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete.Red

open ReadabilityThreeBipartiteNpComplete SimpleGraph

theorem g53Nb_nodup : ∀ o ∈ List.range 21, (g53Nb o).Nodup := by decide

theorem g53Nb_leaf_parent_ne_zero :
    ∀ o ∈ List.range 21, o ≠ 0 → (g53Nb o).length = 1 → g53Parent o ≠ 0 := by decide

theorem dec_injective (Φ : CNF3) (k : ℕ) :
    Function.Injective (fun w : Fin (gadgetCode Φ k).1 => dec Φ k w.1) := fun a b h =>
  Fin.ext ((dec_spec Φ k a.1 a.2).2.symm.trans ((congrArg (pos Φ k) h).trans (dec_spec Φ k b.1 b.2).2))

/-- If every neighbour of `v` decodes into a list `L` of length at most 4, `v` has degree ≤ 4. -/
theorem encard_le_four_of_list {Φ : CNF3} {k : ℕ} (v : Fin (gadgetCode Φ k).1)
    (L : List VA) (hL : L.length ≤ 4)
    (hsub : ∀ w ∈ (GG Φ k).neighborSet v, dec Φ k w.1 ∈ L) :
    ((GG Φ k).neighborSet v).encard ≤ 4 := by
  have himg : (fun w : Fin (gadgetCode Φ k).1 => dec Φ k w.1) '' (GG Φ k).neighborSet v ⊆
      (L.toFinset : Set VA) := by
    rintro _ ⟨w, hw, rfl⟩
    exact List.mem_toFinset.2 (hsub w hw)
  calc ((GG Φ k).neighborSet v).encard
      = ((fun w : Fin (gadgetCode Φ k).1 => dec Φ k w.1) '' (GG Φ k).neighborSet v).encard :=
        ((dec_injective Φ k).encard_image _).symm
    _ ≤ (L.toFinset : Set VA).encard := Set.encard_le_encard himg
    _ = (L.toFinset.card : ℕ∞) := Set.encard_coe_eq_coe_finsetCard _
    _ ≤ (L.length : ℕ∞) := by exact_mod_cast List.toFinset_card_le L
    _ ≤ 4 := by exact_mod_cast hL

/-! ### Exact neighbour-list upper bounds (degree ≤ 4) -/

theorem nb_list_bound {Φ : CNF3} {k : ℕ} (hk : 0 < k) (α : VA) (hα : Valid Φ k α) :
    ∃ L : List VA, L.length ≤ 4 ∧
      ∀ β, Valid Φ k β → (AE Φ k α β ∨ AE Φ k β α) → β ∈ L := by
  rcases α with j | ⟨j, r⟩ | p | ⟨p, s, d, x⟩ | ⟨p, s, d, x, b⟩ | ⟨p, s, t, i⟩ | ⟨p, s, t⟩ |
    ⟨p, s, t⟩ | ⟨n, o⟩
  · -- `.q j`
    refine ⟨[.port j 0, .port j 1, .port j 2], by simp, fun β _ he => ?_⟩
    rcases he with h | h
    · cases h with
      | cl _ r _ hr =>
        simp only [List.mem_cons, List.not_mem_nil, or_false]
        have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
    · cases h
  · -- `.port j r`
    obtain ⟨hj, hr⟩ := hα
    obtain ⟨p, hp, s, t, ht, -, -, hP⟩ := port_exists Φ j r hj hr
    refine ⟨[.q j, .nd (.wh p s t (2 * k - 1)) 0], by simp, fun β _ he => ?_⟩
    rcases he with h | h
    · cases h
    · cases h with
      | cl _ _ _ _ => simp
      | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
      | we p' s' t' i' _ _ hp' ht' hi' hP' =>
        obtain ⟨rfl, rfl, rfl⟩ := port_unique Φ j r hr hp ht hP hp' ht' hP'
        have hi : i' = 2 * k - 1 := by omega
        subst hi; simp
  · -- `.f0 p`
    refine ⟨[.nd (.tr p true 0 0) 0, .nd (.tr p false 0 0) 0], by simp, fun β _ he => ?_⟩
    rcases he with h | h <;> cases h <;> simp
  · -- `.z p s d x`
    refine ⟨[.nd (.tr p s d x) 0, .f p s d x 0, .f p s d x 1], by simp, fun β _ he => ?_⟩
    rcases he with h | h
    · cases h with
      | jz _ _ _ _ b _ _ _ hb =>
        have : b = 0 ∨ b = 1 := by omega
        rcases this with rfl | rfl <;> simp
    · cases h; simp
  · -- `.f p s d x b`
    refine ⟨[.z p s d x, .nd (.tr p s (d + 1) (2 * x + b)) 0], by simp, fun β _ he => ?_⟩
    rcases he with h | h
    · cases h with
      | jf _ _ _ _ _ y _ _ _ _ hy => subst hy; simp
    · cases h; simp
  · -- `.u p s t i`
    rcases i with _ | i
    · refine ⟨[.nd (.tr p s (depth Φ) t) 0, .nd (.wh p s t 0) 0], by simp, fun β _ he => ?_⟩
      rcases he with h | h
      · cases h; simp
      · cases h with
        | wl _ _ d _ _ _ hd _ => subst hd; simp
    · refine ⟨[.nd (.wh p s t i) 0, .nd (.wh p s t (i + 1)) 0], by simp, fun β _ he => ?_⟩
      rcases he with h | h <;> cases h <;> simp
  · -- `.ta p s t`
    refine ⟨[.nd (.tr p s (depth Φ) t) 0, .tb p s t], by simp, fun β _ he => ?_⟩
    rcases he with h | h
    · cases h; simp
    · cases h with
      | ta _ _ d _ _ hd _ _ => subst hd; simp
  · -- `.tb p s t`
    refine ⟨[.ta p s t], by simp, fun β _ he => ?_⟩
    rcases he with h | h
    · cases h
    · cases h; simp
  · -- `.nd n o`
    obtain ⟨hn, ho⟩ := hα
    rcases o with _ | o
    · -- root `o = 0`
      rcases n with ⟨p, s, d, x⟩ | ⟨p, s, t, i⟩
      · rcases d with _ | d
        · refine ⟨[.nd (.tr p s 0 x) 1, .f0 p, .z p s 0 x], by simp, fun β _ he => ?_⟩
          rcases he with h | h
          · cases h with
            | hubT _ _ => simp
            | node _ _ b _ hab => rw [(g53E_zero_left b).1 hab]; simp
            | jr _ _ _ _ _ _ _ => simp
            | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
            | wl _ _ _ _ _ _ hd _ => have := one_le_depth Φ; omega
            | ta _ _ _ _ _ hd _ _ => have := one_le_depth Φ; omega
          · cases h with
            | hubF _ _ => simp
            | node _ a _ _ hab => exact absurd hab (g53E_zero_right a)
        · by_cases hlt : d + 1 < depth Φ
          · refine ⟨[.nd (.tr p s (d + 1) x) 1, .f p s d (x / 2) (x % 2),
                .z p s (d + 1) x], by simp, fun β _ he => ?_⟩
            rcases he with h | h
            · cases h with
              | node _ _ b _ hab => rw [(g53E_zero_left b).1 hab]; simp
              | jr _ _ _ _ _ _ _ => simp
              | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
              | wl _ _ _ _ _ _ hd _ => omega
              | ta _ _ _ _ _ hd _ _ => omega
            · cases h with
              | node _ a _ _ hab => exact absurd hab (g53E_zero_right a)
              | jf _ _ _ x' b' _ _ _ _ hb' hy =>
                have e1 : x' = x / 2 := by omega
                have e2 : b' = x % 2 := by omega
                subst e1 e2; simp
          · by_cases htx : x < np Φ p s
            · refine ⟨[.nd (.tr p s (d + 1) x) 1, .f p s d (x / 2) (x % 2),
                  .u p s x 0], by simp, fun β _ he => ?_⟩
              rcases he with h | h
              · cases h with
                | node _ _ b _ hab => rw [(g53E_zero_left b).1 hab]; simp
                | jr _ _ _ _ _ hd _ => omega
                | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
                | wl _ _ _ _ _ _ _ _ => simp
                | ta _ _ _ _ _ _ ht' _ => omega
              · cases h with
                | node _ a _ _ hab => exact absurd hab (g53E_zero_right a)
                | jf _ _ _ x' b' _ _ _ _ hb' hy =>
                  have e1 : x' = x / 2 := by omega
                  have e2 : b' = x % 2 := by omega
                  subst e1 e2; simp
            · refine ⟨[.nd (.tr p s (d + 1) x) 1, .f p s d (x / 2) (x % 2),
                  .ta p s x], by simp, fun β _ he => ?_⟩
              rcases he with h | h
              · cases h with
                | node _ _ b _ hab => rw [(g53E_zero_left b).1 hab]; simp
                | jr _ _ _ _ _ hd _ => omega
                | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
                | wl _ _ _ _ _ _ _ ht' => omega
                | ta _ _ _ _ _ _ _ _ => simp
              · cases h with
                | node _ a _ _ hab => exact absurd hab (g53E_zero_right a)
                | jf _ _ _ x' b' _ _ _ _ hb' hy =>
                  have e1 : x' = x / 2 := by omega
                  have e2 : b' = x % 2 := by omega
                  subst e1 e2; simp
      · obtain ⟨hp, ht, hi⟩ := hn
        by_cases hlast : i + 1 < 2 * k
        · refine ⟨[.nd (.wh p s t i) 1, .u p s t i, .u p s t (i + 1)], by simp, fun β _ he => ?_⟩
          rcases he with h | h
          · cases h with
            | node _ _ b _ hab => rw [(g53E_zero_left b).1 hab]; simp
            | wh _ _ _ _ _ _ _ => simp
            | we _ _ _ _ _ _ _ _ hi' _ => omega
          · cases h with
            | node _ a _ _ hab => exact absurd hab (g53E_zero_right a)
            | wu _ _ _ _ _ _ _ => simp
        · obtain ⟨j, hj, r, hr, hP⟩ := PL_port Φ p s t ht
          refine ⟨[.nd (.wh p s t i) 1, .u p s t i, .port j r], by simp, fun β hβ he => ?_⟩
          rcases he with h | h
          · cases h with
            | node _ _ b _ hab => rw [(g53E_zero_left b).1 hab]; simp
            | wh _ _ _ _ _ _ hi' => omega
            | we _ _ _ _ j' r' _ _ _ hP' =>
              obtain ⟨rfl, rfl⟩ := PL_inj Φ p s t j r j' r' hr hβ.2 hP hP'
              simp
          · cases h with
            | node _ a _ _ hab => exact absurd hab (g53E_zero_right a)
            | wu _ _ _ _ _ _ _ => simp
    · -- internal `o + 1 ≤ 20`
      refine ⟨(g53Nb (o + 1)).map (.nd n), ?_, fun β _ he => ?_⟩
      · rw [List.length_map]
        exact g53Nb_length_le (o + 1) (List.mem_range.2 (by omega))
      · rcases he with h | h
        · cases h with
          | node _ _ b _ hab =>
            exact List.mem_map.2 ⟨b, (mem_g53Nb (o + 1) b).2 (Or.inl hab), rfl⟩
        · cases h with
          | node _ a _ _ hab =>
            exact List.mem_map.2 ⟨a, (mem_g53Nb (o + 1) a).2 (Or.inr hab), rfl⟩

theorem GG_maxDegreeLe (Φ : CNF3) (k : ℕ) (hk : 0 < k) : MaxDegreeLe (GG Φ k) 4 := by
  intro v
  obtain ⟨L, hL, hsub⟩ := nb_list_bound hk (dec Φ k v.1) (dec_spec Φ k v.1 v.2).1
  refine encard_le_four_of_list v L hL fun w hw => ?_
  exact hsub (dec Φ k w.1) (dec_spec Φ k w.1 w.2).1 ((gg_adj_iff Φ k v w).1 hw)

/-! ### Twin-free -/

/-- Every vertex of `GG Φ k` (`k ≥ 1`) either has at least two distinct neighbours, or is a tail
leaf `.tb p s t`, or is a degree-1 internal `G₅₃` leaf `.nd n o`. -/
theorem two_nb_or_leaf {Φ : CNF3} {k : ℕ} (hk : 0 < k) (α : VA) (hα : Valid Φ k α) :
    (∃ β₁ β₂, Valid Φ k β₁ ∧ Valid Φ k β₂ ∧ β₁ ≠ β₂ ∧
      (AE Φ k α β₁ ∨ AE Φ k β₁ α) ∧ (AE Φ k α β₂ ∨ AE Φ k β₂ α)) ∨
    (∃ p s t, α = .tb p s t) ∨
    (∃ n o, α = .nd n o ∧ o ≠ 0 ∧ (g53Nb o).length = 1) := by
  rcases α with j | ⟨j, r⟩ | p | ⟨p, s, d, x⟩ | ⟨p, s, d, x, b⟩ | ⟨p, s, t, i⟩ | ⟨p, s, t⟩ |
    ⟨p, s, t⟩ | ⟨n, o⟩
  · exact Or.inl ⟨.port j 0, .port j 1, ⟨hα, by omega⟩, ⟨hα, by omega⟩, by simp,
      Or.inl (.cl j 0 hα (by omega)), Or.inl (.cl j 1 hα (by omega))⟩
  · obtain ⟨hj, hr⟩ := hα
    obtain ⟨p, hp, s, t, ht, -, -, hP⟩ := port_exists Φ j r hj hr
    exact Or.inl ⟨.q j, .nd (.wh p s t (2 * k - 1)) 0, hj, ⟨⟨hp, ht, by omega⟩, by omega⟩,
      by simp, Or.inr (.cl j r hj hr), Or.inr (.we p s t (2 * k - 1) j r hp ht (by omega) hP)⟩
  · exact Or.inl ⟨.nd (.tr p true 0 0) 0, .nd (.tr p false 0 0) 0,
      ⟨⟨hα, Nat.zero_le _, by simp⟩, by omega⟩, ⟨⟨hα, Nat.zero_le _, by simp⟩, by omega⟩,
      by simp, Or.inr (.hubT p hα), Or.inl (.hubF p hα)⟩
  · obtain ⟨hp, hd, hx⟩ := hα
    exact Or.inl ⟨.f p s d x 0, .f p s d x 1, ⟨hp, hd, hx, by omega⟩, ⟨hp, hd, hx, le_rfl⟩,
      by simp, Or.inl (.jz p s d x 0 hp hd hx (by omega)), Or.inl (.jz p s d x 1 hp hd hx le_rfl)⟩
  · obtain ⟨hp, hd, hx, hb⟩ := hα
    exact Or.inl ⟨.z p s d x, .nd (.tr p s (d + 1) (2 * x + b)) 0, ⟨hp, hd, hx⟩,
      ⟨⟨hp, hd, by rw [pow_succ_two]; omega⟩, by omega⟩, by simp,
      Or.inr (.jz p s d x b hp hd hx hb), Or.inl (.jf p s d x b _ hp hd hx hb rfl)⟩
  · obtain ⟨hp, ht, hi⟩ := hα
    rcases i with _ | i
    · exact Or.inl ⟨.nd (.tr p s (depth Φ) t) 0, .nd (.wh p s t 0) 0,
        ⟨⟨hp, le_rfl, lt_of_lt_of_le ht (np_le Φ p s)⟩, by omega⟩, ⟨⟨hp, ht, hi⟩, by omega⟩,
        by simp, Or.inr (.wl p s (depth Φ) t hp hk rfl ht), Or.inl (.wu p s t 0 hp ht hi)⟩
    · exact Or.inl ⟨.nd (.wh p s t i) 0, .nd (.wh p s t (i + 1)) 0,
        ⟨⟨hp, ht, by omega⟩, by omega⟩, ⟨⟨hp, ht, hi⟩, by omega⟩, by simp,
        Or.inr (.wh p s t i hp ht hi), Or.inl (.wu p s t (i + 1) hp ht hi)⟩
  · obtain ⟨hp, ht, ht'⟩ := hα
    exact Or.inl ⟨.nd (.tr p s (depth Φ) t) 0, .tb p s t,
      ⟨⟨hp, le_rfl, ht'⟩, by omega⟩, ⟨hp, ht, ht'⟩, by simp,
      Or.inr (.ta p s (depth Φ) t hp rfl ht ht'), Or.inl (.tb p s t hp ht ht')⟩
  · exact Or.inr (Or.inl ⟨p, s, t, rfl⟩)
  · obtain ⟨hn, ho⟩ := hα
    rcases o with _ | o
    · rcases n with ⟨p, s, d, x⟩ | ⟨p, s, t, i⟩
      · obtain ⟨hp, hd, hx⟩ := hn
        rcases d with _ | d
        · have hx0 : x = 0 := by simpa using hx
          subst hx0
          cases s
          · exact Or.inl ⟨.nd (.tr p false 0 0) 1, .f0 p, ⟨⟨hp, hd, hx⟩, by omega⟩, hp, by simp,
              Or.inl (.node _ 0 1 ⟨hp, hd, hx⟩ (by decide)), Or.inr (.hubF p hp)⟩
          · exact Or.inl ⟨.nd (.tr p true 0 0) 1, .f0 p, ⟨⟨hp, hd, hx⟩, by omega⟩, hp, by simp,
              Or.inl (.node _ 0 1 ⟨hp, hd, hx⟩ (by decide)), Or.inl (.hubT p hp)⟩
        · have hd' : d < depth Φ := by omega
          have hx' : x / 2 < 2 ^ d := by rw [pow_succ_two] at hx; omega
          exact Or.inl ⟨.nd (.tr p s (d + 1) x) 1, .f p s d (x / 2) (x % 2),
            ⟨⟨hp, hd, hx⟩, by omega⟩, ⟨hp, hd', hx', by omega⟩, by simp,
            Or.inl (.node _ 0 1 ⟨hp, hd, hx⟩ (by decide)),
            Or.inr (.jf p s d (x / 2) (x % 2) x hp hd' hx' (by omega) (by omega))⟩
      · obtain ⟨hp, ht, hi⟩ := hn
        exact Or.inl ⟨.nd (.wh p s t i) 1, .u p s t i, ⟨⟨hp, ht, hi⟩, by omega⟩, ⟨hp, ht, hi⟩,
          by simp, Or.inl (.node _ 0 1 ⟨hp, ht, hi⟩ (by decide)), Or.inr (.wu p s t i hp ht hi)⟩
    · have hpos := g53Nb_length_pos (o + 1) (List.mem_range.2 (by omega))
      by_cases h1 : (g53Nb (o + 1)).length = 1
      · exact Or.inr (Or.inr ⟨n, o + 1, rfl, by omega, h1⟩)
      · have hnodup := g53Nb_nodup (o + 1) (List.mem_range.2 (by omega))
        rcases hL : g53Nb (o + 1) with _ | ⟨a, _ | ⟨b, _⟩⟩
        · rw [hL] at hpos; simp at hpos
        · rw [hL] at h1; simp at h1
        · rw [hL] at hnodup
          have hab : a ≠ b := by simp only [List.nodup_cons, List.mem_cons] at hnodup; tauto
          have ha : (o + 1, a) ∈ g53E ∨ (a, o + 1) ∈ g53E :=
            (mem_g53Nb (o + 1) a).1 (by rw [hL]; simp)
          have hb : (o + 1, b) ∈ g53E ∨ (b, o + 1) ∈ g53E :=
            (mem_g53Nb (o + 1) b).1 (by rw [hL]; simp)
          have ha_le : a ≤ 20 := by
            rcases ha with h | h
            · exact (g53E_valid _ h).2.1
            · exact (g53E_valid _ h).1
          have hb_le : b ≤ 20 := by
            rcases hb with h | h
            · exact (g53E_valid _ h).2.1
            · exact (g53E_valid _ h).1
          refine Or.inl ⟨.nd n a, .nd n b, ⟨hn, ha_le⟩, ⟨hn, hb_le⟩, by simp [hab], ?_, ?_⟩
          · rcases ha with h | h
            · exact Or.inl (.node n _ _ hn h)
            · exact Or.inr (.node n _ _ hn h)
          · rcases hb with h | h
            · exact Or.inl (.node n _ _ hn h)
            · exact Or.inr (.node n _ _ hn h)

theorem GG_twinFree (Φ : CNF3) (k : ℕ) (hk : 0 < k) (side : Fin (gadgetCode Φ k).1 → Bool) :
    TwinFree (GG Φ k) side := by
  have h8 : (8 : ℕ∞) ≤ (GG Φ k).egirth :=
    le_trans (by exact_mod_cast (show 8 ≤ 8 * k + 4 by omega)) (GG_egirth Φ k hk)
  intro x y _ hnbr
  by_contra hxy
  have no_two : ∀ z : Fin (gadgetCode Φ k).1,
      (GG Φ k).neighborSet z = (GG Φ k).neighborSet x →
      ¬∃ β₁ β₂, Valid Φ k β₁ ∧ Valid Φ k β₂ ∧ β₁ ≠ β₂ ∧
        (AE Φ k (dec Φ k z.1) β₁ ∨ AE Φ k β₁ (dec Φ k z.1)) ∧
        (AE Φ k (dec Φ k z.1) β₂ ∨ AE Φ k β₂ (dec Φ k z.1)) := by
    intro z hz ⟨β₁, β₂, hβ₁, hβ₂, hne, he₁, he₂⟩
    let a := vfin Φ k β₁ hβ₁
    let b := vfin Φ k β₂ hβ₂
    have hab : a ≠ b := fun h => hne ((vfin_inj Φ k hβ₁ hβ₂).1 h)
    have hza : (GG Φ k).Adj z a := (gg_adj_iff Φ k z a).2 (by simpa [a, dec_vfin] using he₁)
    have hzb : (GG Φ k).Adj z b := (gg_adj_iff Φ k z b).2 (by simpa [b, dec_vfin] using he₂)
    have hxa : (GG Φ k).Adj x a := by
      have : a ∈ (GG Φ k).neighborSet z := hza
      rw [hz] at this; exact this
    have hxb : (GG Φ k).Adj x b := by
      have : b ∈ (GG Φ k).neighborSet z := hzb
      rw [hz] at this; exact this
    have hya : (GG Φ k).Adj y a := by
      have : a ∈ (GG Φ k).neighborSet x := hxa
      rw [hnbr] at this; exact this
    have hyb : (GG Φ k).Adj y b := by
      have : b ∈ (GG Φ k).neighborSet x := hxb
      rw [hnbr] at this; exact this
    exact no_square h8 hxy hab hxa hya.symm hyb hxb.symm
  have hx := two_nb_or_leaf hk (dec Φ k x.1) (dec_spec Φ k x.1 x.2).1
  have hy := two_nb_or_leaf hk (dec Φ k y.1) (dec_spec Φ k y.1 y.2).1
  rcases hx with h2x | ⟨p, s, t, hxEq⟩ | ⟨n, o, hxEq, ho0, ho1⟩
  · exact no_two x rfl h2x
  · -- `dec x = .tb p s t`: its neighbour is `.ta p s t`
    have hxV := (dec_spec Φ k x.1 x.2).1
    rw [hxEq] at hxV
    obtain ⟨hp, ht, ht'⟩ := hxV
    have hwV : Valid Φ k (.ta p s t) := ⟨hp, ht, ht'⟩
    let w := vfin Φ k (.ta p s t) hwV
    have hw_dec : dec Φ k w.1 = .ta p s t := dec_vfin Φ k (.ta p s t) hwV
    have hxw : (GG Φ k).Adj x w := (gg_adj_iff Φ k x w).2
      (by rw [hxEq, hw_dec]; exact Or.inr (.tb p s t hp ht ht'))
    have hyw : (GG Φ k).Adj y w := by
      have : w ∈ (GG Φ k).neighborSet x := hxw
      rw [hnbr] at this; exact this
    have he := (gg_adj_iff Φ k y w).1 hyw
    rw [hw_dec] at he
    generalize hdy : dec Φ k y.1 = βy at he hy
    rcases he with h | h
    · cases h with
      | ta _ _ d _ _ hd _ _ =>
        subst hd
        rcases hy with h2y | ⟨_, _, _, h⟩ | ⟨_, _, h, ho0', _⟩
        · exact no_two y hnbr.symm (by rwa [hdy])
        · cases h
        · exact ho0' (by injection h with _ ho; exact ho.symm)
    · cases h with
      | tb _ _ _ _ _ _ =>
        exact hxy (dec_injective Φ k (hxEq.trans hdy.symm))
  · -- `dec x = .nd n o`, `o ≠ 0`, `(g53Nb o).length = 1`
    have hxV := (dec_spec Φ k x.1 x.2).1
    rw [hxEq] at hxV
    obtain ⟨hn, ho⟩ := hxV
    obtain ⟨hlt, hmem⟩ := g53Parent_spec o (List.mem_range.2 (by omega)) (by omega)
    have hp0 : g53Parent o ≠ 0 := g53Nb_leaf_parent_ne_zero o (List.mem_range.2 (by omega)) ho0 ho1
    have hp_le : g53Parent o ≤ 20 := by omega
    have hwV : Valid Φ k (.nd n (g53Parent o)) := ⟨hn, hp_le⟩
    let w := vfin Φ k (.nd n (g53Parent o)) hwV
    have hw_dec : dec Φ k w.1 = .nd n (g53Parent o) := dec_vfin Φ k (.nd n (g53Parent o)) hwV
    have hxw : (GG Φ k).Adj x w := (gg_adj_iff Φ k x w).2
      (by rw [hxEq, hw_dec]; exact Or.inr (.node n _ o hn hmem))
    have hyw : (GG Φ k).Adj y w := by
      have : w ∈ (GG Φ k).neighborSet x := hxw
      rw [hnbr] at this; exact this
    have he := (gg_adj_iff Φ k y w).1 hyw
    rw [hw_dec] at he
    rcases hy with h2y | ⟨p, s, t, hyEq⟩ | ⟨n', o', hyEq, ho0', ho1'⟩
    · exact no_two y hnbr.symm h2y
    · rw [hyEq] at he
      generalize hpo : g53Parent o = po at hp0 he
      rcases he with h | h
      · cases h
      · cases h
    · rw [hyEq] at he
      have hnb' : n' = n ∧ o' ∈ g53Nb (g53Parent o) := by
        generalize hpo : g53Parent o = po at hp0 he
        rcases he with h | h
        · cases h with
          | node _ _ _ _ hab => exact ⟨rfl, (mem_g53Nb _ _).2 (Or.inr hab)⟩
          | _ => exact absurd rfl hp0
        · cases h with
          | node _ _ _ _ hab => exact ⟨rfl, (mem_g53Nb _ _).2 (Or.inl hab)⟩
          | _ => exact absurd rfl hp0
      obtain ⟨rfl, ho'mem⟩ := hnb'
      have hom : o ∈ g53Nb (g53Parent o) := (mem_g53Nb _ _).2 (Or.inl hmem)
      have hoo' : o = o' :=
        g53Nb_unique_leaf (g53Parent o) (List.mem_range.2 (by omega)) o hom o' ho'mem ho0 ho0' ho1 ho1'
      subst hoo'
      exact hxy (dec_injective Φ k (hxEq.trans hyEq.symm))

end ReadabilityThreeBipartiteNpComplete.Red

namespace ReadabilityThreeBipartiteNpComplete

open Red

theorem GPhi_structure_aux (Φ : CNF3) (g : ℕ) (hg : 8 ≤ g)
    (side : Fin (gadgetCode Φ (padK g)).1 → Bool) (_hb : IsBip (GPhi Φ g) side) :
    TwinFree (GPhi Φ g) side ∧ MaxDegreeLe (GPhi Φ g) 4 ∧ (g : ℕ∞) ≤ (GPhi Φ g).egirth := by
  have hk : 0 < padK g := by unfold padK; omega
  exact ⟨GG_twinFree Φ (padK g) hk side, GG_maxDegreeLe Φ (padK g) hk, GPhi_egirth_aux Φ g hg⟩

end ReadabilityThreeBipartiteNpComplete
