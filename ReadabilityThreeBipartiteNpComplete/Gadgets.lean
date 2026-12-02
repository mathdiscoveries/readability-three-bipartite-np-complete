/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Automaton
public import ReadabilityThreeBipartiteNpComplete.States

set_option autoImplicit false

/-! Gadget lemmas of Section 4: binary mode dichotomy at a `G₅₃`-node (`mode_dichotomy`),
wire inverter / variable hub (`inverter`), fan-out junction (`fanout_one`, `fanout_zero`),
and clause vertex soundness (`clause_sound`). -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete

namespace CFH

variable {V : Type*}

theorem adj_or_col {G : SimpleGraph V} {c : Sym2 V → Fin 3} {u v : V} (h : G.Adj u v) :
    (colourClass G c 0).Adj u v ∨ (colourClass G c 1).Adj u v ∨ (colourClass G c 2).Adj u v := by
  rcases fin3_cases (c s(u, v)) with hk | hk | hk
  · exact Or.inl (colourClass_adj.mpr ⟨h, hk⟩)
  · exact Or.inr (Or.inl (colourClass_adj.mpr ⟨h, hk⟩))
  · exact Or.inr (Or.inr (colourClass_adj.mpr ⟨h, hk⟩))

theorem g53_ext {G : SimpleGraph V} {φ : Fin (G53.n + 1) → V} {e₁ e₂ : V}
    (hφ : IsG53Node G φ e₁ e₂) :
    G.Adj (φ 0) e₁ ∧ e₁ ∉ Set.range φ ∧ G.Adj (φ 0) e₂ ∧ e₂ ∉ Set.range φ := by
  have h1 : e₁ ∈ G.neighborSet (φ 0) \ Set.range φ := by
    rw [hφ.2.2]
    exact Set.mem_insert e₁ {e₂}
  have h2 : e₂ ∈ G.neighborSet (φ 0) \ Set.range φ := by
    rw [hφ.2.2]
    exact Set.mem_insert_of_mem e₁ (Set.mem_singleton e₂)
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

theorem modeOne_centre {G : SimpleGraph V} {φ : Fin (G53.n + 1) → V} {e₁ e₂ : V}
    (hφ : IsG53Node G φ e₁ e₂) {c : Sym2 V → Fin 3} (hc : IsGoodPartition G c)
    (hm : ModeOne G c (φ 0) e₁ e₂) :
    Centre (colourClass G c 0) (φ 0) :=
  centre_of_big ((good_iff G c).mp hc).1 ⟨e₁, e₂, hm.1, hm.2, hφ.2.1⟩

theorem modeOne_no_other_e1 {G : SimpleGraph V} {φ : Fin (G53.n + 1) → V} {e₁ e₂ : V}
    (hφ : IsG53Node G φ e₁ e₂) {c : Sym2 V → Fin 3} (hc : IsGoodPartition G c)
    (hm : ModeOne G c (φ 0) e₁ e₂) {w : V} (hw : w ≠ φ 0) :
    ¬(colourClass G c 0).Adj e₁ w := fun h =>
  hw (modeOne_centre hφ hc hm e₁ w hm.1 h)

theorem modeOne_not_iso0 {G : SimpleGraph V} {c : Sym2 V → Fin 3} {g e₁ e₂ : V}
    (hm : ModeOne G c g e₁ e₂) : ¬Iso (colourClass G c 0) e₁ :=
  not_iso_of_adj hm.1.symm

end CFH

set_option linter.constructorNameAsVariable false in
open CFH in
/-- Lemma 3 (mode dichotomy). -/
theorem mode_dichotomy_aux {V : Type*} (G : SimpleGraph V) (φ : Fin (G53.n + 1) → V) (e₁ e₂ : V)
    (hφ : IsG53Node G φ e₁ e₂) (c : Sym2 V → Fin 3) (hc : IsGoodPartition G c) :
    (HasRootState G53.graph (fun e => c (e.map φ)) 0 (.zero, .zero, .ML) ∧
        (colourClass G c 0).Adj (φ 0) e₁ ∧ (colourClass G c 0).Adj (φ 0) e₂) ∨
      (HasRootState G53.graph (fun e => c (e.map φ)) 0 (.L2, .zero, .zero) ∧
        ¬(colourClass G c 0).Adj (φ 0) e₁ ∧ ¬(colourClass G c 0).Adj (φ 0) e₂) := by
  obtain ⟨he1, hne1, he2, hne2⟩ := g53_ext hφ
  obtain ⟨s, hs_mem, hs_rs⟩ := states_attached_aux G G53 φ hφ.1 c hc
  have hcopy : ∀ i, IsCopy φ (colourClass G53.graph (fun e => c (e.map φ)) i)
      (restr (colourClass G c i) (Set.range φ)) :=
    copy_colour hφ.1.injective hφ.1.adj_iff _ c (fun _ _ _ => rfl)
  have hRS : RS (restr3 (colourClass G c) (Set.range φ)) (φ 0) s :=
    (RS_copy hcopy 0 s).mp ((rs_iff _ _ _ _).mp hs_rs)
  have hg := (good_iff G c).mp hc
  rw [states_G53_aux] at hs_mem
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs_mem
  rcases hs_mem with rfl | rfl | rfl
  · -- Case `(.zero, .zero, .ML)`
    obtain ⟨u, hu, -, hni⟩ := hRS.2.2
    have hiso1 : Iso (colourClass G c 1) (φ 0) :=
      (hg.2.2.2.2 (φ 0) u hu.1).resolve_right fun hi => hni (iso_restr hi)
    have force0 : ∀ e, G.Adj (φ 0) e → e ∉ Set.range φ → (colourClass G c 0).Adj (φ 0) e := by
      intro e hGe heR
      rcases adj_or_col (c := c) hGe with h0 | h1 | h2
      · exact h0
      · exact absurd h1 (hiso1 e)
      · exact absurd ((hg.2.2.2.1 (φ 0) e u h2 hu.1).symm ▸ hu.2.2) heR
    exact Or.inl ⟨hs_rs, force0 e₁ he1 hne1, force0 e₂ he2 hne2⟩
  · -- Case `(.zero, .L2, .zero)` — impossible
    obtain ⟨u, hu, -, hbig⟩ := hRS.2.1
    have hbig' : Big (colourClass G c 1) u := big_of_restr hbig
    have hiso0 : Iso (colourClass G c 0) (φ 0) := hg.2.2.1 (φ 0) u hu.1 hbig'
    have hcen : Centre (colourClass G c 1) u := centre_of_big hg.2.1 hbig'
    have force2 : ∀ e, G.Adj (φ 0) e → e ∉ Set.range φ → (colourClass G c 2).Adj (φ 0) e := by
      intro e hGe heR
      rcases adj_or_col (c := c) hGe with h0 | h1 | h2
      · exact absurd h0 (hiso0 e)
      · exact absurd ((hcen (φ 0) e hu.1.symm h1).symm ▸ hu.2.2) heR
      · exact h2
    exact absurd (hg.2.2.2.1 (φ 0) e₁ e₂ (force2 e₁ he1 hne1) (force2 e₂ he2 hne2)) hφ.2.1
  · -- Case `(.L2, .zero, .zero)`
    obtain ⟨u, hu, -, hbig⟩ := hRS.1
    have hcen : Centre (colourClass G c 0) u := centre_of_big hg.1 (big_of_restr hbig)
    have no0 : ∀ e, e ∉ Set.range φ → ¬(colourClass G c 0).Adj (φ 0) e := by
      intro e heR h0
      exact heR ((hcen (φ 0) e hu.1.symm h0).symm ▸ hu.2.2)
    exact Or.inr ⟨hs_rs, no0 e₁ hne1, no0 e₂ hne2⟩

namespace CFH

variable {V : Type*}

theorem modeZero_facts {G : SimpleGraph V} {φ : Fin (G53.n + 1) → V} {e₁ e₂ : V}
    (hφ : IsG53Node G φ e₁ e₂) {c : Sym2 V → Fin 3} (hc : IsGoodPartition G c)
    (hm : ¬ModeOne G c (φ 0) e₁ e₂) :
    ¬(colourClass G c 0).Adj (φ 0) e₁ ∧ ¬(colourClass G c 0).Adj (φ 0) e₂ ∧
      ¬Iso (colourClass G c 0) (φ 0) ∧
      ((colourClass G c 2).Adj (φ 0) e₁ → Iso (colourClass G c 1) e₁) := by
  have hdic := mode_dichotomy_aux G φ e₁ e₂ hφ c hc
  rcases hdic with ⟨-, h1, h2⟩ | ⟨hrs, h1, h2⟩
  · exact absurd ⟨h1, h2⟩ hm
  · have hcopy : ∀ i, IsCopy φ (colourClass G53.graph (fun e => c (e.map φ)) i)
        (restr (colourClass G c i) (Set.range φ)) :=
      copy_colour hφ.1.injective hφ.1.adj_iff _ c (fun _ _ _ => rfl)
    have hRS : RS (restr3 (colourClass G c) (Set.range φ)) (φ 0) (.L2, .zero, .zero) :=
      (RS_copy hcopy 0 _).mp ((rs_iff _ _ _ _).mp hrs)
    obtain ⟨u, hu, -, -⟩ := hRS.1
    have hni0 : ¬Iso (colourClass G c 0) (φ 0) := not_iso_of_adj hu.1
    refine ⟨h1, h2, hni0, fun he1_2 => ?_⟩
    have hg := (good_iff G c).mp hc
    obtain ⟨-, -, he2, -⟩ := g53_ext hφ
    have he2_1 : (colourClass G c 1).Adj (φ 0) e₂ := by
      rcases adj_or_col (c := c) he2 with h0' | h1' | h2'
      · exact absurd h0' h2
      · exact h1'
      · exact absurd (hg.2.2.2.1 (φ 0) e₁ e₂ he1_2 h2') hφ.2.1
    exact (hg.2.2.2.2 (φ 0) e₁ he1_2).resolve_left (not_iso_of_adj he2_1)

theorem no_three_blocked {G : SimpleGraph V} {c : Sym2 V → Fin 3} (hc : IsGoodPartition G c)
    {v a b d : V} (ha : G.Adj v a) (hb : G.Adj v b) (hd : G.Adj v d)
    (hab : a ≠ b) (had : a ≠ d) (hbd : b ≠ d)
    (ha0 : ¬(colourClass G c 0).Adj v a) (hb0 : ¬(colourClass G c 0).Adj v b)
    (hd0 : ¬(colourClass G c 0).Adj v d)
    (hai : ¬Iso (colourClass G c 0) a) (hbi : ¬Iso (colourClass G c 0) b) : False := by
  have hg := (good_iff G c).mp hc
  have h12 : ∀ {w}, G.Adj v w → ¬(colourClass G c 0).Adj v w →
      (colourClass G c 1).Adj v w ∨ (colourClass G c 2).Adj v w := fun hG h0 =>
    (adj_or_col hG).resolve_left h0
  have noTwo1 : ∀ {x y}, (colourClass G c 1).Adj v x → (colourClass G c 1).Adj v y → x ≠ y →
      ¬Iso (colourClass G c 0) x → False := fun {x y} hx hy hxy hxi =>
    hxi (hg.2.2.1 x v hx.symm ⟨x, y, hx, hy, hxy⟩)
  rcases h12 ha ha0 with ha1 | ha2 <;>
  rcases h12 hb hb0 with hb1 | hb2 <;>
  rcases h12 hd hd0 with hd1 | hd2
  · exact noTwo1 ha1 hb1 hab hai
  · exact noTwo1 ha1 hb1 hab hai
  · exact noTwo1 ha1 hd1 had hai
  · exact hbd (hg.2.2.2.1 v b d hb2 hd2)
  · exact noTwo1 hb1 hd1 hbd hbi
  · exact had (hg.2.2.2.1 v a d ha2 hd2)
  · exact hab (hg.2.2.2.1 v a b ha2 hb2)
  · exact hab (hg.2.2.2.1 v a b ha2 hb2)

theorem fanout_one_branch {G : SimpleGraph V} {φ₀ φL : Fin (G53.n + 1) → V}
    {z fL fR x₀ yL : V}
    (h0 : IsG53Node G φ₀ z x₀) (hL : IsG53Node G φL fL yL)
    (hzL : G.Adj z fL) (hzR : G.Adj z fR)
    (h0L : φ₀ 0 ≠ fL) (h0R : φ₀ 0 ≠ fR) (hLR : fL ≠ fR) (hzgL : z ≠ φL 0)
    {c : Sym2 V → Fin 3} (hc : IsGoodPartition G c) (hm0 : ModeOne G c (φ₀ 0) z x₀) :
    ModeOne G c (φL 0) fL yL := by
  by_contra hmL
  have hg := (good_iff G c).mp hc
  have hzL0 : ¬(colourClass G c 0).Adj z fL := modeOne_no_other_e1 h0 hc hm0 h0L.symm
  have hzR0 : ¬(colourClass G c 0).Adj z fR := modeOne_no_other_e1 h0 hc hm0 h0R.symm
  obtain ⟨hgL0, -, hniL, he3L⟩ := modeZero_facts hL hc hmL
  obtain ⟨hgLfL, -, -, -⟩ := g53_ext hL
  have hzL12 : (colourClass G c 1).Adj z fL ∨ (colourClass G c 2).Adj z fL :=
    (adj_or_col hzL).resolve_left hzL0
  have hgL12 : (colourClass G c 1).Adj (φL 0) fL ∨ (colourClass G c 2).Adj (φL 0) fL :=
    (adj_or_col hgLfL).resolve_left hgL0
  rcases hzL12 with hz1 | hz2 <;> rcases hgL12 with hg1 | hg2
  · exact hniL (hg.2.2.1 (φL 0) fL hg1 ⟨z, φL 0, hz1.symm, hg1.symm, hzgL⟩)
  · exact he3L hg2 z hz1.symm
  · have hisoZ : Iso (colourClass G c 1) z :=
      (hg.2.2.2.2 z fL hz2).resolve_right (not_iso_of_adj hg1.symm)
    rcases adj_or_col (c := c) hzR with hR0 | hR1 | hR2
    · exact hzR0 hR0
    · exact hisoZ fR hR1
    · exact hLR (hg.2.2.2.1 z fL fR hz2 hR2)
  · exact hzgL (hg.2.2.2.1 fL z (φL 0) hz2.symm hg2.symm)

end CFH

open CFH in
/-- Lemma 4 (wire inverter, variable hub). -/
theorem inverter_aux {V : Type*} (G : SimpleGraph V) (φ₁ φ₂ : Fin (G53.n + 1) → V) (f x₁ x₂ : V)
    (h₁ : IsG53Node G φ₁ f x₁) (h₂ : IsG53Node G φ₂ f x₂) (hne : φ₁ 0 ≠ φ₂ 0)
    (_hf : G.neighborSet f = {φ₁ 0, φ₂ 0}) (c : Sym2 V → Fin 3) (hc : IsGoodPartition G c) :
    ModeOne G c (φ₁ 0) f x₁ ↔ ¬ModeOne G c (φ₂ 0) f x₂ := by
  constructor
  · intro hm1 hm2
    exact modeOne_no_other_e1 h₁ hc hm1 hne.symm hm2.1.symm
  · intro hm2
    by_contra hm1
    have hg := (good_iff G c).mp hc
    obtain ⟨h10, -, hni1, he31⟩ := modeZero_facts h₁ hc hm1
    obtain ⟨h20, -, hni2, he32⟩ := modeZero_facts h₂ hc hm2
    have h12_1 : (colourClass G c 1).Adj (φ₁ 0) f ∨ (colourClass G c 2).Adj (φ₁ 0) f :=
      (adj_or_col (g53_ext h₁).1).resolve_left h10
    have h12_2 : (colourClass G c 1).Adj (φ₂ 0) f ∨ (colourClass G c 2).Adj (φ₂ 0) f :=
      (adj_or_col (g53_ext h₂).1).resolve_left h20
    rcases h12_1 with ha1 | ha2 <;> rcases h12_2 with hb1 | hb2
    · exact hni1 (hg.2.2.1 (φ₁ 0) f ha1 ⟨φ₁ 0, φ₂ 0, ha1.symm, hb1.symm, hne⟩)
    · exact he32 hb2 (φ₁ 0) ha1.symm
    · exact he31 ha2 (φ₂ 0) hb1.symm
    · exact hne (hg.2.2.2.1 f (φ₁ 0) (φ₂ 0) ha2.symm hb2.symm)

open CFH in
/-- Lemma 5 (1) (soundness of 1-propagation). -/
theorem fanout_one_aux {V : Type*} (G : SimpleGraph V) (φ₀ φL φR : Fin (G53.n + 1) → V)
    (z fL fR x₀ yL yR : V) (h : IsFanout G φ₀ φL φR z fL fR x₀ yL yR) (c : Sym2 V → Fin 3)
    (hc : IsGoodPartition G c) (h₀ : ModeOne G c (φ₀ 0) z x₀) :
    ModeOne G c (φL 0) fL yL ∧ ModeOne G c (φR 0) fR yR := by
  obtain ⟨hφ0, hφL, hφR, hz, h0L, h0R, hLR, -, hzgL, -, hzgR⟩ := h
  have hzL : G.Adj z fL := by
    change fL ∈ G.neighborSet z
    rw [hz]
    simp
  have hzR : G.Adj z fR := by
    change fR ∈ G.neighborSet z
    rw [hz]
    simp
  exact ⟨fanout_one_branch hφ0 hφL hzL hzR h0L h0R hLR hzgL hc h₀,
    fanout_one_branch hφ0 hφR hzR hzL h0R h0L hLR.symm hzgR hc h₀⟩

open CFH in
/-- Lemma 5 (2) (exactness at 0). -/
theorem fanout_zero_aux {V : Type*} (G : SimpleGraph V) (φ₀ φL φR : Fin (G53.n + 1) → V)
    (z fL fR x₀ yL yR : V) (h : IsFanout G φ₀ φL φR z fL fR x₀ yL yR) (c : Sym2 V → Fin 3)
    (hc : IsGoodPartition G c) (h₀ : ¬ModeOne G c (φ₀ 0) z x₀) :
    ¬(ModeOne G c (φL 0) fL yL ∧ ModeOne G c (φR 0) fR yR) := by
  rintro ⟨hmL, hmR⟩
  obtain ⟨hφ0, hφL, hφR, hz, h0L, h0R, hLR, -, hzgL, -, hzgR⟩ := h
  have hz0 : G.Adj z (φ₀ 0) := (g53_ext hφ0).1.symm
  have hzL : G.Adj z fL := by change fL ∈ G.neighborSet z; rw [hz]; simp
  have hzR : G.Adj z fR := by change fR ∈ G.neighborSet z; rw [hz]; simp
  obtain ⟨h0_e1, -, hni0, -⟩ := modeZero_facts hφ0 hc h₀
  exact no_three_blocked hc hz0 hzL hzR h0L h0R hLR
    (fun h => h0_e1 h.symm)
    (fun h => modeOne_no_other_e1 hφL hc hmL hzgL h.symm)
    (fun h => modeOne_no_other_e1 hφR hc hmR hzgR h.symm)
    hni0 (modeOne_not_iso0 hmL)

open CFH in
/-- Lemma 6 (1) (clause soundness). -/
theorem clause_sound_aux {V : Type*} (G : SimpleGraph V) (φ₁ φ₂ φ₃ : Fin (G53.n + 1) → V)
    (q f₁ f₂ f₃ y₁ y₂ y₃ : V) (h₁ : IsG53Node G φ₁ f₁ y₁) (h₂ : IsG53Node G φ₂ f₂ y₂)
    (h₃ : IsG53Node G φ₃ f₃ y₃) (hq : G.neighborSet q = {f₁, f₂, f₃}) (h12 : f₁ ≠ f₂)
    (h13 : f₁ ≠ f₃) (h23 : f₂ ≠ f₃) (_hf₁ : G.neighborSet f₁ = {q, φ₁ 0})
    (_hf₂ : G.neighborSet f₂ = {q, φ₂ 0}) (_hf₃ : G.neighborSet f₃ = {q, φ₃ 0})
    (hq₁ : q ≠ φ₁ 0) (hq₂ : q ≠ φ₂ 0) (hq₃ : q ≠ φ₃ 0)
    (c : Sym2 V → Fin 3) (hc : IsGoodPartition G c) :
    ¬(ModeOne G c (φ₁ 0) f₁ y₁ ∧ ModeOne G c (φ₂ 0) f₂ y₂ ∧ ModeOne G c (φ₃ 0) f₃ y₃) := by
  rintro ⟨hm1, hm2, hm3⟩
  have hqf1 : G.Adj q f₁ := by change f₁ ∈ G.neighborSet q; rw [hq]; simp
  have hqf2 : G.Adj q f₂ := by change f₂ ∈ G.neighborSet q; rw [hq]; simp
  have hqf3 : G.Adj q f₃ := by change f₃ ∈ G.neighborSet q; rw [hq]; simp
  exact no_three_blocked hc hqf1 hqf2 hqf3 h12 h13 h23
    (fun h => modeOne_no_other_e1 h₁ hc hm1 hq₁ h.symm)
    (fun h => modeOne_no_other_e1 h₂ hc hm2 hq₂ h.symm)
    (fun h => modeOne_no_other_e1 h₃ hc hm3 hq₃ h.symm)
    (modeOne_not_iso0 hm1) (modeOne_not_iso0 hm2)

end ReadabilityThreeBipartiteNpComplete
