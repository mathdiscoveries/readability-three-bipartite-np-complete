/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Gadget.Embed

set_option autoImplicit false

/-! Soundness half of `G(Φ)`: given a partition `c` of `GG Φ k` (`k ≥ 1`) with conditions
(1)-(4) (and the gadget lemmas `inverter`, `fanout_one`, `clause_sound`), extract a satisfying
assignment of `Φ` (`GG_sat_of_goodPartition`). -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete.Red

open ReadabilityThreeBipartiteNpComplete SimpleGraph

/-- Uniform second outside neighbour of wire node `.wh p s t i`: either `.u p s t (i + 1)` or
its target clause port `.port j r`. -/
def whOut (Φ : CNF3) (k p : ℕ) (s : Bool) (t i j r : ℕ) : VA :=
  if i + 1 < 2 * k then .u p s t (i + 1) else .port j r

theorem whOut_valid (Φ : CNF3) (k p : ℕ) (s : Bool) (t i j r : ℕ)
    (hp : p < nvar Φ) (ht : t < np Φ p s) (hj : j < Φ.length) (hr : r < 3) :
    Valid Φ k (whOut Φ k p s t i j r) := by
  unfold whOut
  split_ifs with h
  · exact ⟨hp, ht, h⟩
  · exact ⟨hj, hr⟩

theorem node_wh (Φ : CNF3) (k p : ℕ) (s : Bool) (t i j r : ℕ)
    (hp : p < nvar Φ) (ht : t < np Φ p s) (hi : i < 2 * k)
    (hj : j < Φ.length) (hr : r < 3) (hP : (PL Φ p s)[t]? = some (4 * j + 1 + r)) :
    IsG53Node (GG Φ k) (g53Emb Φ k (.wh p s t i) (nvalid_wh hp ht hi))
      (vfin Φ k (.u p s t i) (valid_u hp ht hi))
      (vfin Φ k (whOut Φ k p s t i j r) (whOut_valid Φ k p s t i j r hp ht hj hr)) := by
  by_cases hlt : i + 1 < 2 * k
  · have heq : vfin Φ k (whOut Φ k p s t i j r) (whOut_valid Φ k p s t i j r hp ht hj hr) =
        vfin Φ k (.u p s t (i + 1)) (valid_u hp ht hlt) := (vfin_inj Φ k _ _).2 (by simp [whOut, hlt])
    rw [heq]
    exact node_wh_mid Φ k p s t i hp ht hlt
  · have hiEq : i + 1 = 2 * k := by omega
    have heq : vfin Φ k (whOut Φ k p s t i j r) (whOut_valid Φ k p s t i j r hp ht hj hr) =
        vfin Φ k (.port j r) (valid_port hj hr) := (vfin_inj Φ k _ _).2 (by simp [whOut, hlt])
    rw [heq]
    exact node_wh_last Φ k p s t i j r hp ht hiEq hj hr hP

/-- Soundness of `GG Φ k` (`k ≥ 1`), parameterized by the three gadget lemmas `inverter`,
`fanout_one`, and `clause_sound`. -/
theorem GG_sat_of_goodPartition (Φ : CNF3) (k : ℕ) (hk : 0 < k)
    (c : Sym2 (Fin (gadgetCode Φ k).1) → Fin 3) (hc : IsGoodPartition (GG Φ k) c)
    (hinv : ∀ (φ₁ φ₂ : Fin (G53.n + 1) → Fin (gadgetCode Φ k).1) (f x₁ x₂),
      IsG53Node (GG Φ k) φ₁ f x₁ → IsG53Node (GG Φ k) φ₂ f x₂ → φ₁ 0 ≠ φ₂ 0 →
      (GG Φ k).neighborSet f = {φ₁ 0, φ₂ 0} →
      (ModeOne (GG Φ k) c (φ₁ 0) f x₁ ↔ ¬ModeOne (GG Φ k) c (φ₂ 0) f x₂))
    (hfan : ∀ (φ₀ φL φR : Fin (G53.n + 1) → Fin (gadgetCode Φ k).1) (z fL fR x₀ yL yR),
      IsFanout (GG Φ k) φ₀ φL φR z fL fR x₀ yL yR →
      ModeOne (GG Φ k) c (φ₀ 0) z x₀ →
      ModeOne (GG Φ k) c (φL 0) fL yL ∧ ModeOne (GG Φ k) c (φR 0) fR yR)
    (hclause : ∀ (φ₁ φ₂ φ₃ : Fin (G53.n + 1) → Fin (gadgetCode Φ k).1)
      (q f₁ f₂ f₃ y₁ y₂ y₃),
      IsG53Node (GG Φ k) φ₁ f₁ y₁ → IsG53Node (GG Φ k) φ₂ f₂ y₂ →
      IsG53Node (GG Φ k) φ₃ f₃ y₃ → (GG Φ k).neighborSet q = {f₁, f₂, f₃} →
      f₁ ≠ f₂ → f₁ ≠ f₃ → f₂ ≠ f₃ →
      (GG Φ k).neighborSet f₁ = {q, φ₁ 0} → (GG Φ k).neighborSet f₂ = {q, φ₂ 0} →
      (GG Φ k).neighborSet f₃ = {q, φ₃ 0} →
      q ≠ φ₁ 0 → q ≠ φ₂ 0 → q ≠ φ₃ 0 →
      ¬(ModeOne (GG Φ k) c (φ₁ 0) f₁ y₁ ∧ ModeOne (GG Φ k) c (φ₂ 0) f₂ y₂ ∧
        ModeOne (GG Φ k) c (φ₃ 0) f₃ y₃)) :
    Sat Φ := by
  classical
  let Mtr : ∀ (p : ℕ) (hp : p < nvar Φ) (s : Bool) (d x : ℕ) (hd : d ≤ depth Φ) (hx : x < 2 ^ d),
      Prop := fun p hp s d x hd hx =>
    ModeOne (GG Φ k) c (g53Emb Φ k (.tr p s d x) (nvalid_tr hp hd hx) 0)
      (vfin Φ k (trIn p s d x) (trIn_valid Φ k p s d x hp hd hx))
      (vfin Φ k (trOut Φ p s d x) (trOut_valid Φ k hk p s d x hp hd hx))
  let Mwh : ∀ (p : ℕ) (hp : p < nvar Φ) (s : Bool) (t : ℕ) (ht : t < np Φ p s)
      (i : ℕ) (hi : i < 2 * k) (j : ℕ) (hj : j < Φ.length) (r : ℕ) (hr : r < 3), Prop :=
    fun p hp s t ht i hi j hj r hr =>
    ModeOne (GG Φ k) c (g53Emb Φ k (.wh p s t i) (nvalid_wh hp ht hi) 0)
      (vfin Φ k (.u p s t i) (valid_u hp ht hi))
      (vfin Φ k (whOut Φ k p s t i j r) (whOut_valid Φ k p s t i j r hp ht hj hr))
  -- Assignment: `α v = true` iff the `true`-hub of `v` is NOT in mode 1.
  let α : ℕ → Bool := fun v =>
    if h : ∃ p : Fin (vars Φ).length, (vars Φ)[p] = v then
      decide (¬Mtr (Classical.choose h).1 (Classical.choose h).2 true 0 0 (Nat.zero_le _) (by simp))
    else false
  -- Step 1: at variable `p`, `α (vr Φ p) ≠ s` forces the `s`-hub into mode 1.
  have hhub : ∀ (p : ℕ) (hp : p < nvar Φ) (s : Bool),
      α (vr Φ p) ≠ s → Mtr p hp s 0 0 (Nat.zero_le _) (by simp) := by
    intro p hp s hne
    have hex : ∃ p' : Fin (vars Φ).length, (vars Φ)[p'] = vr Φ p :=
      ⟨⟨p, hp⟩, (vr_eq Φ p hp).symm⟩
    have hch : Classical.choose hex = ⟨p, hp⟩ := by
      have hspec := Classical.choose_spec hex
      have hval : (vars Φ)[(Classical.choose hex).1] = (vars Φ)[p] := hspec.trans (vr_eq Φ p hp)
      exact Fin.ext ((List.Nodup.getElem_inj_iff (vars_nodup Φ)).1 hval)
    have hαp : α (vr Φ p) = decide (¬Mtr p hp true 0 0 (Nat.zero_le _) (by simp)) := by
      simp only [α, hex, ↓reduceDIte]
      generalize Classical.choose hex = q at hch ⊢
      subst hch
      rfl
    have hinv_hub : Mtr p hp true 0 0 (Nat.zero_le _) (by simp) ↔
        ¬Mtr p hp false 0 0 (Nat.zero_le _) (by simp) := by
      refine hinv _ _ (vfin Φ k (.f0 p) (valid_f0 hp)) _ _
        (node_tr Φ k hk p true 0 0 hp (Nat.zero_le _) (by simp))
        (node_tr Φ k hk p false 0 0 hp (Nat.zero_le _) (by simp))
        (by intro h; rw [g53Emb_zero, g53Emb_zero, vfin_inj] at h; cases h)
        (neighborSet_f0 Φ k p hp)
    cases s
    · -- `s = false`, so `α (vr Φ p) = true`, so `¬Mtr true`, so `Mtr false`
      have ht : α (vr Φ p) = true := by cases h1 : α (vr Φ p) <;> simp_all
      rw [hαp, decide_eq_true_eq] at ht
      by_contra hnf
      exact ht (hinv_hub.2 hnf)
    · -- `s = true`, so `α (vr Φ p) = false`, so `Mtr true`
      have hf : α (vr Φ p) = false := by cases h1 : α (vr Φ p) <;> simp_all
      rw [hαp, decide_eq_false_iff_not] at hf
      exact Classical.not_not.1 hf
  -- Step 2: fan-out propagates mode 1 down the entire tree to every node `(d, x)`.
  have htree : ∀ (p : ℕ) (hp : p < nvar Φ) (s : Bool) (d : ℕ) (hd : d ≤ depth Φ)
      (x : ℕ) (hx : x < 2 ^ d),
      Mtr p hp s 0 0 (Nat.zero_le _) (by simp) → Mtr p hp s d x hd hx := by
    intro p hp s d
    induction d with
    | zero =>
      intro _ x hx hm
      have hx0 : x = 0 := by simpa using hx
      subst hx0; exact hm
    | succ d ih =>
      intro hd x hx hm
      have hd' : d < depth Φ := by omega
      have hx' : x / 2 < 2 ^ d := by rw [pow_succ_two] at hx; omega
      have hpar := ih hd'.le (x / 2) hx' hm
      have hout : vfin Φ k (trOut Φ p s d (x / 2))
          (trOut_valid Φ k hk p s d (x / 2) hp hd'.le hx') =
          vfin Φ k (.z p s d (x / 2)) (valid_z hp hd' hx') :=
        (vfin_inj Φ k _ _).2 (by simp [trOut, hd'])
      have hpar' : ModeOne (GG Φ k) c (g53Emb Φ k (.tr p s d (x / 2)) (nvalid_tr hp hd'.le hx') 0)
          (vfin Φ k (.z p s d (x / 2)) (valid_z hp hd' hx'))
          (vfin Φ k (trIn p s d (x / 2)) (trIn_valid Φ k p s d (x / 2) hp hd'.le hx')) := by
        rw [← hout]; exact modeOne_symm hpar
      obtain ⟨hL, hR⟩ := hfan _ _ _ _ _ _ _ _ _ (isFanout_tr Φ k hk p s d (x / 2) hp hd' hx') hpar'
      rcases Nat.mod_two_eq_zero_or_one x with hmod | hmod
      · have hxEq : 2 * (x / 2) = x := by omega
        have hin : vfin Φ k (trIn p s (d + 1) x) (trIn_valid Φ k p s (d + 1) x hp hd hx) =
            vfin Φ k (.f p s d (x / 2) 0) (valid_f hp hd' hx' (by omega)) :=
          (vfin_inj Φ k _ _).2 (by simp [trIn, hmod])
        have h1 : g53Emb Φ k (.tr p s (d + 1) (2 * (x / 2)))
            (nvalid_tr hp hd (by rw [pow_succ_two]; omega)) 0 =
            g53Emb Φ k (.tr p s (d + 1) x) (nvalid_tr hp hd hx) 0 := by
          rw [g53Emb_zero, g53Emb_zero, vfin_inj]; simp [hxEq]
        have h2 : vfin Φ k (trOut Φ p s (d + 1) (2 * (x / 2)))
            (trOut_valid Φ k hk p s (d + 1) (2 * (x / 2)) hp hd (by rw [pow_succ_two]; omega)) =
            vfin Φ k (trOut Φ p s (d + 1) x) (trOut_valid Φ k hk p s (d + 1) x hp hd hx) :=
          (vfin_inj Φ k _ _).2 (by rw [hxEq])
        change ModeOne _ _ _ _ _
        rw [hin, ← h1, ← h2]
        exact hL
      · have hxEq : 2 * (x / 2) + 1 = x := by omega
        have hin : vfin Φ k (trIn p s (d + 1) x) (trIn_valid Φ k p s (d + 1) x hp hd hx) =
            vfin Φ k (.f p s d (x / 2) 1) (valid_f hp hd' hx' le_rfl) :=
          (vfin_inj Φ k _ _).2 (by simp [trIn, hmod])
        have h1 : g53Emb Φ k (.tr p s (d + 1) (2 * (x / 2) + 1))
            (nvalid_tr hp hd (by rw [pow_succ_two]; omega)) 0 =
            g53Emb Φ k (.tr p s (d + 1) x) (nvalid_tr hp hd hx) 0 := by
          rw [g53Emb_zero, g53Emb_zero, vfin_inj]; simp [hxEq]
        have h2 : vfin Φ k (trOut Φ p s (d + 1) (2 * (x / 2) + 1))
            (trOut_valid Φ k hk p s (d + 1) (2 * (x / 2) + 1) hp hd (by rw [pow_succ_two]; omega)) =
            vfin Φ k (trOut Φ p s (d + 1) x) (trOut_valid Φ k hk p s (d + 1) x hp hd hx) :=
          (vfin_inj Φ k _ _).2 (by rw [hxEq])
        change ModeOne _ _ _ _ _
        rw [hin, ← h1, ← h2]
        exact hR
  -- Step 3: wire inverter chain flips mode at every step `i < 2 * k`.
  have hwire : ∀ (p : ℕ) (hp : p < nvar Φ) (s : Bool) (t : ℕ) (ht : t < np Φ p s)
      (j : ℕ) (hj : j < Φ.length) (r : ℕ) (hr : r < 3)
      (hP : (PL Φ p s)[t]? = some (4 * j + 1 + r))
      (i : ℕ) (hi : i < 2 * k),
      (if i % 2 = 0 then ¬Mwh p hp s t ht i hi j hj r hr
       else Mwh p hp s t ht i hi j hj r hr) ↔
      Mtr p hp s (depth Φ) t le_rfl (lt_of_lt_of_le ht (np_le Φ p s)) := by
    intro p hp s t ht j hj r hr hP i
    induction i with
    | zero =>
      intro hi
      simp only [Nat.zero_mod, ↓reduceIte]
      have hout : vfin Φ k (trOut Φ p s (depth Φ) t)
          (trOut_valid Φ k hk p s (depth Φ) t hp le_rfl (lt_of_lt_of_le ht (np_le Φ p s))) =
          vfin Φ k (.u p s t 0) (valid_u hp ht hi) :=
        (vfin_inj Φ k _ _).2 (by simp [trOut, ht])
      have hnt := isG53Node_symm (node_tr Φ k hk p s (depth Φ) t hp le_rfl
        (lt_of_lt_of_le ht (np_le Φ p s)))
      rw [hout] at hnt
      have h0 := hinv _ _ (vfin Φ k (.u p s t 0) (valid_u hp ht hi)) _ _ hnt
        (node_wh Φ k p s t 0 j r hp ht hi hj hr hP)
        (by intro h; rw [g53Emb_zero, g53Emb_zero, vfin_inj] at h; cases h)
        (neighborSet_u0 Φ k hk p s t hp ht)
      have hsym : Mtr p hp s (depth Φ) t le_rfl (lt_of_lt_of_le ht (np_le Φ p s)) ↔
          ModeOne (GG Φ k) c
            (g53Emb Φ k (.tr p s (depth Φ) t) (nvalid_tr hp le_rfl (lt_of_lt_of_le ht (np_le Φ p s))) 0)
            (vfin Φ k (.u p s t 0) (valid_u hp ht hi))
            (vfin Φ k (trIn p s (depth Φ) t)
              (trIn_valid Φ k p s (depth Φ) t hp le_rfl (lt_of_lt_of_le ht (np_le Φ p s)))) := by
        rw [← hout]; exact ⟨modeOne_symm, modeOne_symm⟩
      rw [hsym, h0]
    | succ i ih =>
      intro hi
      have hi' : i < 2 * k := by omega
      have hout : vfin Φ k (whOut Φ k p s t i j r) (whOut_valid Φ k p s t i j r hp ht hj hr) =
          vfin Φ k (.u p s t (i + 1)) (valid_u hp ht hi) :=
        (vfin_inj Φ k _ _).2 (by simp [whOut, hi])
      have hnw := isG53Node_symm (node_wh Φ k p s t i j r hp ht hi' hj hr hP)
      rw [hout] at hnw
      have hstep := hinv _ _ (vfin Φ k (.u p s t (i + 1)) (valid_u hp ht hi)) _ _ hnw
        (node_wh Φ k p s t (i + 1) j r hp ht hi hj hr hP)
        (by intro h; rw [g53Emb_zero, g53Emb_zero, vfin_inj] at h; cases h)
        (neighborSet_uS Φ k p s t i hp ht hi)
      have hsym : Mwh p hp s t ht i hi' j hj r hr ↔
          ModeOne (GG Φ k) c (g53Emb Φ k (.wh p s t i) (nvalid_wh hp ht hi') 0)
            (vfin Φ k (.u p s t (i + 1)) (valid_u hp ht hi))
            (vfin Φ k (.u p s t i) (valid_u hp ht hi')) := by
        rw [← hout]; exact ⟨modeOne_symm, modeOne_symm⟩
      have hflip : Mwh p hp s t ht i hi' j hj r hr ↔ ¬Mwh p hp s t ht (i + 1) hi j hj r hr := by
        rw [hsym, hstep]
      have hih := ih hi'
      by_cases hev : i % 2 = 0
      · have hodd : (i + 1) % 2 ≠ 0 := by omega
        simp only [hev, hodd, ↓reduceIte] at hih ⊢
        rw [← hih, hflip, Classical.not_not]
      · have hev' : (i + 1) % 2 = 0 := by omega
        simp only [hev, hev', ↓reduceIte] at hih ⊢
        rw [← hih, hflip]
  -- Step 4: every clause of `Φ` is satisfied by `α` (using `clause_sound`).
  refine ⟨α, fun C hC => ?_⟩
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
  by_contra hunsat
  have hfalse : ∀ r < 3, α (litAt Φ j r).1 ≠ (litAt Φ j r).2 := by
    intro r hr htrue
    apply hunsat
    refine ⟨litAt Φ j r, ?_, htrue⟩
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl <;> simp [litAt, List.getD_eq_getElem?_getD, hj, Clause.lits]
  -- Extract the three wired last nodes for ports 0, 1, 2 of clause `j`.
  have hport_mode : ∀ r (hr : r < 3),
      ∃ (φ : Fin (G53.n + 1) → Fin (gadgetCode Φ k).1) (y : Fin (gadgetCode Φ k).1),
        IsG53Node (GG Φ k) φ (vfin Φ k (.port j r) (valid_port hj hr)) y ∧
        (GG Φ k).neighborSet (vfin Φ k (.port j r) (valid_port hj hr)) =
          {vfin Φ k (.q j) (valid_q hj), φ 0} ∧
        vfin Φ k (.q j) (valid_q hj) ≠ φ 0 ∧
        ModeOne (GG Φ k) c (φ 0) (vfin Φ k (.port j r) (valid_port hj hr)) y := by
    intro r hr
    obtain ⟨p, hp, s, t, ht, hvr, hs, hP⟩ := port_exists Φ j r hj hr
    have hne : α (vr Φ p) ≠ s := by rw [hvr, hs]; exact hfalse r hr
    have hleaf := htree p hp s (depth Φ) le_rfl t (lt_of_lt_of_le ht (np_le Φ p s))
      (hhub p hp s hne)
    have hlast := hwire p hp s t ht j hj r hr hP (2 * k - 1) (by omega)
    have hodd : (2 * k - 1) % 2 ≠ 0 := by omega
    simp only [hodd, ↓reduceIte] at hlast
    have hmwh := hlast.2 hleaf
    have hout : vfin Φ k (whOut Φ k p s t (2 * k - 1) j r)
        (whOut_valid Φ k p s t (2 * k - 1) j r hp ht hj hr) =
        vfin Φ k (.port j r) (valid_port hj hr) :=
      (vfin_inj Φ k _ _).2 (by simp [whOut, show ¬(2 * k - 1 + 1 < 2 * k) by omega])
    refine ⟨g53Emb Φ k (.wh p s t (2 * k - 1)) (nvalid_wh hp ht (by omega)),
      vfin Φ k (.u p s t (2 * k - 1)) (valid_u hp ht (by omega)), ?_,
      neighborSet_port Φ k hk j r p s t hj hr hp ht hP, ?_, ?_⟩
    · exact isG53Node_symm (node_wh_last Φ k p s t (2 * k - 1) j r hp ht (by omega) hj hr hP)
    · intro h; rw [g53Emb_zero, vfin_inj] at h; cases h
    · rw [← hout]; exact modeOne_symm hmwh
  obtain ⟨φ₀, y₀, hn₀, hf₀, hq₀, hm₀⟩ := hport_mode 0 (by omega)
  obtain ⟨φ₁, y₁, hn₁, hf₁, hq₁, hm₁⟩ := hport_mode 1 (by omega)
  obtain ⟨φ₂, y₂, hn₂, hf₂, hq₂, hm₂⟩ := hport_mode 2 (by omega)
  exact hclause φ₀ φ₁ φ₂ (vfin Φ k (.q j) (valid_q hj))
    (vfin Φ k (.port j 0) (valid_port hj (by omega)))
    (vfin Φ k (.port j 1) (valid_port hj (by omega)))
    (vfin Φ k (.port j 2) (valid_port hj (by omega))) y₀ y₁ y₂
    hn₀ hn₁ hn₂ (neighborSet_q Φ k j hj)
    (by intro h; rw [vfin_inj] at h; cases h)
    (by intro h; rw [vfin_inj] at h; cases h)
    (by intro h; rw [vfin_inj] at h; cases h)
    hf₀ hf₁ hf₂ hq₀ hq₁ hq₂ ⟨hm₀, hm₁, hm₂⟩

end ReadabilityThreeBipartiteNpComplete.Red
