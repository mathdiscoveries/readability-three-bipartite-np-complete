/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Gadget.Occ
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-! The size of `G(Φ)`: `N ≤ 4m + n·94·2^D + 44k·3m` with `n ≤ 3m` variables, `2^D ≤ 6m` and
`8k ≤ g + 7`, so `N ≤ 2000·m·(m + g)`. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete.Red

open ReadabilityThreeBipartiteNpComplete

theorem fsz_add (d : ℕ) : fsz d + 45 = 45 * 2 ^ d := by
  induction d with
  | zero => rfl
  | succ d ih => rw [fsz, pow_succ]; omega

theorem llPre_le (k np a : ℕ) : llPre k np a ≤ 44 * k * np + 2 * a := by
  unfold llPre
  have : 44 * k * min a np ≤ 44 * k * np := Nat.mul_le_mul_left _ (min_le_right _ _)
  omega

theorem vszv_le (D k : ℕ) (occ : List (Lit × ℕ)) (i : ℕ) :
    vszv D k occ i ≤
      94 * 2 ^ D + 44 * k * ((portsOf occ (i, true)).length + (portsOf occ (i, false)).length) := by
  have h1 := llPre_le k (portsOf occ (i, true)).length (2 ^ D)
  have h2 := llPre_le k (portsOf occ (i, false)).length (2 ^ D)
  have h3 := fsz_add D
  rw [Nat.mul_add]
  unfold vszv
  omega

theorem sum_vszv_le (D k : ℕ) (occ : List (Lit × ℕ)) (L : List ℕ) :
    (L.map (vszv D k occ)).sum ≤ L.length * (94 * 2 ^ D) +
      44 * k * (L.map fun i => (portsOf occ (i, true)).length +
        (portsOf occ (i, false)).length).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    have := vszv_le D k occ a
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.succ_mul, Nat.mul_add] at *
    omega

theorem foldr_max_le (L : List ℕ) (B : ℕ) (h : ∀ x ∈ L, x ≤ B) : L.foldr max 0 ≤ B := by
  induction L with
  | nil => exact Nat.zero_le _
  | cons a L ih =>
    exact max_le (h a (List.mem_cons_self ..)) (ih fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem maxOcc_le (Φ : CNF3) : maxOcc Φ ≤ 3 * Φ.length := by
  apply foldr_max_le
  intro x hx
  obtain ⟨l, -, rfl⟩ := List.mem_map.1 hx
  rw [← length_flatMap_lits]
  exact List.count_le_length

theorem pow_depth_le (Φ : CNF3) (hm : 1 ≤ Φ.length) : 2 ^ depth Φ ≤ 6 * Φ.length := by
  have hM := maxOcc_le Φ
  unfold depth
  by_cases h : maxOcc Φ ≤ 1
  · rw [Nat.clog_of_right_le_one h]
    simp
    omega
  · have hc := Nat.clog_pos (b := 2) (by norm_num) (by omega : 1 < maxOcc Φ)
    have hp := Nat.pow_pred_clog_lt_self (b := 2) (by norm_num) (by omega : 1 < maxOcc Φ)
    rw [max_eq_right (by omega : 1 ≤ Nat.clog 2 (maxOcc Φ))]
    have : 2 ^ Nat.clog 2 (maxOcc Φ) = 2 * 2 ^ (Nat.clog 2 (maxOcc Φ)).pred := by
      rw [← pow_succ', show (Nat.clog 2 (maxOcc Φ)).pred + 1 = Nat.clog 2 (maxOcc Φ) by
        rw [Nat.pred_eq_sub_one]; omega]
    omega

theorem sum_ports_le (Φ : CNF3) :
    ((vars Φ).map fun i => (portsOf (occL Φ 0) (i, true)).length +
      (portsOf (occL Φ 0) (i, false)).length).sum ≤ 3 * Φ.length := by
  simp only [length_portsOf]
  rw [← length_flatMap_lits]
  exact sum_count_le _ (vars_nodup Φ) _

end ReadabilityThreeBipartiteNpComplete.Red

namespace ReadabilityThreeBipartiteNpComplete

open Red

theorem GPhi_size_aux (Φ : CNF3) (g : ℕ) :
    (gadgetCode Φ (padK g)).1 ≤ 2000 * Φ.length * (Φ.length + g) := by
  rcases Nat.eq_zero_or_pos Φ.length with hm | hm
  · rw [List.length_eq_zero_iff.1 hm, (gadgetCode_spec [] (padK g)).1]
    simp [vars]
  have hN := (gadgetCode_spec Φ (padK g)).1
  have hs := sum_vszv_le (depth Φ) (padK g) (occL Φ 0) (vars Φ)
  have hc := sum_ports_le Φ
  have hv := length_vars_le Φ
  have hp := pow_depth_le Φ hm
  have hk : 8 * padK g ≤ g + 7 := by unfold padK; omega
  set m := Φ.length
  set k := padK g
  have e1 : (vars Φ).length * (94 * 2 ^ depth Φ) ≤ 3 * m * (94 * (6 * m)) :=
    Nat.mul_le_mul hv (Nat.mul_le_mul_left _ hp)
  have e2 : 44 * k * ((vars Φ).map fun i => (portsOf (occL Φ 0) (i, true)).length +
      (portsOf (occL Φ 0) (i, false)).length).sum ≤ 44 * k * (3 * m) :=
    Nat.mul_le_mul_left _ hc
  have e3 : 8 * k * m ≤ (g + 7) * m := Nat.mul_le_mul_right _ hk
  have : (gadgetCode Φ k).1 ≤ 4 * m + 3 * m * (94 * (6 * m)) + 44 * k * (3 * m) := by omega
  nlinarith

end ReadabilityThreeBipartiteNpComplete
