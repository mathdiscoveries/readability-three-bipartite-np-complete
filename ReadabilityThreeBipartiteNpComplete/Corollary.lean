/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Padding
public import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-! Arithmetic for Corollary 2. `CFH.sat_iff_readability_of` translates correctness of the
reduction into a test for satisfiability using readability. `CFH.gap_one_sided_of` and
`CFH.gap_two_sided_of` give the gap estimates for any proposition `P` equivalent to `r ≤ 3`
with `r : ℕ`. `Gadget/Reduction.lean` applies these lemmas to the reduction graph, and
`Main.lean` exports the results. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete

namespace CFH

/-- `r ≤ 3` decides `Sat`, once the reduction is correct. -/
theorem sat_iff_readability_of {Φ : CNF3} {g : ℕ} {side : Fin (redCode Φ g).1 → Bool}
    (hS : Sat Φ ↔ ReadLe (red Φ g) side 3) : Sat Φ ↔ readability (red Φ g) side ≤ 3 :=
  hS.trans (readLe_iff_readability_le_aux _ _ 3)

/-- One-sided output: `r ≤ A ≤ ρ r` with `ρ < 4/3`; `r ≤ 3` iff `A < 4`. -/
theorem gap_one_sided_of {P : Prop} {r : ℕ} (hP : P ↔ r ≤ 3) (ρ A : ℝ) (hρ : ρ < 4 / 3)
    (h₁ : (r : ℝ) ≤ A) (h₂ : A ≤ ρ * r) : P ↔ A < 4 := by
  rw [hP]
  constructor
  · intro hr
    have hr' : (r : ℝ) ≤ 3 := by exact_mod_cast hr
    have h0 : (0 : ℝ) ≤ r := Nat.cast_nonneg r
    rcases le_or_gt 0 ρ with h | h
    · have := mul_le_mul_of_nonneg_left hr' h
      linarith
    · nlinarith
  · intro hA
    have h : (r : ℝ) < 4 := lt_of_le_of_lt h₁ hA
    have : r < 4 := by exact_mod_cast h
    omega

/-- Two-sided output: `r / ρ ≤ A ≤ ρ r` with `0 < ρ`, `ρ² < 4/3`; `r ≤ 3` iff `A < 4 / ρ`. -/
theorem gap_two_sided_of {P : Prop} {r : ℕ} (hP : P ↔ r ≤ 3) (ρ A : ℝ) (h₀ : 0 < ρ)
    (hρ : ρ ^ 2 < 4 / 3) (h₁ : (r : ℝ) / ρ ≤ A) (h₂ : A ≤ ρ * r) : P ↔ A < 4 / ρ := by
  rw [hP]
  constructor
  · intro hr
    have hr' : (r : ℝ) ≤ 3 := by exact_mod_cast hr
    rw [lt_div_iff₀ h₀]
    have h3 : A * ρ ≤ ρ * r * ρ := mul_le_mul_of_nonneg_right h₂ h₀.le
    have h4 : ρ * r * ρ ≤ 3 * ρ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hr' (sq_nonneg ρ)
      nlinarith
    linarith
  · intro hA
    have h : (r : ℝ) / ρ < 4 / ρ := lt_of_le_of_lt h₁ hA
    rw [div_lt_div_iff_of_pos_right h₀] at h
    have : r < 4 := by exact_mod_cast h
    omega

end CFH

end ReadabilityThreeBipartiteNpComplete
