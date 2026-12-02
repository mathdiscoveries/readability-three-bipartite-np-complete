/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Defs

set_option autoImplicit false

/-! The Boolean overlap test `overlapsB` decides `Overlaps`, and the certificate check
`certCheck` decides "`ℓ` is an overlap labeling by strings of length at most 3". -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete

/-- `overlapsB` decides `Overlaps`: an overlap of length `i + 1` is the last `i + 1` symbols of
`x`, equal to the first `i + 1` symbols of `y`. -/
theorem overlapsB_iff_aux (x y : List ℕ) : overlapsB x y = true ↔ Overlaps x y := by
  unfold overlapsB Overlaps
  simp only [List.any_eq_true, List.mem_range, beq_iff_eq]
  constructor
  · rintro ⟨i, hi, h⟩
    refine ⟨y.take (i + 1), ?_, ?_, List.take_prefix _ _⟩
    · intro h0
      have := congrArg List.length h0
      simp only [List.length_take, List.length_nil] at this
      omega
    · rw [← h]
      exact List.drop_suffix _ _
  · rintro ⟨z, hz, hsx, hpy⟩
    have hlx := hsx.length_le
    have hly := hpy.length_le
    have hz0 : z.length ≠ 0 := fun h => hz (List.eq_nil_of_length_eq_zero h)
    refine ⟨z.length - 1, by omega, ?_⟩
    have e1 : z.length - 1 + 1 = z.length := by omega
    rw [e1, ← List.suffix_iff_eq_drop.mp hsx, ← List.prefix_iff_eq_take.mp hpy]

/-- One entry of the certificate check, read as a proposition. -/
theorem cert_entry_iff (a b c : Bool) (p : Prop) [Decidable p] :
    (!(a == false && b == true) || (decide p == c)) = true ↔
      (a = false → b = true → (p ↔ c = true)) := by
  cases a <;> cases b <;> cases c <;> by_cases hp : p <;> simp [hp]

/-- The certificate check decides "`ℓ` is an overlap labeling by strings of length at most
3". -/
theorem certCheck_iff_aux (n : ℕ) (E : List (ℕ × ℕ)) (side : Fin n → Bool)
    (ℓ : Fin n → List ℕ) :
    certCheck n E side ℓ = true ↔
      IsLabeling (edgeGraph n E) side ℓ ∧ ∀ x, (ℓ x).length ≤ 3 := by
  unfold certCheck IsLabeling
  simp only [List.all_eq_true, List.mem_finRange, forall_const, Bool.and_eq_true,
    decide_eq_true_eq, cert_entry_iff, overlapsB_iff_aux]
  constructor
  · intro h
    exact ⟨fun u v => (h u).2 v, fun x => (h x).1⟩
  · rintro ⟨h1, h2⟩ u
    exact ⟨h2 u, h1 u⟩

end ReadabilityThreeBipartiteNpComplete
