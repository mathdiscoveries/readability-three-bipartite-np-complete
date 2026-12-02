/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Connectify
public import ReadabilityThreeBipartiteNpComplete.Corollary
public import ReadabilityThreeBipartiteNpComplete.Gadget.Bipartite
public import ReadabilityThreeBipartiteNpComplete.Gadget.Connected
public import ReadabilityThreeBipartiteNpComplete.Gadget.Structure
public import ReadabilityThreeBipartiteNpComplete.Gadget.NotReadTwo
public import ReadabilityThreeBipartiteNpComplete.Gadget.Complete
public import ReadabilityThreeBipartiteNpComplete.Gadget.Sound
public import ReadabilityThreeBipartiteNpComplete.Gadget.Size
public import ReadabilityThreeBipartiteNpComplete.Gadgets
public import ReadabilityThreeBipartiteNpComplete.Theorem1Nec
import Mathlib.Tactic.Linarith

set_option autoImplicit false

/-! Correctness of `G(Φ)` (`GPhi_sat_iff_aux`), Theorem 2's reduction (`reduction_aux`), and
Corollary 2 (`sat_iff_readability_le_three_aux`, `gap_one_sided_aux`, `gap_two_sided_aux`). -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete

open Red

/-- Correctness of the reduction: `r(G(Φ)) ≤ 3` iff `Φ` is satisfiable. -/
theorem GPhi_sat_iff_aux (Φ : CNF3) (g : ℕ) (hg : 8 ≤ g)
    (side : Fin (gadgetCode Φ (padK g)).1 → Bool) (hb : IsBip (GPhi Φ g) side) :
    Sat Φ ↔ ReadLe (GPhi Φ g) side 3 := by
  have hk : 0 < padK g := by unfold padK; omega
  have ⟨ht, _, hgir⟩ := GPhi_structure_aux Φ g hg side hb
  have h8 : (8 : ℕ∞) ≤ (GPhi Φ g).egirth := le_trans (by exact_mod_cast hg) hgir
  rw [thm1_aux (GPhi Φ g) side hb ht h8]
  constructor
  · exact GG_goodPartition_of_sat Φ (padK g) hk
  · rintro ⟨c, hc⟩
    exact GG_sat_of_goodPartition Φ (padK g) hk c hc
      (fun φ₁ φ₂ f x₁ x₂ h₁ h₂ hne hf => inverter_aux _ φ₁ φ₂ f x₁ x₂ h₁ h₂ hne hf c hc)
      (fun φ₀ φL φR z fL fR x₀ yL yR h h₀ => fanout_one_aux _ φ₀ φL φR z fL fR x₀ yL yR h c hc h₀)
      (fun φ₁ φ₂ φ₃ q f₁ f₂ f₃ y₁ y₂ y₃ h₁ h₂ h₃ hq h12 h13 h23 hf₁ hf₂ hf₃ hq₁ hq₂ hq₃ =>
        clause_sound_aux _ φ₁ φ₂ φ₃ q f₁ f₂ f₃ y₁ y₂ y₃ h₁ h₂ h₃ hq h12 h13 h23 hf₁ hf₂ hf₃
          hq₁ hq₂ hq₃ c hc)

/-- Theorem 2, reduction half. -/
theorem reduction_aux (Φ : CNF3) (hΦ : Φ ≠ []) (g : ℕ) (hg : 8 ≤ g) :
    (red Φ g).Connected ∧ (∃ side, IsBip (red Φ g) side) ∧
    (∀ side, IsBip (red Φ g) side →
      TwinFree (red Φ g) side ∧ MaxDegreeLe (red Φ g) 4 ∧ (g : ℕ∞) ≤ (red Φ g).egirth ∧
      (Sat Φ ↔ ReadLe (red Φ g) side 3) ∧ ¬ReadLe (red Φ g) side 2) ∧
    (redCode Φ g).1 ≤ 32000 * Φ.length * (Φ.length + g) := by
  have hne : connectify Φ ≠ [] := by
    rw [connectify_eq]
    intro h
    exact hΦ (List.append_eq_nil_iff.1 h).1
  refine ⟨GPhi_connected_aux (connectify Φ) g (connectify_connected_aux Φ hΦ),
    GPhi_bipartite_aux (connectify Φ) g, fun side hb => ?_, ?_⟩
  · have ⟨ht, hd, hg'⟩ := GPhi_structure_aux (connectify Φ) g hg side hb
    exact ⟨ht, hd, hg',
      (connectify_sat_aux Φ).symm.trans (GPhi_sat_iff_aux (connectify Φ) g hg side hb),
      GPhi_not_readLe_two_aux (connectify Φ) hne g hg side hb⟩
  · have hsz := GPhi_size_aux (connectify Φ) g
    have hlen : (connectify Φ).length ≤ 4 * Φ.length := by
      rw [length_connectify]
      have := length_vars_le Φ
      omega
    set m := Φ.length
    set m' := (connectify Φ).length
    have h1 : 2000 * m' * (m' + g) ≤ 2000 * (4 * m) * (4 * m + g) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left _ hlen) (Nat.add_le_add_right hlen g)
    have h2 : 2000 * (4 * m) * (4 * m + g) ≤ 32000 * m * (m + g) := by nlinarith
    exact le_trans hsz (le_trans h1 h2)

/-- Computing `r` decides `READ≤3` on the reduction's graphs. -/
theorem sat_iff_readability_le_three_aux (Φ : CNF3) (g : ℕ) (hg : 8 ≤ g)
    (side : Fin (redCode Φ g).1 → Bool) (hb : IsBip (red Φ g) side) :
    Sat Φ ↔ readability (red Φ g) side ≤ 3 :=
  CFH.sat_iff_readability_of
    ((connectify_sat_aux Φ).symm.trans (GPhi_sat_iff_aux (connectify Φ) g hg side hb))

/-- Corollary 2, one-sided convention. -/
theorem gap_one_sided_aux (Φ : CNF3) (g : ℕ) (hg : 8 ≤ g) (side : Fin (redCode Φ g).1 → Bool)
    (hb : IsBip (red Φ g) side) (ρ A : ℝ) (hρ : ρ < 4 / 3)
    (h₁ : (readability (red Φ g) side : ℝ) ≤ A) (h₂ : A ≤ ρ * readability (red Φ g) side) :
    Sat Φ ↔ A < 4 :=
  CFH.gap_one_sided_of (sat_iff_readability_le_three_aux Φ g hg side hb) ρ A hρ h₁ h₂

/-- Corollary 2, two-sided convention. -/
theorem gap_two_sided_aux (Φ : CNF3) (g : ℕ) (hg : 8 ≤ g) (side : Fin (redCode Φ g).1 → Bool)
    (hb : IsBip (red Φ g) side) (ρ A : ℝ) (h₀ : 0 < ρ) (hρ : ρ ^ 2 < 4 / 3)
    (h₁ : (readability (red Φ g) side : ℝ) / ρ ≤ A) (h₂ : A ≤ ρ * readability (red Φ g) side) :
    Sat Φ ↔ A < 4 / ρ :=
  CFH.gap_two_sided_of (sat_iff_readability_le_three_aux Φ g hg side hb) ρ A h₀ hρ h₁ h₂

end ReadabilityThreeBipartiteNpComplete
