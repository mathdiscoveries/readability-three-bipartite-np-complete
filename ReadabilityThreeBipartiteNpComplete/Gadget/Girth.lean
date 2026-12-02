/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Gadget.Graph
public import ReadabilityThreeBipartiteNpComplete.Gadget.Walks

set_option autoImplicit false

/-! Girth of `G(Φ)`: for `g ≥ 8` (`k = padK g ≥ 1`), every cycle meets both a clause vertex
(potential `4k + 2`) and a zero-potential vertex, so its length is at least `8k + 4 ≥ g`. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete.Red

open ReadabilityThreeBipartiteNpComplete SimpleGraph

/-- Potential along the padding wires (for `k ≥ 1`): `4k + 2` at clause vertices, `4k + 1` at
ports, `2i + 1` at `uᵢ`, `2i + 2` at wire nodes `hᵢ`, and `0` everywhere else. -/
def pot (k : ℕ) : VA → ℕ
  | .q _ => 4 * k + 2
  | .port _ _ => 4 * k + 1
  | .u _ _ _ i => 2 * i + 1
  | .nd (.wh _ _ _ i) _ => 2 * i + 2
  | _ => 0

theorem pot_AE {Φ : CNF3} {k : ℕ} (hk : 0 < k) {α β : VA} (h : AE Φ k α β) :
    pot k α ≤ pot k β + 1 ∧ pot k β ≤ pot k α + 1 := by
  cases h with
  | cl _ _ _ _ => simp [pot]
  | hubT _ _ => simp [pot]
  | hubF _ _ => simp [pot]
  | node n _ _ _ _ => cases n <;> simp [pot]
  | jr _ _ _ _ _ _ _ => simp [pot]
  | jz _ _ _ _ _ _ _ _ _ => simp [pot]
  | jf _ _ _ _ _ _ _ _ _ _ _ => simp [pot]
  | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
  | wl _ _ _ _ _ _ _ _ => simp [pot]
  | wu _ _ _ _ _ _ _ => simp [pot]
  | wh _ _ _ _ _ _ _ => simp [pot]; omega
  | we _ _ _ i _ _ _ _ hi _ => simp [pot]; omega
  | ta _ _ _ _ _ _ _ _ => simp [pot]
  | tb _ _ _ _ _ _ => simp [pot]

theorem pot_adj {Φ : CNF3} {k : ℕ} (hk : 0 < k) {x y : Fin (gadgetCode Φ k).1}
    (h : (GG Φ k).Adj x y) : pot k (dec Φ k x.1) ≤ pot k (dec Φ k y.1) + 1 := by
  rcases (gg_adj_iff Φ k x y).1 h with h1 | h1
  · exact (pot_AE hk h1).1
  · exact (pot_AE hk h1).2

/-! ### Acyclicity outside clause vertices -/

def isQ : VA → Prop
  | .q _ => True
  | _ => False

def rk1Base (Φ : CNF3) (k : ℕ) : VA → ℕ
  | .q _ => 0
  | .f0 _ => 0
  | .nd (.tr _ _ d _) _ => 3 * d + 1
  | .z _ _ d _ => 3 * d + 2
  | .f _ _ d _ _ => 3 * d + 3
  | .ta _ _ _ => 3 * depth Φ + 2
  | .tb _ _ _ => 3 * depth Φ + 3
  | .u _ _ _ i => 3 * depth Φ + 2 + 2 * i
  | .nd (.wh _ _ _ i) _ => 3 * depth Φ + 3 + 2 * i
  | .port _ _ => 3 * depth Φ + 2 + 4 * k

def rk1 (Φ : CNF3) (k : ℕ) : VA → ℕ
  | .nd n o => 32 * rk1Base Φ k (.nd n 0) + o
  | α => 32 * rk1Base Φ k α

theorem rk1_AE_ne {Φ : CNF3} {k : ℕ} (hk : 0 < k) {α β : VA} (h : AE Φ k α β)
    (hα : ¬isQ α) : rk1 Φ k α ≠ rk1 Φ k β := by
  cases h with
  | cl _ _ _ _ => exact absurd trivial hα
  | hubT _ _ => simp [rk1, rk1Base]
  | hubF _ _ => simp [rk1, rk1Base]
  | node n a b _ hab =>
    have := (g53E_valid _ hab).2.2
    simp only [rk1]; omega
  | jr _ _ _ _ _ _ _ => simp [rk1, rk1Base]
  | jz _ _ _ _ _ _ _ _ _ => simp [rk1, rk1Base]
  | jf _ _ _ _ _ _ _ _ _ _ _ => simp [rk1, rk1Base]; omega
  | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
  | wl _ _ d _ _ _ hd _ => subst hd; simp [rk1, rk1Base]
  | wu _ _ _ _ _ _ _ => simp [rk1, rk1Base]
  | wh _ _ _ _ _ _ _ => simp [rk1, rk1Base]; omega
  | we _ _ _ i _ _ _ _ hi _ => simp [rk1, rk1Base]; omega
  | ta _ _ d _ _ hd _ _ => subst hd; simp [rk1, rk1Base]
  | tb _ _ _ _ _ _ => simp [rk1, rk1Base]

/-- Any `AE` edge `α → β` outside clause vertices with `rk1 β < rk1 α` must be `hubT`. -/
theorem rk1_AE_gt {Φ : CNF3} {k : ℕ} (hk : 0 < k) {α β : VA} (h : AE Φ k α β)
    (hα : ¬isQ α) (hlt : rk1 Φ k β < rk1 Φ k α) :
    ∃ p, α = .nd (.tr p true 0 0) 0 ∧ β = .f0 p := by
  cases h with
  | cl _ _ _ _ => exact absurd trivial hα
  | hubT p _ => exact ⟨p, rfl, rfl⟩
  | hubF _ _ => simp [rk1, rk1Base] at hlt
  | node n a b _ hab =>
    have := (g53E_valid _ hab).2.2
    simp only [rk1] at hlt; omega
  | jr _ _ _ _ _ _ _ => simp [rk1, rk1Base] at hlt
  | jz _ _ _ _ _ _ _ _ _ => simp [rk1, rk1Base] at hlt
  | jf _ _ _ _ _ _ _ _ _ _ _ => simp [rk1, rk1Base] at hlt; omega
  | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
  | wl _ _ d _ _ _ hd _ => subst hd; simp [rk1, rk1Base] at hlt
  | wu _ _ _ _ _ _ _ => simp [rk1, rk1Base] at hlt
  | wh _ _ _ _ _ _ _ => simp [rk1, rk1Base] at hlt; omega
  | we _ _ _ i _ _ _ _ hi _ => simp [rk1, rk1Base] at hlt; omega
  | ta _ _ d _ _ hd _ _ => subst hd; simp [rk1, rk1Base] at hlt
  | tb _ _ _ _ _ _ => simp [rk1, rk1Base] at hlt

/-- Every non-clause vertex has at most one lower `rk1`-neighbour outside clause vertices. -/
theorem rk1_lower_uniq {Φ : CNF3} {k : ℕ} (hk : 0 < k) {α β₁ β₂ : VA}
    (hαV : Valid Φ k α) (hα : ¬isQ α) (h1 : ¬isQ β₁) (h2 : ¬isQ β₂)
    (he₁ : AE Φ k α β₁ ∨ AE Φ k β₁ α) (he₂ : AE Φ k α β₂ ∨ AE Φ k β₂ α)
    (hl₁ : rk1 Φ k β₁ < rk1 Φ k α) (hl₂ : rk1 Φ k β₂ < rk1 Φ k α) : β₁ = β₂ := by
  -- Extract the canonical lower relation: either `α` is hubT's root (so `β = .f0 p`),
  -- or `AE β α` (and not `hubT`).
  have step : ∀ {β}, ¬isQ β → (AE Φ k α β ∨ AE Φ k β α) → rk1 Φ k β < rk1 Φ k α →
      (∃ p, α = .nd (.tr p true 0 0) 0 ∧ β = .f0 p) ∨ AE Φ k β α := by
    intro β _ he hlt
    rcases he with h | h
    · exact Or.inl (rk1_AE_gt hk h hα hlt)
    · exact Or.inr h
  rcases step h1 he₁ hl₁ with ⟨p, rfl, rfl⟩ | hba₁
  · rcases step h2 he₂ hl₂ with ⟨p', hp', rfl⟩ | hba₂
    · cases hp'; rfl
    · cases hba₂ with
      | node _ _ _ _ hab => exact absurd hab (g53E_zero_right _)
      | _ => nomatch ‹_›
  · rcases step h2 he₂ hl₂ with ⟨p', hp', rfl⟩ | hba₂
    · subst hp'
      cases hba₁ with
      | node _ _ _ _ hab => exact absurd hab (g53E_zero_right _)
      | _ => nomatch ‹_›
    · cases hba₁ with
      | cl _ _ _ _ => exact absurd trivial h1
      | hubT _ _ =>
        simp [rk1, rk1Base] at hl₁
      | hubF p _ =>
        cases hba₂ with
        | hubF _ _ => rfl
        | node _ _ _ _ hab => exact absurd hab (g53E_zero_right _)
      | node n a b _ hab =>
        cases hba₂ with
        | node _ a' _ _ hab' =>
          have e1 := g53E_parent (a, b) hab
          have e2 := g53E_parent (a', b) hab'
          dsimp only at e1 e2
          rw [e1, e2]
        | hubF _ _ => exact absurd hab (g53E_zero_right _)
        | jf _ _ _ _ _ _ _ _ _ _ _ => exact absurd hab (g53E_zero_right _)
        | wu _ _ _ _ _ _ _ => exact absurd hab (g53E_zero_right _)
      | jr p s d x _ _ _ =>
        cases hba₂ with
        | jr _ _ _ _ _ _ _ => rfl
      | jz p s d x b _ _ _ _ =>
        cases hba₂ with
        | jz _ _ _ _ _ _ _ _ _ => rfl
      | jf p s d x b y _ _ _ hb hy =>
        cases hba₂ with
        | jf _ _ _ x' b' _ _ _ _ hb' hy' =>
          have hxEq : x = x' := by omega
          have hbEq : b = b' := by omega
          subst hxEq hbEq; rfl
        | node _ _ _ _ hab => exact absurd hab (g53E_zero_right _)
      | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
      | wl p s d t _ _ hd _ =>
        subst hd
        cases hba₂ with
        | wl _ _ _ _ _ _ hd' _ => subst hd'; rfl
      | wu p s t i _ _ _ =>
        cases hba₂ with
        | wu _ _ _ _ _ _ _ => rfl
        | node _ _ _ _ hab => exact absurd hab (g53E_zero_right _)
      | wh p s t i _ _ _ =>
        cases hba₂ with
        | wh _ _ _ _ _ _ _ => rfl
      | we p s t i j r hp ht hi hP =>
        cases hba₂ with
        | cl _ _ _ _ => exact absurd trivial h2
        | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
        | we p' s' t' i' _ _ hp' ht' hi' hP' =>
          obtain ⟨hpEq, hsEq, htEq⟩ := port_unique Φ j r hαV.2 hp ht hP hp' ht' hP'
          have hiEq : i = i' := by omega
          subst hpEq hsEq htEq hiEq
          rfl
      | ta p s d t _ hd _ _ =>
        subst hd
        cases hba₂ with
        | ta _ _ _ _ _ hd' _ _ => subst hd'; rfl
      | tb p s t _ _ _ =>
        cases hba₂ with
        | tb _ _ _ _ _ _ => rfl

/-! ### Acyclicity on positive potential -/

def rk2Base (k : ℕ) : VA → ℕ
  | .q _ => 0
  | .port _ _ => 1
  | .nd (.wh _ _ _ i) _ => 4 * k - 2 * i
  | .u _ _ _ i => 4 * k - 2 * i + 1
  | _ => 0

def rk2 (k : ℕ) : VA → ℕ
  | .nd n o => 32 * rk2Base k (.nd n 0) + o
  | α => 32 * rk2Base k α

theorem rk2_AE_ne {Φ : CNF3} {k : ℕ} (hk : 0 < k) {α β : VA} (h : AE Φ k α β)
    (hα : pot k α ≠ 0) (hβ : pot k β ≠ 0) : rk2 k α ≠ rk2 k β := by
  cases h with
  | cl _ _ _ _ => simp [rk2, rk2Base]
  | hubT _ _ => simp [pot] at hα
  | hubF _ _ => simp [pot] at hα
  | node n a b _ hab =>
    have := (g53E_valid _ hab).2.2
    simp only [rk2]; omega
  | jr _ _ _ _ _ _ _ => simp [pot] at hα
  | jz _ _ _ _ _ _ _ _ _ => simp [pot] at hα
  | jf _ _ _ _ _ _ _ _ _ _ _ => simp [pot] at hα
  | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
  | wl _ _ _ _ _ _ _ _ => simp [pot] at hα
  | wu _ _ _ i _ _ hi => simp [rk2, rk2Base]
  | wh _ _ _ i _ _ hi => simp [rk2, rk2Base]; omega
  | we _ _ _ i _ _ _ _ hi _ => simp [rk2, rk2Base]; omega
  | ta _ _ _ _ _ _ _ _ => simp [pot] at hα
  | tb _ _ _ _ _ _ => simp [pot] at hα

theorem rk2_lower_uniq {Φ : CNF3} {k : ℕ} (hk : 0 < k) {α β₁ β₂ : VA}
    (h1V : Valid Φ k β₁) (h2V : Valid Φ k β₂)
    (hα : pot k α ≠ 0) (h1 : pot k β₁ ≠ 0) (h2 : pot k β₂ ≠ 0)
    (he₁ : AE Φ k α β₁ ∨ AE Φ k β₁ α) (he₂ : AE Φ k α β₂ ∨ AE Φ k β₂ α)
    (hl₁ : rk2 k β₁ < rk2 k α) (hl₂ : rk2 k β₂ < rk2 k α) : β₁ = β₂ := by
  -- Classify which edge can drop `rk2` from `α` to `β` when both have `pot ≠ 0`.
  have fwd : ∀ {β}, pot k β ≠ 0 → AE Φ k α β → rk2 k β < rk2 k α →
      (∃ p s t i, α = .u p s t i ∧ β = .nd (.wh p s t i) 0) ∨
      (∃ p s t i, α = .nd (.wh p s t i) 0 ∧ β = .u p s t (i + 1) ∧ i + 1 < 2 * k) ∨
      (∃ p s t i j r, α = .nd (.wh p s t i) 0 ∧ β = .port j r ∧ i + 1 = 2 * k ∧
        (PL Φ p s)[t]? = some (4 * j + 1 + r)) := by
    intro β hβ h hlt
    cases h with
    | cl _ _ _ _ => simp [rk2, rk2Base] at hlt
    | hubT _ _ => simp [pot] at hα
    | hubF _ _ => simp [pot] at hα
    | node _ a b _ hab =>
      have := (g53E_valid _ hab).2.2
      simp only [rk2] at hlt; omega
    | jr _ _ _ _ _ _ _ => simp [pot] at hα
    | jz _ _ _ _ _ _ _ _ _ => simp [pot] at hα
    | jf _ _ _ _ _ _ _ _ _ _ _ => simp [pot] at hα
    | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
    | wl _ _ _ _ _ _ _ _ => simp [pot] at hα
    | wu p s t i _ _ _ => exact Or.inl ⟨p, s, t, i, rfl, rfl⟩
    | wh p s t i _ _ hi => exact Or.inr (Or.inl ⟨p, s, t, i, rfl, rfl, hi⟩)
    | we p s t i j r _ _ hi hP => exact Or.inr (Or.inr ⟨p, s, t, i, j, r, rfl, rfl, hi, hP⟩)
    | ta _ _ _ _ _ _ _ _ => simp [pot] at hα
    | tb _ _ _ _ _ _ => simp [pot] at hα
  have bwd : ∀ {β}, pot k β ≠ 0 → AE Φ k β α → rk2 k β < rk2 k α →
      (∃ j r, α = .port j r ∧ β = .q j) ∨
      (∃ n a b, α = .nd n b ∧ β = .nd n a ∧ (a, b) ∈ g53E) := by
    intro β hβ h hlt
    cases h with
    | cl j r _ _ => exact Or.inl ⟨j, r, rfl, rfl⟩
    | hubT _ _ => simp [pot] at hβ
    | hubF _ _ => simp [pot] at hβ
    | node n a b _ hab => exact Or.inr ⟨n, a, b, rfl, rfl, hab⟩
    | jr _ _ _ _ _ _ _ => simp [pot] at hβ
    | jz _ _ _ _ _ _ _ _ _ => simp [pot] at hβ
    | jf _ _ _ _ _ _ _ _ _ _ _ => simp [pot] at hβ
    | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
    | wl _ _ _ _ _ _ _ _ => simp [pot] at hβ
    | wu _ _ _ i _ _ hi => simp [rk2, rk2Base] at hlt
    | wh _ _ _ i _ _ hi => simp [rk2, rk2Base] at hlt; omega
    | we _ _ _ i _ _ _ _ hi _ => simp [rk2, rk2Base] at hlt; omega
    | ta _ _ _ _ _ _ _ _ => simp [pot] at hβ
    | tb _ _ _ _ _ _ => simp [pot] at hβ
  have cls : ∀ {β}, pot k β ≠ 0 → (AE Φ k α β ∨ AE Φ k β α) → rk2 k β < rk2 k α →
      (∃ p s t i, α = .u p s t i ∧ β = .nd (.wh p s t i) 0) ∨
      (∃ p s t i, α = .nd (.wh p s t i) 0 ∧ β = .u p s t (i + 1) ∧ i + 1 < 2 * k) ∨
      (∃ p s t i j r, α = .nd (.wh p s t i) 0 ∧ β = .port j r ∧ i + 1 = 2 * k ∧
        (PL Φ p s)[t]? = some (4 * j + 1 + r)) ∨
      (∃ j r, α = .port j r ∧ β = .q j) ∨
      (∃ n a b, α = .nd n b ∧ β = .nd n a ∧ (a, b) ∈ g53E) := by
    intro β hβ he hlt
    rcases he with h | h
    · rcases fwd hβ h hlt with h' | h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
      · exact Or.inr (Or.inr (Or.inl h'))
    · rcases bwd hβ h hlt with h' | h'
      · exact Or.inr (Or.inr (Or.inr (Or.inl h')))
      · exact Or.inr (Or.inr (Or.inr (Or.inr h')))
  rcases cls h1 he₁ hl₁ with
    ⟨p, s, t, i, rfl, rfl⟩ | ⟨p, s, t, i, rfl, rfl, hi⟩ |
    ⟨p, s, t, i, j, r, rfl, rfl, hi, hP⟩ | ⟨j, r, rfl, rfl⟩ | ⟨n, a, b, rfl, rfl, hab⟩
  · rcases cls h2 he₂ hl₂ with
      ⟨_, _, _, _, h', rfl⟩ | ⟨_, _, _, _, h', _, _⟩ | ⟨_, _, _, _, _, _, h', _, _, _⟩ |
      ⟨_, _, h', _⟩ | ⟨_, _, _, h', _, _⟩
    · cases h'; rfl
    · cases h'
    · cases h'
    · cases h'
    · cases h'
  · rcases cls h2 he₂ hl₂ with
      ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, _, h', rfl, _⟩ | ⟨_, _, _, _, _, _, h', _, hi', _⟩ |
      ⟨_, _, h', _⟩ | ⟨_, _, _, h', _, hab⟩
    · cases h'
    · cases h'; rfl
    · cases h'; omega
    · cases h'
    · cases h'; exact absurd hab (g53E_zero_right _)
  · rcases cls h2 he₂ hl₂ with
      ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, _, h', _, hi'⟩ | ⟨_, _, _, _, j', r', h', rfl, _, hP'⟩ |
      ⟨_, _, h', _⟩ | ⟨_, _, _, h', _, hab⟩
    · cases h'
    · cases h'; omega
    · cases h'
      obtain ⟨hj, hr⟩ := PL_inj Φ p s t j r j' r' h1V.2 h2V.2 hP hP'
      subst hj hr; rfl
    · cases h'
    · cases h'; exact absurd hab (g53E_zero_right _)
  · rcases cls h2 he₂ hl₂ with
      ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, _, h', _, _⟩ | ⟨_, _, _, _, _, _, h', _, _, _⟩ |
      ⟨_, _, h', rfl⟩ | ⟨_, _, _, h', _, _⟩
    · cases h'
    · cases h'
    · cases h'
    · cases h'; rfl
    · cases h'
  · rcases cls h2 he₂ hl₂ with
      ⟨_, _, _, _, h', _⟩ | ⟨_, _, _, _, h', _, _⟩ | ⟨_, _, _, _, _, _, h', _, _, _⟩ |
      ⟨_, _, h', _⟩ | ⟨_, a', _, h', rfl, hab'⟩
    · cases h'
    · cases h'; exact absurd hab (g53E_zero_right _)
    · cases h'; exact absurd hab (g53E_zero_right _)
    · cases h'
    · cases h'
      have e1 := g53E_parent (a, b) hab
      have e2 := g53E_parent (a', b) hab'
      dsimp only at e1 e2
      rw [e1, e2]

/-! ### Main girth theorem -/

theorem GG_egirth (Φ : CNF3) (k : ℕ) (hk : 0 < k) :
    ((8 * k + 4 : ℕ) : ℕ∞) ≤ (GG Φ k).egirth := by
  rw [SimpleGraph.le_egirth]
  intro v c hc
  have hQ : ∃ x ∈ c.support, isQ (dec Φ k x.1) := by
    refine cycle_meets (G := GG Φ k) {x | isQ (dec Φ k x.1)} (fun x => rk1 Φ k (dec Φ k x.1))
      ?_ ?_ v c hc
    · intro a b hab ha hb
      rcases (gg_adj_iff Φ k a b).1 hab with h | h
      · exact rk1_AE_ne hk h ha
      · exact (rk1_AE_ne hk h hb).symm
    · intro a b d hab had ha hb hd l1 l2
      have hba := rk1_lower_uniq hk (dec_spec Φ k a.1 a.2).1 ha hb hd
        ((gg_adj_iff Φ k a b).1 hab) ((gg_adj_iff Φ k a d).1 had) l1 l2
      have := pos_inj Φ k _ _ (dec_spec Φ k b.1 b.2).1 (dec_spec Φ k d.1 d.2).1
        (by rw [hba])
      exact Fin.ext (by rw [← (dec_spec Φ k b.1 b.2).2, ← (dec_spec Φ k d.1 d.2).2, hba])
  have hZ : ∃ y ∈ c.support, pot k (dec Φ k y.1) = 0 := by
    refine cycle_meets (G := GG Φ k) {x | pot k (dec Φ k x.1) = 0} (fun x => rk2 k (dec Φ k x.1))
      ?_ ?_ v c hc
    · intro a b hab ha hb
      rcases (gg_adj_iff Φ k a b).1 hab with h | h
      · exact rk2_AE_ne hk h ha hb
      · exact (rk2_AE_ne hk h hb ha).symm
    · intro a b d hab had ha hb hd l1 l2
      have hba := rk2_lower_uniq hk (dec_spec Φ k b.1 b.2).1 (dec_spec Φ k d.1 d.2).1 ha hb hd
        ((gg_adj_iff Φ k a b).1 hab) ((gg_adj_iff Φ k a d).1 had) l1 l2
      exact Fin.ext (by rw [← (dec_spec Φ k b.1 b.2).2, ← (dec_spec Φ k d.1 d.2).2, hba])
  obtain ⟨x, hx, hxq⟩ := hQ
  obtain ⟨y, hy, hyz⟩ := hZ
  have hlen := two_mul_le_length (fun w => pot k (dec Φ k w.1)) (fun _ _ h => pot_adj hk h) c hx hy
  have hpx : pot k (dec Φ k x.1) = 4 * k + 2 := by
    cases hd : dec Φ k x.1 <;> simp [hd, isQ] at hxq
    simp [pot]
  rw [hpx, hyz] at hlen
  exact_mod_cast (show 8 * k + 4 ≤ c.length by omega)

theorem GPhi_egirth_aux (Φ : CNF3) (g : ℕ) (hg : 8 ≤ g) : (g : ℕ∞) ≤ (GPhi Φ g).egirth := by
  have hk : 0 < padK g := by unfold padK; omega
  have hge : g ≤ 8 * padK g + 4 := by unfold padK; omega
  exact le_trans (by exact_mod_cast hge) (GG_egirth Φ (padK g) hk)

end ReadabilityThreeBipartiteNpComplete.Red
