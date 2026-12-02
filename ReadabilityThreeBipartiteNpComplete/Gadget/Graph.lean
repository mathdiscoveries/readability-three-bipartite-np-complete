/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Gadget.Decode

set_option autoImplicit false

/-! Graph-level bridge for `G(Φ)`: vertices via `vfin`/`dec`, adjacency via `AE`, port-to-wire
uniqueness, and finite structural facts about `g53E`. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete.Red

open ReadabilityThreeBipartiteNpComplete SimpleGraph

/-- The constructed graph for formula `Φ` and padding parameter `k`. -/
abbrev GG (Φ : CNF3) (k : ℕ) : SimpleGraph (Fin (gadgetCode Φ k).1) :=
  edgeGraph _ (gadgetCode Φ k).2

theorem GPhi_eq_GG (Φ : CNF3) (g : ℕ) : GPhi Φ g = GG Φ (padK g) := rfl

/-- The vertex of `GG Φ k` at a valid address `α`. -/
def vfin (Φ : CNF3) (k : ℕ) (α : VA) (hα : Valid Φ k α) : Fin (gadgetCode Φ k).1 :=
  ⟨pos Φ k α, pos_lt Φ k α hα⟩

theorem dec_vfin (Φ : CNF3) (k : ℕ) (α : VA) (hα : Valid Φ k α) :
    dec Φ k (vfin Φ k α hα).1 = α :=
  dec_pos Φ k α hα

theorem vfin_dec (Φ : CNF3) (k : ℕ) (x : Fin (gadgetCode Φ k).1) :
    vfin Φ k (dec Φ k x.1) (dec_spec Φ k x.1 x.2).1 = x :=
  Fin.ext (dec_spec Φ k x.1 x.2).2

theorem vfin_inj (Φ : CNF3) (k : ℕ) {α β : VA} (hα : Valid Φ k α) (hβ : Valid Φ k β) :
    vfin Φ k α hα = vfin Φ k β hβ ↔ α = β :=
  ⟨fun h => pos_inj Φ k α β hα hβ (congrArg Fin.val h), fun h => by subst h; rfl⟩

/-! ### Finite facts about `g53E` -/

/-- The unique parent of each non-root vertex `1 ≤ o ≤ 20` in `G₅₃`. -/
def g53Parent (o : ℕ) : ℕ :=
  [0, 0, 1, 1, 3, 1, 5, 5, 7, 7, 9, 5, 11, 11, 13, 13, 15, 11, 17, 17, 19].getD o 0

/-- The neighbour list of `o` in `g53E`. -/
def g53Nb (o : ℕ) : List ℕ :=
  g53E.filterMap fun e => if e.1 = o then some e.2 else if e.2 = o then some e.1 else none

theorem g53E_valid : ∀ ab ∈ g53E, ab.1 ≤ 20 ∧ ab.2 ≤ 20 ∧ ab.1 < ab.2 := by decide

theorem g53E_parent : ∀ ab ∈ g53E, ab.1 = g53Parent ab.2 := by decide

theorem g53Parent_spec : ∀ o ∈ List.range 21, 0 < o → g53Parent o < o ∧ (g53Parent o, o) ∈ g53E := by
  decide

theorem g53E_zero_left (b : ℕ) : (0, b) ∈ g53E ↔ b = 1 := by
  constructor
  · intro h
    have : ∀ ab ∈ g53E, ab.1 = 0 → ab.2 = 1 := by decide
    exact this (0, b) h rfl
  · rintro rfl; decide

theorem g53E_zero_right (a : ℕ) : (a, 0) ∉ g53E := by
  intro h
  have := (g53E_valid _ h).2.2
  omega

theorem mem_g53Nb (o x : ℕ) : x ∈ g53Nb o ↔ (o, x) ∈ g53E ∨ (x, o) ∈ g53E := by
  simp only [g53Nb, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, he, h⟩
    dsimp only at h
    split_ifs at h with h1 h2
    · cases h; subst h1; exact Or.inl he
    · cases h; subst h2; exact Or.inr he
  · rintro (h | h)
    · exact ⟨(o, x), h, by simp⟩
    · have hne : x ≠ o := by have := (g53E_valid _ h).2.2; omega
      exact ⟨(x, o), h, by simp [hne]⟩

theorem g53Nb_length_le : ∀ o ∈ List.range 21, (g53Nb o).length ≤ 4 := by decide

theorem g53Nb_length_pos : ∀ o ∈ List.range 21, 0 < (g53Nb o).length := by decide

theorem g53Nb_unique_leaf :
    ∀ o' ∈ List.range 21, ∀ a ∈ g53Nb o', ∀ b ∈ g53Nb o',
      a ≠ 0 → b ≠ 0 → (g53Nb a).length = 1 → (g53Nb b).length = 1 → a = b := by
  decide

/-! ### Normalization and adjacency for `GG Φ k` -/

theorem AE_valid_left {Φ : CNF3} {k : ℕ} {α β : VA} (h : AE Φ k α β) : Valid Φ k α := by
  cases h with
  | cl j r hj _ => exact hj
  | hubT p hp => exact ⟨⟨hp, Nat.zero_le _, by simp⟩, by omega⟩
  | hubF p hp => exact hp
  | node n a b hn hab => exact ⟨hn, (g53E_valid _ hab).1⟩
  | jr p s d x hp hd hx => exact ⟨⟨hp, hd.le, hx⟩, by omega⟩
  | jz p s d x b hp hd hx _ => exact ⟨hp, hd, hx⟩
  | jf p s d x b y hp hd hx hb _ => exact ⟨hp, hd, hx, hb⟩
  | w0 p s d t j r hp _ hd ht _ =>
    subst hd
    exact ⟨⟨hp, le_rfl, lt_of_lt_of_le ht (np_le Φ p s)⟩, by omega⟩
  | wl p s d t hp _ hd ht =>
    subst hd
    exact ⟨⟨hp, le_rfl, lt_of_lt_of_le ht (np_le Φ p s)⟩, by omega⟩
  | wu p s t i hp ht hi => exact ⟨hp, ht, hi⟩
  | wh p s t i hp ht hi => exact ⟨⟨hp, ht, by omega⟩, by omega⟩
  | we p s t i j r hp ht hi _ => exact ⟨⟨hp, ht, by omega⟩, by omega⟩
  | ta p s d t hp hd _ ht' =>
    subst hd
    exact ⟨⟨hp, le_rfl, ht'⟩, by omega⟩
  | tb p s t hp ht ht' => exact ⟨hp, ht, ht'⟩

theorem AE_norm {Φ : CNF3} {k : ℕ} {α β : VA} (h : AE Φ k α β) :
    ∃ α' β', Valid Φ k α' ∧ Valid Φ k β' ∧ AE Φ k α' β' ∧
      pos Φ k α' = pos Φ k α ∧ pos Φ k β' = pos Φ k β := by
  have hα := AE_valid_left h
  cases h with
  | cl j r hj hr => exact ⟨.q j, .port j r, hα, ⟨hj, hr⟩, .cl j r hj hr, rfl, rfl⟩
  | hubT p hp => exact ⟨.nd (.tr p true 0 0) 0, .f0 p, hα, hp, .hubT p hp, rfl, rfl⟩
  | hubF p hp =>
    exact ⟨.f0 p, .nd (.tr p false 0 0) 0, hα, ⟨⟨hp, Nat.zero_le _, by simp⟩, by omega⟩,
      .hubF p hp, rfl, rfl⟩
  | node n a b hn hab =>
    exact ⟨.nd n a, .nd n b, hα, ⟨hn, (g53E_valid _ hab).2.1⟩, .node n a b hn hab, rfl, rfl⟩
  | jr p s d x hp hd hx =>
    exact ⟨.nd (.tr p s d x) 0, .z p s d x, hα, ⟨hp, hd, hx⟩, .jr p s d x hp hd hx, rfl, rfl⟩
  | jz p s d x b hp hd hx hb =>
    exact ⟨.z p s d x, .f p s d x b, hα, ⟨hp, hd, hx, hb⟩, .jz p s d x b hp hd hx hb, rfl, rfl⟩
  | jf p s d x b y hp hd hx hb hy =>
    exact ⟨.f p s d x b, .nd (.tr p s (d + 1) y) 0, hα,
      ⟨⟨hp, hd, by rw [hy, pow_succ_two]; omega⟩, by omega⟩,
      .jf p s d x b y hp hd hx hb hy, rfl, rfl⟩
  | w0 p s d t j r hp hk hd ht hP =>
    obtain ⟨j', hj', r', hr', hP'⟩ := PL_port Φ p s t ht
    have heq : 4 * j' + 1 + r' = 4 * j + 1 + r := Option.some.inj (hP'.symm.trans hP)
    exact ⟨.nd (.tr p s d t) 0, .port j' r', hα, ⟨hj', hr'⟩,
      .w0 p s d t j' r' hp hk hd ht hP', rfl, by simp [pos, heq]⟩
  | wl p s d t hp hk hd ht =>
    exact ⟨.nd (.tr p s d t) 0, .u p s t 0, hα, ⟨hp, ht, by omega⟩,
      .wl p s d t hp hk hd ht, rfl, rfl⟩
  | wu p s t i hp ht hi =>
    exact ⟨.u p s t i, .nd (.wh p s t i) 0, hα, ⟨⟨hp, ht, hi⟩, by omega⟩,
      .wu p s t i hp ht hi, rfl, rfl⟩
  | wh p s t i hp ht hi =>
    exact ⟨.nd (.wh p s t i) 0, .u p s t (i + 1), hα, ⟨hp, ht, hi⟩,
      .wh p s t i hp ht hi, rfl, rfl⟩
  | we p s t i j r hp ht hi hP =>
    obtain ⟨j', hj', r', hr', hP'⟩ := PL_port Φ p s t ht
    have heq : 4 * j' + 1 + r' = 4 * j + 1 + r := Option.some.inj (hP'.symm.trans hP)
    exact ⟨.nd (.wh p s t i) 0, .port j' r', hα, ⟨hj', hr'⟩,
      .we p s t i j' r' hp ht hi hP', rfl, by simp [pos, heq]⟩
  | ta p s d t hp hd ht ht' =>
    exact ⟨.nd (.tr p s d t) 0, .ta p s t, hα, ⟨hp, ht, ht'⟩,
      .ta p s d t hp hd ht ht', rfl, rfl⟩
  | tb p s t hp ht ht' =>
    exact ⟨.ta p s t, .tb p s t, hα, ⟨hp, ht, ht'⟩, .tb p s t hp ht ht', rfl, rfl⟩

theorem AE_ne {Φ : CNF3} {k : ℕ} {α β : VA} (h : AE Φ k α β) : α ≠ β := by
  cases h with
  | node _ _ _ _ hab =>
    intro heq
    have := (g53E_valid _ hab).2.2
    cases heq
    omega
  | _ => intro heq; cases heq

/-- Adjacency in `GG Φ k` is undirected `AE` on decoded addresses. -/
theorem gg_adj_iff (Φ : CNF3) (k : ℕ) (x y : Fin (gadgetCode Φ k).1) :
    (GG Φ k).Adj x y ↔
      AE Φ k (dec Φ k x.1) (dec Φ k y.1) ∨ AE Φ k (dec Φ k y.1) (dec Φ k x.1) := by
  have hx := dec_spec Φ k x.1 x.2
  have hy := dec_spec Φ k y.1 y.2
  simp only [GG, edgeGraph, SimpleGraph.fromRel_adj, mem_gadgetCode]
  constructor
  · rintro ⟨-, ⟨α, β, h, h1, h2⟩ | ⟨α, β, h, h1, h2⟩⟩
    · obtain ⟨α', β', hα', hβ', h', hp1, hp2⟩ := AE_norm h
      have e1 : α' = dec Φ k x.1 := pos_inj Φ k _ _ hα' hx.1 (hp1.trans (h1.trans hx.2.symm))
      have e2 : β' = dec Φ k y.1 := pos_inj Φ k _ _ hβ' hy.1 (hp2.trans (h2.trans hy.2.symm))
      subst e1 e2
      exact Or.inl h'
    · obtain ⟨α', β', hα', hβ', h', hp1, hp2⟩ := AE_norm h
      have e1 : α' = dec Φ k y.1 := pos_inj Φ k _ _ hα' hy.1 (hp1.trans (h1.trans hy.2.symm))
      have e2 : β' = dec Φ k x.1 := pos_inj Φ k _ _ hβ' hx.1 (hp2.trans (h2.trans hx.2.symm))
      subst e1 e2
      exact Or.inr h'
  · rintro (h | h)
    · refine ⟨fun hxy => AE_ne h (by rw [hxy]), Or.inl ⟨_, _, h, hx.2, hy.2⟩⟩
    · refine ⟨fun hxy => AE_ne h (by rw [hxy]), Or.inr ⟨_, _, h, hy.2, hx.2⟩⟩

theorem gg_adj_vfin (Φ : CNF3) (k : ℕ) {α β : VA} (hα : Valid Φ k α) (hβ : Valid Φ k β) :
    (GG Φ k).Adj (vfin Φ k α hα) (vfin Φ k β hβ) ↔ AE Φ k α β ∨ AE Φ k β α := by
  rw [gg_adj_iff, dec_vfin, dec_vfin]

/-! ### Port-to-wire bijection -/

theorem PL_port_eq (Φ : CNF3) (p : ℕ) (s : Bool) (t j r : ℕ) (hr : r < 3)
    (hP : (PL Φ p s)[t]? = some (4 * j + 1 + r)) :
    j < Φ.length ∧ litAt Φ j r = (vr Φ p, s) := by
  have hmem : 4 * j + 1 + r ∈ PL Φ p s := List.mem_of_getElem? hP
  obtain ⟨j', hj', r', hr', heq, hlit⟩ := (mem_portsOf Φ 0 _ _).1 hmem
  have hjj : j' = j := by omega
  have hrr : r' = r := by omega
  subst hjj hrr
  exact ⟨hj', hlit⟩

theorem PL_inj (Φ : CNF3) (p : ℕ) (s : Bool) (t j₁ r₁ j₂ r₂ : ℕ) (hr₁ : r₁ < 3) (hr₂ : r₂ < 3)
    (h₁ : (PL Φ p s)[t]? = some (4 * j₁ + 1 + r₁))
    (h₂ : (PL Φ p s)[t]? = some (4 * j₂ + 1 + r₂)) :
    j₁ = j₂ ∧ r₁ = r₂ := by
  have h := Option.some.inj (h₁.symm.trans h₂)
  omega

/-- Every valid clause port `(j, r)` belongs to some variable's port list `PL Φ p s`. -/
theorem port_exists (Φ : CNF3) (j r : ℕ) (hj : j < Φ.length) (hr : r < 3) :
    ∃ p < nvar Φ, ∃ s : Bool, ∃ t < np Φ p s,
      vr Φ p = (litAt Φ j r).1 ∧ s = (litAt Φ j r).2 ∧
      (PL Φ p s)[t]? = some (4 * j + 1 + r) := by
  have hv : (litAt Φ j r).1 ∈ vars Φ := (mem_vars Φ _).2 ⟨j, hj, r, hr, rfl⟩
  obtain ⟨p, hp, hpv⟩ := List.getElem_of_mem hv
  have hvr : vr Φ p = (litAt Φ j r).1 := (vr_eq Φ p hp).trans hpv
  set s := (litAt Φ j r).2
  have hmem : 4 * j + 1 + r ∈ PL Φ p s :=
    (mem_portsOf Φ 0 _ _).2 ⟨j, hj, r, hr, by omega, by rw [hvr]⟩
  obtain ⟨t, ht, htv⟩ := List.getElem_of_mem hmem
  exact ⟨p, hp, s, t, ht, hvr, rfl, by rw [List.getElem?_eq_getElem ht, htv]⟩

/-- A valid clause port `(j, r)` appears in at most one `(p, s, t)`. -/
theorem port_unique (Φ : CNF3) (j r : ℕ) (hr : r < 3) {p₁ p₂ : ℕ} {s₁ s₂ : Bool} {t₁ t₂ : ℕ}
    (hp₁ : p₁ < nvar Φ) (ht₁ : t₁ < np Φ p₁ s₁) (hP₁ : (PL Φ p₁ s₁)[t₁]? = some (4 * j + 1 + r))
    (hp₂ : p₂ < nvar Φ) (ht₂ : t₂ < np Φ p₂ s₂) (hP₂ : (PL Φ p₂ s₂)[t₂]? = some (4 * j + 1 + r)) :
    p₁ = p₂ ∧ s₁ = s₂ ∧ t₁ = t₂ := by
  have h1 := (PL_port_eq Φ p₁ s₁ t₁ j r hr hP₁).2
  have h2 := (PL_port_eq Φ p₂ s₂ t₂ j r hr hP₂).2
  have heq : (vr Φ p₁, s₁) = (vr Φ p₂, s₂) := h1.symm.trans h2
  have hs : s₁ = s₂ := congrArg Prod.snd heq
  have hvr : (vars Φ)[p₁] = (vars Φ)[p₂] := by
    rw [← vr_eq Φ p₁ hp₁, ← vr_eq Φ p₂ hp₂]
    exact congrArg Prod.fst heq
  have hp : p₁ = p₂ := (List.Nodup.getElem_inj_iff (vars_nodup Φ)).1 hvr
  subst hp hs
  have ht : (PL Φ p₁ s₁)[t₁] = (PL Φ p₁ s₁)[t₂] := by
    rw [List.getElem?_eq_getElem ht₁] at hP₁
    rw [List.getElem?_eq_getElem ht₂] at hP₂
    exact Option.some.inj (hP₁.trans hP₂.symm)
  exact ⟨rfl, rfl, (List.Nodup.getElem_inj_iff (portsOf_nodup Φ 0 _)).1 ht⟩

end ReadabilityThreeBipartiteNpComplete.Red
