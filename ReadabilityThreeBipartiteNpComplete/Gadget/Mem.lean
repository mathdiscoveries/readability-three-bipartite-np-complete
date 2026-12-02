/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Gadget.Occ
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

/-! Membership in the edge lists of the blocks: a `G₅₃` copy, a wire, a junction and a whole
fan-out tree, and the positions of the leaves of a fan-out tree.

Tree node `(d, x)` (`x < 2 ^ d`) of a fan-out tree of depth `e` is the root of the tree for
`d = 0`, and otherwise child `x % 2` of the junction at `(d - 1, x / 2)`; the junction at `(d, x)`
starts at offset `jo e d x`. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete.Red

open ReadabilityThreeBipartiteNpComplete

/-! ### `G₅₃` copies -/

/-- The edges of `G₅₃`, in the order of `G53.edges`. -/
def g53E : List (ℕ × ℕ) :=
  [(0, 1), (1, 2), (1, 3), (3, 4), (1, 5), (5, 6), (5, 7), (7, 8), (7, 9), (9, 10), (5, 11),
    (11, 12), (11, 13), (13, 14), (13, 15), (15, 16), (11, 17), (17, 18), (17, 19), (19, 20)]

theorem G53_edges : G53.edges = g53E := by decide

theorem mem_nodeL (h : ℕ) (E : ℕ × ℕ) :
    E ∈ nodeL h ↔ ∃ ab ∈ g53E, E = (h + ab.1, h + ab.2) := by
  have key : ∀ a : ℕ, (if a = 0 then h else h + 1 + a - 1) = h + a := by
    intro a; split <;> omega
  simp only [nodeL, attE, List.mem_reverse, List.mem_map, G53_edges, key]
  constructor
  · rintro ⟨ab, hab, rfl⟩
    exact ⟨ab, hab, rfl⟩
  · rintro ⟨ab, hab, rfl⟩
    exact ⟨ab, hab, rfl⟩

/-! ### Wires -/

/-- The vertex before block `i` of a wire from `prev` laid out from `n`: `prev`, then the node
root of the previous block. -/
def prv (prev n i : ℕ) : ℕ := if i = 0 then prev else n + 22 * (i - 1) + 1

/-- The edges of block `i` of a wire: `prv - uᵢ`, `uᵢ - hᵢ` and the `G₅₃` copy at `hᵢ`. -/
def WB (prev n i : ℕ) (E : ℕ × ℕ) : Prop :=
  E = (prv prev n i, n + 22 * i) ∨ E = (n + 22 * i, n + 22 * i + 1) ∨
    E ∈ nodeL (n + 22 * i + 1)

theorem prv_succ (prev n i : ℕ) : prv (n + 1) (n + 22) i = prv prev n (i + 1) := by
  unfold prv; split <;> simp <;> omega

theorem wb_succ (prev n i : ℕ) (E : ℕ × ℕ) : WB (n + 1) (n + 22) i E ↔ WB prev n (i + 1) E := by
  unfold WB
  rw [prv_succ prev n i, show n + 22 + 22 * i = n + 22 * (i + 1) by ring]

theorem mem_wloopL (prev n j : ℕ) (E : ℕ × ℕ) :
    E ∈ wloopL prev n j ↔ ∃ i < j, WB prev n i E := by
  induction j generalizing prev n with
  | zero => simp [wloopL]
  | succ j ih =>
    simp only [wloopL, List.mem_append, ih, blkL, List.mem_cons]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i + 1, by omega, (wb_succ prev n i E).1 h⟩
      · refine ⟨0, by omega, ?_⟩
        simp only [WB, prv, Nat.mul_zero, Nat.add_zero]
        tauto
    · rintro ⟨i, hi, h⟩
      rcases i with _ | i
      · simp only [WB, prv, Nat.mul_zero, Nat.add_zero] at h
        tauto
      · exact Or.inl ⟨i, by omega, (wb_succ prev n i E).2 h⟩

theorem wlast_eq (prev n j : ℕ) : wlast prev n j = prv prev n j := by
  induction j generalizing prev n with
  | zero => rfl
  | succ j ih => rw [wlast, ih, prv_succ]

theorem mem_wireL (leaf port k n : ℕ) (E : ℕ × ℕ) :
    E ∈ wireL leaf port k n ↔ E = (prv leaf n (2 * k), port) ∨ ∃ i < 2 * k, WB leaf n i E := by
  rw [wireL, List.mem_cons, mem_wloopL, wlast_eq]

/-! ### Junctions and fan-out trees -/

/-- The edges of the junction at `n` below the root `r`: `r - z`, and for each side `b ≤ 1`,
`z - f_b`, `f_b - g_b` and the `G₅₃` copy at `g_b`, where `z = n`, `f_b = n + 1 + 22b` and
`g_b = n + 2 + 22b`. -/
def JE (r n : ℕ) (E : ℕ × ℕ) : Prop :=
  E = (r, n) ∨ ∃ b ≤ 1, E = (n, n + 1 + 22 * b) ∨ E = (n + 1 + 22 * b, n + 2 + 22 * b) ∨
    E ∈ nodeL (n + 2 + 22 * b)

theorem mem_junL (r n : ℕ) (E : ℕ × ℕ) : E ∈ junL r n ↔ JE r n E := by
  simp only [junL, JE, List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (((h | h | h) | h | h | h) | h)
    · exact Or.inr ⟨1, le_rfl, Or.inr (Or.inl (by rw [h])) ⟩
    · exact Or.inr ⟨1, le_rfl, Or.inl (by rw [h])⟩
    · exact Or.inr ⟨1, le_rfl, Or.inr (Or.inr h)⟩
    · exact Or.inr ⟨0, Nat.zero_le _, Or.inr (Or.inl (by rw [h]))⟩
    · exact Or.inr ⟨0, Nat.zero_le _, Or.inl (by rw [h])⟩
    · exact Or.inr ⟨0, Nat.zero_le _, Or.inr (Or.inr h)⟩
    · exact Or.inl h
  · rintro (h | ⟨b, hb, h | h | h⟩)
    · exact Or.inr h
    · interval_cases b
      · exact Or.inl (Or.inr (Or.inr (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inr (Or.inl h)))
    · interval_cases b
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inl (Or.inl (Or.inl h))
    · interval_cases b
      · exact Or.inl (Or.inr (Or.inr (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr (Or.inr h)))

/-- The offset of the junction at tree node `(d, x)` in a fan-out tree of depth `e`. -/
def jo (e : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | d + 1, x => jo e d (x / 2) + 45 + x % 2 * fsz (e - d - 1)

/-- The root of tree node `(d, x)` of the fan-out tree below `root` laid out from `n` with depth
`e`: `root` for `d = 0`, a child of the junction at `(d - 1, x / 2)` otherwise. -/
def ndAt (root n e : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => root
  | d + 1, y => n + jo e d (y / 2) + 2 + 22 * (y % 2)

theorem pow_succ_two (d : ℕ) : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [pow_succ]; ring

/-- Junction `(d + 1, x + b·2^d)` of a tree of depth `e + 1` is junction `(d, x)` of its
subtree `b`. -/
theorem jo_top (e : ℕ) : ∀ d x b, x < 2 ^ d → b ≤ 1 →
    jo (e + 1) (d + 1) (x + b * 2 ^ d) = 45 + b * fsz e + jo e d x
  | 0, x, b, hx, hb => by
    have : x = 0 := by simpa using hx
    subst this
    interval_cases b <;> rfl
  | d + 1, x, b, hx, hb => by
    have hP := pow_succ_two d
    have h1 : (x + b * 2 ^ (d + 1)) / 2 = x / 2 + b * 2 ^ d := by
      rw [hP]; interval_cases b <;> omega
    have h2 : (x + b * 2 ^ (d + 1)) % 2 = x % 2 := by
      rw [hP]; interval_cases b <;> omega
    have ih := jo_top e d (x / 2) b (by omega) hb
    show jo (e + 1) (d + 1) ((x + b * 2 ^ (d + 1)) / 2) + 45 +
        (x + b * 2 ^ (d + 1)) % 2 * fsz (e + 1 - (d + 1) - 1) =
      45 + b * fsz e + (jo e d (x / 2) + 45 + x % 2 * fsz (e - d - 1))
    rw [h1, h2, ih, show e + 1 - (d + 1) - 1 = e - d - 1 by omega]
    ring

theorem ndAt_top (root n e : ℕ) : ∀ d x b, x < 2 ^ d → b ≤ 1 →
    ndAt root n (e + 1) (d + 1) (x + b * 2 ^ d) =
      ndAt (n + 2 + 22 * b) (n + 45 + b * fsz e) e d x
  | 0, x, b, hx, hb => by
    have : x = 0 := by simpa using hx
    subst this
    interval_cases b <;> rfl
  | d + 1, x, b, hx, hb => by
    have hP := pow_succ_two d
    have h1 : (x + b * 2 ^ (d + 1)) / 2 = x / 2 + b * 2 ^ d := by
      rw [hP]; interval_cases b <;> omega
    have h2 : (x + b * 2 ^ (d + 1)) % 2 = x % 2 := by
      rw [hP]; interval_cases b <;> omega
    show n + jo (e + 1) (d + 1) ((x + b * 2 ^ (d + 1)) / 2) + 2 +
        22 * ((x + b * 2 ^ (d + 1)) % 2) =
      n + 45 + b * fsz e + jo e d (x / 2) + 2 + 22 * (x % 2)
    rw [h1, h2, jo_top e d (x / 2) b (by omega) hb]
    ring

theorem length_leavesOf' (root n e : ℕ) : (leavesOf root n e).length = 2 ^ e :=
  length_leavesOf root n e

theorem getElem_leavesOf (root n e t : ℕ) (ht : t < (leavesOf root n e).length) :
    (leavesOf root n e)[t] = ndAt root n e e t := by
  induction e generalizing root n t with
  | zero =>
    have : t = 0 := by simpa [leavesOf] using ht
    subst this
    rfl
  | succ e ih =>
    have hl := length_leavesOf (n + 2) (n + 45) e
    rw [length_leavesOf] at ht
    simp only [leavesOf]
    by_cases h : t < 2 ^ e
    · rw [List.getElem_append_left (by omega), ih]
      have := ndAt_top root n e e t 0 h (by omega)
      simp only [Nat.zero_mul, Nat.add_zero, Nat.mul_zero] at this
      exact this.symm
    · rw [List.getElem_append_right (by omega), ih]
      have := ndAt_top root n e e (t - 2 ^ e) 1 (by rw [pow_succ_two] at ht; omega) le_rfl
      rw [show t - 2 ^ e + 1 * 2 ^ e = t by omega] at this
      simp only [hl, Nat.mul_one, Nat.one_mul] at this ⊢
      exact this.symm

theorem lt_pow_split (d x : ℕ) (hx : x < 2 ^ (d + 1)) :
    ∃ b ≤ 1, ∃ x' < 2 ^ d, x = x' + b * 2 ^ d := by
  rw [pow_succ_two] at hx
  by_cases h : x < 2 ^ d
  · exact ⟨0, by omega, x, h, by simp⟩
  · exact ⟨1, le_rfl, x - 2 ^ d, by omega, by omega⟩

theorem mem_fanL (root n e : ℕ) (E : ℕ × ℕ) :
    E ∈ fanL root n e ↔ ∃ d < e, ∃ x < 2 ^ d, JE (ndAt root n e d x) (n + jo e d x) E := by
  induction e generalizing root n with
  | zero => simp [fanL]
  | succ e ih =>
    simp only [fanL, List.mem_append, ih, mem_junL]
    -- Junction `(d + 1, x + b·2^d)` is junction `(d, x)` of subtree `b`.
    have sub : ∀ b ≤ 1, ∀ d x, x < 2 ^ d →
        (JE (ndAt (n + 2 + 22 * b) (n + 45 + b * fsz e) e d x)
          (n + 45 + b * fsz e + jo e d x) E ↔
        JE (ndAt root n (e + 1) (d + 1) (x + b * 2 ^ d))
          (n + jo (e + 1) (d + 1) (x + b * 2 ^ d)) E) := by
      intro b hb d x hx
      rw [ndAt_top root n e d x b hx hb, jo_top e d x b hx hb, ← Nat.add_assoc,
        Nat.add_assoc n 45]
    constructor
    · rintro ((⟨d, hd, x, hx, h⟩ | ⟨d, hd, x, hx, h⟩) | h)
      · refine ⟨d + 1, by omega, x + 1 * 2 ^ d, by rw [pow_succ_two]; omega, ?_⟩
        exact (sub 1 le_rfl d x hx).1 (by simpa using h)
      · refine ⟨d + 1, by omega, x + 0 * 2 ^ d, by rw [pow_succ_two]; omega, ?_⟩
        exact (sub 0 (Nat.zero_le _) d x hx).1 (by simpa using h)
      · exact ⟨0, by omega, 0, by simp, by simpa [ndAt, jo] using h⟩
    · rintro ⟨d, hd, x, hx, h⟩
      rcases d with _ | d
      · simpa [ndAt, jo] using Or.inr h
      · obtain ⟨b, hb, x', hx', rfl⟩ := lt_pow_split d x hx
        have h' := (sub b hb d x' hx').2 h
        interval_cases b
        · exact Or.inl (Or.inr ⟨d, by omega, x', hx', by simpa using h'⟩)
        · exact Or.inl (Or.inl ⟨d, by omega, x', hx', by simpa using h'⟩)

end ReadabilityThreeBipartiteNpComplete.Red
