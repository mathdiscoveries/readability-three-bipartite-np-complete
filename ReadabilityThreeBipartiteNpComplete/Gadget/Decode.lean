/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Gadget.Addr
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

/-! The decoder `dec`: positions are a bijection from the valid addresses onto `[0, N)`
(`dec_pos`, `dec_spec`, `pos_lt`). -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete.Red

open ReadabilityThreeBipartiteNpComplete

/-! ### Finding a block of a concatenation -/

/-- The block containing offset `o` of consecutive blocks of the given sizes, and the offset in
it. -/
def bfind : List ℕ → ℕ → ℕ × ℕ
  | [], o => (0, o)
  | a :: L, o => if o < a then (0, o) else ((bfind L (o - a)).1 + 1, (bfind L (o - a)).2)

theorem bfind_pre : ∀ (L : List ℕ) (p r : ℕ) (hp : p < L.length), r < L[p] →
    bfind L ((L.take p).sum + r) = (p, r)
  | [], _, _, hp, _ => absurd hp (by simp)
  | a :: L, 0, r, _, hr => by
    simp only [List.getElem_cons_zero] at hr
    simp [bfind, hr]
  | a :: L, p + 1, r, hp, hr => by
    simp only [List.length_cons] at hp
    simp only [List.getElem_cons_succ] at hr
    rw [List.take_succ_cons, List.sum_cons]
    unfold bfind
    rw [if_neg (by omega), show a + (L.take p).sum + r - a = (L.take p).sum + r by omega,
      bfind_pre L p r (by omega) hr]

theorem bfind_spec : ∀ (L : List ℕ) (o : ℕ), o < L.sum →
    ∃ p, ∃ hp : p < L.length, ∃ r < L[p], bfind L o = (p, r) ∧ (L.take p).sum + r = o
  | [], o, h => by simp at h
  | a :: L, o, h => by
    by_cases ho : o < a
    · exact ⟨0, by simp, o, by simpa using ho, by simp [bfind, ho], by simp⟩
    · simp only [List.sum_cons] at h
      obtain ⟨p, hp, r, hr, h1, h2⟩ := bfind_spec L (o - a) (by omega)
      refine ⟨p + 1, by simp; omega, r, by simpa using hr, ?_, ?_⟩
      · simp [bfind, ho, h1]
      · simp only [List.take_succ_cons, List.sum_cons]
        omega

theorem take_sum_le (L : List ℕ) (p : ℕ) : (L.take p).sum ≤ L.sum := by
  conv_rhs => rw [← List.take_append_drop p L]
  rw [List.sum_append]
  exact Nat.le_add_right _ _

theorem take_succ_sum (L : List ℕ) (p : ℕ) (hp : p < L.length) :
    (L.take (p + 1)).sum = (L.take p).sum + L[p] := by
  rw [List.take_succ, List.sum_append, List.getElem?_eq_getElem hp]
  simp

/-! ### Trees -/

/-- The junction `(d, x)` and the offset `r < 45` in it of offset `o` of a fan-out tree of
depth `e`. -/
def tdec : ℕ → ℕ → ℕ × ℕ × ℕ
  | 0, o => (0, 0, o)
  | e + 1, o =>
    if o < 45 then (0, 0, o)
    else if o < 45 + fsz e then
      ((tdec e (o - 45)).1 + 1, (tdec e (o - 45)).2.1, (tdec e (o - 45)).2.2)
    else ((tdec e (o - 45 - fsz e)).1 + 1,
      (tdec e (o - 45 - fsz e)).2.1 + 2 ^ (tdec e (o - 45 - fsz e)).1,
      (tdec e (o - 45 - fsz e)).2.2)

theorem jo_add_le : ∀ e d x, d < e → x < 2 ^ d → jo e d x + 45 ≤ fsz e
  | 0, _, _, hd, _ => absurd hd (by omega)
  | e + 1, 0, _, _, _ => by simp [jo, fsz]; omega
  | e + 1, d + 1, x, hd, hx => by
    obtain ⟨b, hb, x', hx', rfl⟩ := lt_pow_split d x hx
    rw [jo_top e d x' b hx' hb]
    have := jo_add_le e d x' (by omega) hx'
    simp only [fsz]
    interval_cases b <;> omega

theorem tdec_jo : ∀ e d x r, d < e → x < 2 ^ d → r < 45 → tdec e (jo e d x + r) = (d, x, r)
  | 0, _, _, _, hd, _, _ => absurd hd (by omega)
  | e + 1, 0, x, r, _, hx, hr => by
    have : x = 0 := by simpa using hx
    subst this
    simp [tdec, jo, hr]
  | e + 1, d + 1, x, r, hd, hx, hr => by
    obtain ⟨b, hb, x', hx', rfl⟩ := lt_pow_split d x hx
    rw [jo_top e d x' b hx' hb]
    have hle := jo_add_le e d x' (by omega) hx'
    have ih := tdec_jo e d x' r (by omega) hx' hr
    interval_cases b
    · simp only [tdec, Nat.zero_mul, Nat.add_zero]
      rw [if_neg (by omega), if_pos (by omega),
        show 45 + jo e d x' + r - 45 = jo e d x' + r by omega, ih]
    · simp only [tdec, Nat.one_mul]
      rw [if_neg (by omega), if_neg (by omega),
        show 45 + fsz e + jo e d x' + r - 45 - fsz e = jo e d x' + r by omega, ih]

theorem tdec_spec : ∀ e o, o < fsz e →
    (tdec e o).1 < e ∧ (tdec e o).2.1 < 2 ^ (tdec e o).1 ∧ (tdec e o).2.2 < 45 ∧
      jo e (tdec e o).1 (tdec e o).2.1 + (tdec e o).2.2 = o
  | 0, o, h => by simp [fsz] at h
  | e + 1, o, h => by
    simp only [fsz] at h
    by_cases h1 : o < 45
    · simp [tdec, h1, jo]
    · by_cases h2 : o < 45 + fsz e
      · obtain ⟨i1, i2, i3, i4⟩ := tdec_spec e (o - 45) (by omega)
        simp only [tdec, h1, h2, if_false, if_true]
        refine ⟨by omega, lt_of_lt_of_le i2 (Nat.pow_le_pow_right (by omega) (by omega)),
          i3, ?_⟩
        have := jo_top e _ _ 0 i2 (by omega)
        simp only [Nat.zero_mul, Nat.add_zero] at this
        rw [this]
        omega
      · obtain ⟨i1, i2, i3, i4⟩ := tdec_spec e (o - 45 - fsz e) (by omega)
        simp only [tdec, h1, h2, if_false]
        refine ⟨by omega, by rw [pow_succ_two]; omega, i3, ?_⟩
        have := jo_top e _ _ 1 i2 le_rfl
        simp only [Nat.one_mul] at this
        rw [this]
        omega

/-! ### The decoder -/

section Dec

variable (Φ : CNF3) (k : ℕ)

/-- The size of the leaf loop of side `s`. -/
def LT (p : ℕ) (s : Bool) : ℕ := llPre k (np Φ p s) (2 ^ depth Φ)

/-- The offset of the fan-out tree of side `s` in the gadget of variable `p`. -/
def TO (p : ℕ) (s : Bool) : ℕ := if s then 43 else 43 + fsz (depth Φ) + LT Φ k p true

/-- The vertex at offset `r < 45` of the junction `(d, x)`. -/
def jdec (p : ℕ) (s : Bool) (d x r : ℕ) : VA :=
  if r = 0 then .z p s d x
  else if r = 1 then .f p s d x 0
  else if r < 23 then .nd (.tr p s (d + 1) (2 * x)) (r - 2)
  else if r = 23 then .f p s d x 1
  else .nd (.tr p s (d + 1) (2 * x + 1)) (r - 24)

/-- The vertex at offset `r` of step `t` of the leaf loop of side `s`. -/
def sdec (p : ℕ) (s : Bool) (t r : ℕ) : VA :=
  if t < np Φ p s then
    (if r % 22 = 0 then .u p s t (r / 22) else .nd (.wh p s t (r / 22)) (r % 22 - 1))
  else if r = 0 then .ta p s t else .tb p s t

/-- The sizes of the steps of the leaf loop of side `s`. -/
def lsz (p : ℕ) (s : Bool) : List ℕ := (List.range (2 ^ depth Φ)).map (llsz k (np Φ p s))

/-- The vertex at offset `o` of the fan-out tree of side `s`. -/
def tdecA (p : ℕ) (s : Bool) (o : ℕ) : VA :=
  jdec p s (tdec (depth Φ) o).1 (tdec (depth Φ) o).2.1 (tdec (depth Φ) o).2.2

/-- The vertex at offset `o` of the leaf loop of side `s`. -/
def ldecA (p : ℕ) (s : Bool) (o : ℕ) : VA :=
  sdec Φ p s (bfind (lsz Φ k p s) o).1 (bfind (lsz Φ k p s) o).2

/-- The vertex at offset `o` of the gadget of variable `p`. -/
def vdec (p o : ℕ) : VA :=
  if o < 21 then .nd (.tr p true 0 0) o
  else if o = 21 then .f0 p
  else if o < 43 then .nd (.tr p false 0 0) (o - 22)
  else if o < TO Φ k p true + fsz (depth Φ) then tdecA Φ p true (o - TO Φ k p true)
  else if o < TO Φ k p false then ldecA Φ k p true (o - TO Φ k p true - fsz (depth Φ))
  else if o < TO Φ k p false + fsz (depth Φ) then tdecA Φ p false (o - TO Φ k p false)
  else ldecA Φ k p false (o - TO Φ k p false - fsz (depth Φ))

/-- The sizes of the variable gadgets. -/
def vsz : List ℕ := (vars Φ).map (vszv (depth Φ) k (occL Φ 0))

/-- The vertex at position `n`. -/
def dec (n : ℕ) : VA :=
  if n < 4 * Φ.length then (if n % 4 = 0 then .q (n / 4) else .port (n / 4) (n % 4 - 1))
  else vdec Φ k (bfind (vsz Φ k) (n - 4 * Φ.length)).1 (bfind (vsz Φ k) (n - 4 * Φ.length)).2

/-! ### Layout identities -/

theorem lsz_sum (p : ℕ) (s : Bool) : (lsz Φ k p s).sum = LT Φ k p s := by
  rw [lsz, LT, ← sum_llsz]

theorem lsz_pre (p : ℕ) (s : Bool) (t : ℕ) (ht : t ≤ 2 ^ depth Φ) :
    ((lsz Φ k p s).take t).sum = llPre k (np Φ p s) t := by
  rw [lsz, ← List.map_take, List.take_range, show min t (2 ^ depth Φ) = t by omega, sum_llsz]

theorem vszv_eq (p : ℕ) (hp : p < nvar Φ) :
    vszv (depth Φ) k (occL Φ 0) (vars Φ)[p] =
      TO Φ k p false + fsz (depth Φ) + LT Φ k p false := by
  simp only [vszv, TO, LT, np, PL, vr_eq Φ p hp, Bool.false_eq_true, ↓reduceIte]

theorem TS_eq (p : ℕ) (s : Bool) : TS Φ k p s = VS Φ k p + TO Φ k p s := by
  cases s <;> simp [TS, TO, LT, Nat.add_assoc]

theorem HP_eq (p : ℕ) (s : Bool) : HP Φ k p s = VS Φ k p + if s then 0 else 22 := by
  cases s <;> simp [HP]

theorem LP_eq (p : ℕ) (s : Bool) (t : ℕ) :
    LP Φ k p s t = VS Φ k p + TO Φ k p s + fsz (depth Φ) + llPre k (np Φ p s) t := by
  rw [LP, TS_eq]

theorem TO_true_le (p : ℕ) : TO Φ k p true + fsz (depth Φ) + LT Φ k p true = TO Φ k p false := by
  simp [TO]

theorem vs_take (p : ℕ) : VS Φ k p = 4 * Φ.length + ((vsz Φ k).take p).sum := by
  rw [VS, vsz, List.map_take]

theorem vsz_get (p : ℕ) (hp : p < (vsz Φ k).length) :
    (vsz Φ k)[p] = TO Φ k p false + fsz (depth Φ) + LT Φ k p false := by
  have hp' : p < nvar Φ := by simpa [vsz, nvar] using hp
  simp only [vsz, List.getElem_map]
  exact vszv_eq Φ k p hp'

theorem length_vsz : (vsz Φ k).length = nvar Φ := by simp [vsz, nvar]

theorem card_eq : (gadgetCode Φ k).1 = 4 * Φ.length + (vsz Φ k).sum :=
  (gadgetCode_spec Φ k).1

/-! ### Decoding inside a variable gadget -/

theorem dec_var (p : ℕ) (hp : p < nvar Φ) (o : ℕ)
    (ho : o < TO Φ k p false + fsz (depth Φ) + LT Φ k p false) :
    dec Φ k (VS Φ k p + o) = vdec Φ k p o := by
  have hp' : p < (vsz Φ k).length := by rwa [length_vsz]
  have hb := bfind_pre (vsz Φ k) p o hp' (by rwa [vsz_get])
  rw [dec, vs_take, if_neg (by omega),
    show 4 * Φ.length + ((vsz Φ k).take p).sum + o - 4 * Φ.length =
      ((vsz Φ k).take p).sum + o by omega, hb]

theorem vdec_tree (p : ℕ) (s : Bool) (o : ℕ) (ho : o < fsz (depth Φ)) :
    vdec Φ k p (TO Φ k p s + o) = tdecA Φ p s o := by
  have h1 := TO_true_le Φ k p
  cases s
  · simp only [vdec]
    simp only [TO, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel_left]
  · simp only [vdec]
    simp only [TO, ↓reduceIte] at h1 ⊢
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_pos (by omega),
      Nat.add_sub_cancel_left]

theorem vdec_leaf (p : ℕ) (s : Bool) (o : ℕ) (ho : o < LT Φ k p s) :
    vdec Φ k p (TO Φ k p s + fsz (depth Φ) + o) = ldecA Φ k p s o := by
  have h1 := TO_true_le Φ k p
  cases s
  · simp only [vdec]
    simp only [TO, Bool.false_eq_true, ↓reduceIte] at h1 ⊢
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_neg (by omega), if_neg (by omega)]
    congr 1
    omega
  · simp only [vdec]
    simp only [TO, ↓reduceIte] at h1 ⊢
    rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega),
      if_pos (by omega)]
    congr 1
    omega

theorem ldecA_step (p : ℕ) (s : Bool) (t r : ℕ) (ht : t < 2 ^ depth Φ)
    (hr : r < llsz k (np Φ p s) t) :
    ldecA Φ k p s (llPre k (np Φ p s) t + r) = sdec Φ p s t r := by
  have hb := bfind_pre (lsz Φ k p s) t r (by simpa [lsz] using ht) (by simpa [lsz] using hr)
  rw [lsz_pre Φ k p s t ht.le] at hb
  rw [ldecA, hb]

theorem tdecA_jo (p : ℕ) (s : Bool) (d x r : ℕ) (hd : d < depth Φ) (hx : x < 2 ^ d)
    (hr : r < 45) : tdecA Φ p s (jo (depth Φ) d x + r) = jdec p s d x r := by
  rw [tdecA, tdec_jo _ d x r hd hx hr]

theorem LT_ge (p : ℕ) (s : Bool) (t : ℕ) (ht : t < 2 ^ depth Φ) :
    llPre k (np Φ p s) t + llsz k (np Φ p s) t ≤ LT Φ k p s := by
  rw [← lsz_sum, ← lsz_pre Φ k p s t ht.le,
    show llsz k (np Φ p s) t = (lsz Φ k p s)[t]'(by simpa [lsz] using ht) by simp [lsz],
    ← take_succ_sum _ _ (by simpa [lsz] using ht)]
  exact take_sum_le _ _

/-- The bound on positions inside the gadget of variable `p`. -/
theorem VS_succ (p : ℕ) (hp : p < nvar Φ) :
    VS Φ k p + (TO Φ k p false + fsz (depth Φ) + LT Φ k p false) ≤ (gadgetCode Φ k).1 := by
  have hp' : p < (vsz Φ k).length := by rwa [length_vsz]
  rw [card_eq, vs_take, ← vsz_get Φ k p hp', Nat.add_assoc, ← take_succ_sum _ _ hp']
  exact Nat.add_le_add_left (take_sum_le _ _) _

/-! ### `dec` inverts `pos` -/

theorem TO_le (p : ℕ) (s : Bool) : TO Φ k p s ≤ TO Φ k p false := by
  cases s <;> simp [TO]; omega

theorem TO_end (p : ℕ) (s : Bool) :
    TO Φ k p s + fsz (depth Φ) + LT Φ k p s ≤ TO Φ k p false + fsz (depth Φ) + LT Φ k p false := by
  cases s
  · exact le_rfl
  · rw [TO_true_le]; omega

theorem llsz_wire (np t : ℕ) (ht : t < np) : llsz k np t = 44 * k := by simp [llsz, ht]

theorem llsz_tail (np t : ℕ) (ht : np ≤ t) : llsz k np t = 2 := by
  simp [llsz, Nat.not_lt.2 ht]

/-- A valid address of a variable gadget sits at `VS p + o` for an offset `o` that `vdec`
decodes back to it. -/
theorem var_pos (α : VA) (hα : Valid Φ k α) (hq : ∀ j, α ≠ .q j) (hport : ∀ j r, α ≠ .port j r) :
    ∃ p < nvar Φ, ∃ o < TO Φ k p false + fsz (depth Φ) + LT Φ k p false,
      pos Φ k α = VS Φ k p + o ∧ vdec Φ k p o = α := by
  have hTO := TO_true_le Φ k
  rcases α with j | ⟨j, r⟩ | p | ⟨p, s, d, x⟩ | ⟨p, s, d, x, b⟩ | ⟨p, s, t, i⟩ | ⟨p, s, t⟩ |
    ⟨p, s, t⟩ | ⟨n, o⟩
  · exact absurd rfl (hq j)
  · exact absurd rfl (hport j r)
  · refine ⟨p, hα, 21, by simp [TO]; omega, rfl, by simp [vdec]⟩
  · obtain ⟨hp, hd, hx⟩ := hα
    have hle := jo_add_le _ d x hd hx
    refine ⟨p, hp, TO Φ k p s + (jo (depth Φ) d x + 0), ?_, ?_, ?_⟩
    · have := TO_le Φ k p s; omega
    · simp [pos, TS_eq, Nat.add_assoc]
    · rw [vdec_tree _ _ _ _ _ (by omega), tdecA_jo _ _ _ _ _ _ hd hx (by omega)]
      simp [jdec]
  · obtain ⟨hp, hd, hx, hb⟩ := hα
    have hle := jo_add_le _ d x hd hx
    refine ⟨p, hp, TO Φ k p s + (jo (depth Φ) d x + (1 + 22 * b)), ?_, ?_, ?_⟩
    · have := TO_le Φ k p s; interval_cases b <;> omega
    · simp [pos, TS_eq, Nat.add_assoc]
    · rw [vdec_tree _ _ _ _ _ (by interval_cases b <;> omega),
        tdecA_jo _ _ _ _ _ _ hd hx (by interval_cases b <;> omega)]
      interval_cases b <;> simp [jdec]
  · obtain ⟨hp, ht, hi⟩ := hα
    have ht' : t < 2 ^ depth Φ := lt_of_lt_of_le ht (np_le Φ p s)
    have hL := LT_ge Φ k p s t ht'
    rw [llsz_wire k _ _ ht] at hL
    refine ⟨p, hp, TO Φ k p s + fsz (depth Φ) + (llPre k (np Φ p s) t + 22 * i), ?_, ?_, ?_⟩
    · have := TO_end Φ k p s; omega
    · simp only [pos, LP_eq]; ring
    · rw [vdec_leaf _ _ _ _ _ (by omega), ldecA_step _ _ _ _ _ _ ht' (by
        rw [llsz_wire k _ _ ht]; omega)]
      simp [sdec, ht]
  · obtain ⟨hp, ht, ht'⟩ := hα
    have hL := LT_ge Φ k p s t ht'
    rw [llsz_tail k _ _ ht] at hL
    refine ⟨p, hp, TO Φ k p s + fsz (depth Φ) + (llPre k (np Φ p s) t + 0), ?_, ?_, ?_⟩
    · have := TO_end Φ k p s; omega
    · simp only [pos, LP_eq]; ring
    · rw [vdec_leaf _ _ _ _ _ (by omega), ldecA_step _ _ _ _ _ _ ht' (by
        rw [llsz_tail k _ _ ht]; omega)]
      simp [sdec, Nat.not_lt.2 ht]
  · obtain ⟨hp, ht, ht'⟩ := hα
    have hL := LT_ge Φ k p s t ht'
    rw [llsz_tail k _ _ ht] at hL
    refine ⟨p, hp, TO Φ k p s + fsz (depth Φ) + (llPre k (np Φ p s) t + 1), ?_, ?_, ?_⟩
    · have := TO_end Φ k p s; omega
    · simp only [pos, LP_eq]; ring
    · rw [vdec_leaf _ _ _ _ _ (by omega), ldecA_step _ _ _ _ _ _ ht' (by
        rw [llsz_tail k _ _ ht]; omega)]
      simp [sdec, Nat.not_lt.2 ht]
  · obtain ⟨hn, ho⟩ := hα
    rcases n with ⟨p, s, d, x⟩ | ⟨p, s, t, i⟩
    · obtain ⟨hp, hd, hx⟩ := hn
      rcases d with _ | d
      · have : x = 0 := by simpa using hx
        subst this
        cases s
        · refine ⟨p, hp, 22 + o, by simp [TO]; omega, ?_, ?_⟩
          · simp [pos, npos, HP]; ring
          · simp only [vdec]
            rw [if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            simp
        · refine ⟨p, hp, o, by simp [TO]; omega, ?_, ?_⟩
          · simp [pos, npos, HP]
          · simp only [vdec]
            rw [if_pos (by omega)]
      · have hd' : d < depth Φ := by omega
        have hx' : x / 2 < 2 ^ d := by rw [pow_succ_two] at hx; omega
        have hle := jo_add_le _ d (x / 2) hd' hx'
        refine ⟨p, hp, TO Φ k p s + (jo (depth Φ) d (x / 2) + (2 + 22 * (x % 2) + o)), ?_, ?_, ?_⟩
        · have := TO_le Φ k p s; omega
        · simp only [pos, npos, TS_eq]; ring
        · rw [vdec_tree _ _ _ _ _ (by omega), tdecA_jo _ _ _ _ _ _ hd' hx' (by omega)]
          simp only [jdec]
          rcases Nat.mod_two_eq_zero_or_one x with h | h
          · rw [h, if_neg (by omega), if_neg (by omega), if_pos (by omega)]
            congr 2
            · omega
            · omega
          · rw [h, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            congr 2
            · omega
            · omega
    · obtain ⟨hp, ht, hi⟩ := hn
      have ht' : t < 2 ^ depth Φ := lt_of_lt_of_le ht (np_le Φ p s)
      have hL := LT_ge Φ k p s t ht'
      rw [llsz_wire k _ _ ht] at hL
      refine ⟨p, hp, TO Φ k p s + fsz (depth Φ) + (llPre k (np Φ p s) t + (22 * i + 1 + o)),
        ?_, ?_, ?_⟩
      · have := TO_end Φ k p s; omega
      · simp only [pos, npos, LP_eq]; ring
      · rw [vdec_leaf _ _ _ _ _ (by omega), ldecA_step _ _ _ _ _ _ ht' (by
          rw [llsz_wire k _ _ ht]; omega)]
        simp only [sdec, ht, if_true]
        rw [if_neg (by omega)]
        congr 2
        · omega
        · omega

/-- `dec` inverts `pos` on valid addresses. -/
theorem dec_pos (α : VA) (hα : Valid Φ k α) : dec Φ k (pos Φ k α) = α := by
  by_cases hq : ∃ j, α = .q j
  · obtain ⟨j, rfl⟩ := hq
    have hj : j < Φ.length := hα
    dsimp only [pos]
    unfold dec
    rw [if_pos (by omega), if_pos (by omega)]
    congr 1
    omega
  by_cases hport : ∃ j r, α = .port j r
  · obtain ⟨j, r, rfl⟩ := hport
    obtain ⟨hj, hr⟩ := hα
    dsimp only [pos]
    unfold dec
    rw [if_pos (by omega), if_neg (by omega)]
    congr 1 <;> omega
  push_neg at hq hport
  obtain ⟨p, hp, o, ho, hpos, hv⟩ := var_pos Φ k α hα hq hport
  rw [hpos, dec_var Φ k p hp o ho, hv]

/-- Positions of valid addresses are below `N`. -/
theorem pos_lt (α : VA) (hα : Valid Φ k α) : pos Φ k α < (gadgetCode Φ k).1 := by
  by_cases hq : ∃ j, α = .q j
  · obtain ⟨j, rfl⟩ := hq
    have : j < Φ.length := hα
    rw [card_eq]; simp only [pos]; omega
  by_cases hport : ∃ j r, α = .port j r
  · obtain ⟨j, r, rfl⟩ := hport
    obtain ⟨hj, hr⟩ := hα
    rw [card_eq]; simp only [pos]; omega
  push_neg at hq hport
  obtain ⟨p, hp, o, ho, hpos, -⟩ := var_pos Φ k α hα hq hport
  have := VS_succ Φ k p hp
  omega

/-- Positions are injective on valid addresses. -/
theorem pos_inj (α β : VA) (hα : Valid Φ k α) (hβ : Valid Φ k β)
    (h : pos Φ k α = pos Φ k β) : α = β := by
  rw [← dec_pos Φ k α hα, ← dec_pos Φ k β hβ, h]

/-! ### Every position is decoded to a valid address -/

theorem vdec_spec (p : ℕ) (hp : p < nvar Φ) (o : ℕ)
    (ho : o < TO Φ k p false + fsz (depth Φ) + LT Φ k p false) :
    Valid Φ k (vdec Φ k p o) ∧ pos Φ k (vdec Φ k p o) = VS Φ k p + o := by
  have hTO := TO_true_le Φ k p
  have hD := one_le_depth Φ
  -- the tree of side `s`
  have htree : ∀ s o', o' < fsz (depth Φ) →
      Valid Φ k (tdecA Φ p s o') ∧ pos Φ k (tdecA Φ p s o') = VS Φ k p + TO Φ k p s + o' := by
    intro s o' ho'
    obtain ⟨i1, i2, i3, i4⟩ := tdec_spec _ o' ho'
    rcases ht : tdec (depth Φ) o' with ⟨d, x, r⟩
    rw [ht] at i1 i2 i3 i4
    dsimp only at i1 i2 i3 i4
    simp only [tdecA, ht, jdec]
    have hTS := TS_eq Φ k p s
    split_ifs with h0 h1 h2 h3
    · exact ⟨⟨hp, i1, i2⟩, by simp only [pos]; omega⟩
    · exact ⟨⟨hp, i1, i2, by omega⟩, by simp only [pos]; omega⟩
    · refine ⟨⟨⟨hp, by omega, by rw [pow_succ_two]; omega⟩, by omega⟩, ?_⟩
      have hnc := npos_child Φ k p s d x 0 (by omega)
      simp only [Nat.add_zero, Nat.mul_zero] at hnc
      simp only [pos, hnc]
      omega
    · exact ⟨⟨hp, i1, i2, le_rfl⟩, by simp only [pos]; omega⟩
    · refine ⟨⟨⟨hp, by omega, by rw [pow_succ_two]; omega⟩, by omega⟩, ?_⟩
      have hnc := npos_child Φ k p s d x 1 le_rfl
      simp only [pos, hnc]
      omega
  -- the leaf loop of side `s`
  have hleaf : ∀ s o', o' < LT Φ k p s →
      Valid Φ k (ldecA Φ k p s o') ∧
        pos Φ k (ldecA Φ k p s o') = VS Φ k p + TO Φ k p s + fsz (depth Φ) + o' := by
    intro s o' ho'
    obtain ⟨t, ht, r, hr, h1, h2⟩ := bfind_spec (lsz Φ k p s) o' (by rwa [lsz_sum])
    have ht' : t < 2 ^ depth Φ := by simpa [lsz] using ht
    rw [lsz_pre Φ k p s t ht'.le] at h2
    simp only [lsz, List.getElem_map, List.getElem_range] at hr
    simp only [ldecA, h1, sdec]
    have hLP := LP_eq Φ k p s t
    split_ifs with h3 h4 h5
    · rw [llsz_wire k _ _ h3] at hr
      exact ⟨⟨hp, h3, by omega⟩, by simp only [pos]; omega⟩
    · rw [llsz_wire k _ _ h3] at hr
      exact ⟨⟨⟨hp, h3, by omega⟩, by omega⟩, by simp only [pos, npos]; omega⟩
    · exact ⟨⟨hp, by omega, ht'⟩, by simp only [pos]; omega⟩
    · rw [llsz_tail k _ _ (by omega)] at hr
      exact ⟨⟨hp, by omega, ht'⟩, by simp only [pos]; omega⟩
  simp only [vdec]
  split_ifs with h1 h2 h3 h4 h5 h6
  · exact ⟨⟨⟨hp, by omega, by simp⟩, by omega⟩, by simp [pos, npos, HP]⟩
  · exact ⟨hp, by simp only [pos]; omega⟩
  · exact ⟨⟨⟨hp, by omega, by simp⟩, by omega⟩, by simp [pos, npos, HP]; omega⟩
  · obtain ⟨v, e⟩ := htree true (o - TO Φ k p true) (by simp [TO] at h4 h3 ⊢; omega)
    exact ⟨v, by rw [e]; have : TO Φ k p true = 43 := rfl; omega⟩
  · obtain ⟨v, e⟩ := hleaf true (o - TO Φ k p true - fsz (depth Φ)) (by omega)
    exact ⟨v, by rw [e]; omega⟩
  · obtain ⟨v, e⟩ := htree false (o - TO Φ k p false) (by omega)
    exact ⟨v, by rw [e]; omega⟩
  · obtain ⟨v, e⟩ := hleaf false (o - TO Φ k p false - fsz (depth Φ)) (by omega)
    exact ⟨v, by rw [e]; omega⟩

/-- Every position below `N` is the position of a valid address. -/
theorem dec_spec (n : ℕ) (hn : n < (gadgetCode Φ k).1) :
    Valid Φ k (dec Φ k n) ∧ pos Φ k (dec Φ k n) = n := by
  rw [card_eq] at hn
  by_cases h1 : n < 4 * Φ.length
  · simp only [dec, h1, if_true]
    split_ifs with h2
    · exact ⟨show n / 4 < Φ.length by omega, by simp only [pos]; omega⟩
    · exact ⟨⟨by omega, by omega⟩, by simp only [pos]; omega⟩
  · obtain ⟨p, hp, o, ho, hb, hs⟩ := bfind_spec (vsz Φ k) (n - 4 * Φ.length) (by omega)
    have hp' : p < nvar Φ := by rwa [length_vsz] at hp
    rw [vsz_get Φ k p hp] at ho
    simp only [dec, h1, if_false, hb]
    obtain ⟨v, e⟩ := vdec_spec Φ k p hp' o ho
    refine ⟨v, ?_⟩
    rw [e, vs_take]
    omega

end Dec

end ReadabilityThreeBipartiteNpComplete.Red
