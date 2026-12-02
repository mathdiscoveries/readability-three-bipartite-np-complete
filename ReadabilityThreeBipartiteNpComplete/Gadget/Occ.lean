/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Gadget.Run
import Mathlib.Tactic.Ring
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false

/-! The output of the builder in index form: the clause loop, the ports of each literal, the
leaf loops and the variable gadgets, with their sizes. Every port fits on a leaf: a literal
occurs at most `maxOcc Φ ≤ 2 ^ depth Φ` times. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete.Red

open ReadabilityThreeBipartiteNpComplete

/-! ### The clause loop -/

/-- The `r`-th literal of clause `j`. -/
def litAt (Φ : CNF3) (j r : ℕ) : Lit := (Φ.getD j default).lits.getD r default

/-- The occurrence list of the clause loop started at `n`. -/
def occL : CNF3 → ℕ → List (Lit × ℕ)
  | [], _ => []
  | C :: Φ, n => (C.1, n + 1) :: (C.2.1, n + 2) :: (C.2.2, n + 3) :: occL Φ (n + 4)

/-- The clause edges: `q = n + 4j` joined to its ports `n + 4j + 1 + r`. -/
def ClE (m n : ℕ) (e : ℕ × ℕ) : Prop :=
  ∃ j < m, ∃ r < 3, e = (n + 4 * j, n + 4 * j + 1 + r)

theorem clE_succ (m n : ℕ) (e : ℕ × ℕ) :
    ClE (m + 1) n e ↔ e = (n, n + 1) ∨ e = (n, n + 2) ∨ e = (n, n + 3) ∨ ClE m (n + 4) e := by
  constructor
  · rintro ⟨j, hj, r, hr, rfl⟩
    rcases j with _ | j
    · interval_cases r <;> simp
    · refine Or.inr (Or.inr (Or.inr ⟨j, by omega, r, hr, ?_⟩))
      simp only [Prod.mk.injEq]
      omega
  · rintro (rfl | rfl | rfl | ⟨j, hj, r, hr, rfl⟩)
    · exact ⟨0, by omega, 0, by omega, by simp⟩
    · exact ⟨0, by omega, 1, by omega, by simp⟩
    · exact ⟨0, by omega, 2, by omega, by simp⟩
    · refine ⟨j + 1, by omega, r, hr, ?_⟩
      simp only [Prod.mk.injEq]
      omega

theorem mapS_clStep (Φ : CNF3) (n : ℕ) (E : List (ℕ × ℕ)) :
    (mapS clStep Φ (n, E)).1.flatten = occL Φ n ∧ (mapS clStep Φ (n, E)).2.1 = n + 4 * Φ.length ∧
    ∀ e, e ∈ (mapS clStep Φ (n, E)).2.2 ↔ e ∈ E ∨ ClE Φ.length n e := by
  induction Φ generalizing n E with
  | nil => simp [mapS, occL, ClE]
  | cons C Φ ih =>
    obtain ⟨h1, h2, h3⟩ := ih (n + 4) ((n, n + 3) :: (n, n + 2) :: (n, n + 1) :: E)
    simp only [mapS, clStep, List.flatten_cons, List.length_cons] at h1 h2 h3 ⊢
    refine ⟨by rw [h1]; rfl, by rw [h2]; ring, fun e => ?_⟩
    rw [h3, clE_succ]
    simp only [List.mem_cons]
    tauto

theorem litAt_cons_zero (C : Clause) (Φ : CNF3) :
    litAt (C :: Φ) 0 0 = C.1 ∧ litAt (C :: Φ) 0 1 = C.2.1 ∧ litAt (C :: Φ) 0 2 = C.2.2 :=
  ⟨rfl, rfl, rfl⟩

theorem litAt_cons_succ (C : Clause) (Φ : CNF3) (j r : ℕ) :
    litAt (C :: Φ) (j + 1) r = litAt Φ j r := rfl

theorem mem_occL (Φ : CNF3) (n : ℕ) (l : Lit) (v : ℕ) :
    (l, v) ∈ occL Φ n ↔ ∃ j < Φ.length, ∃ r < 3, v = n + 4 * j + 1 + r ∧ l = litAt Φ j r := by
  induction Φ generalizing n with
  | nil => simp [occL]
  | cons C Φ ih =>
    simp only [occL, List.mem_cons, Prod.mk.injEq, ih, List.length_cons]
    constructor
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨j, hj, r, hr, rfl, rfl⟩)
      · exact ⟨0, by omega, 0, by omega, by omega, rfl⟩
      · exact ⟨0, by omega, 1, by omega, by omega, rfl⟩
      · exact ⟨0, by omega, 2, by omega, by omega, rfl⟩
      · exact ⟨j + 1, by omega, r, hr, by omega, rfl⟩
    · rintro ⟨j, hj, r, hr, rfl, rfl⟩
      rcases j with _ | j
      · interval_cases r
        · exact Or.inl ⟨rfl, by omega⟩
        · exact Or.inr (Or.inl ⟨rfl, by omega⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨rfl, by omega⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨j, by omega, r, hr, by omega, rfl⟩))

theorem occL_fst (Φ : CNF3) (n : ℕ) : (occL Φ n).map Prod.fst = Φ.flatMap Clause.lits := by
  induction Φ generalizing n with
  | nil => rfl
  | cons C Φ ih => simp [occL, ih, Clause.lits]

theorem occL_snd_gt (Φ : CNF3) (n : ℕ) : ∀ o ∈ occL Φ n, n < o.2 := by
  intro o ho
  obtain ⟨j, -, r, -, h, -⟩ := (mem_occL Φ n o.1 o.2).1 ho
  omega

theorem occL_pairwise (Φ : CNF3) (n : ℕ) : ((occL Φ n).map Prod.snd).Pairwise (· < ·) := by
  induction Φ generalizing n with
  | nil => simp [occL]
  | cons C Φ ih =>
    have hg := occL_snd_gt Φ (n + 4)
    simp only [occL, List.map_cons, List.pairwise_cons, List.mem_cons, List.mem_map]
    refine ⟨?_, ⟨?_, ⟨?_, ih (n + 4)⟩⟩⟩
    · rintro a (rfl | rfl | ⟨o, ho, rfl⟩)
      · omega
      · omega
      · have := hg o ho; omega
    · rintro a (rfl | ⟨o, ho, rfl⟩)
      · omega
      · have := hg o ho; omega
    · rintro a ⟨o, ho, rfl⟩
      have := hg o ho; omega

theorem mem_flatMap_lits (Φ : CNF3) (l : Lit) :
    l ∈ Φ.flatMap Clause.lits ↔ ∃ j < Φ.length, ∃ r < 3, l = litAt Φ j r := by
  rw [← occL_fst Φ 0, List.mem_map]
  constructor
  · rintro ⟨⟨l', v⟩, h, rfl⟩
    obtain ⟨j, hj, r, hr, -, rfl⟩ := (mem_occL Φ 0 l' v).1 h
    exact ⟨j, hj, r, hr, rfl⟩
  · rintro ⟨j, hj, r, hr, rfl⟩
    exact ⟨(litAt Φ j r, 0 + 4 * j + 1 + r), (mem_occL Φ 0 _ _).2 ⟨j, hj, r, hr, rfl, rfl⟩, rfl⟩

theorem length_flatMap_lits (Φ : CNF3) : (Φ.flatMap Clause.lits).length = 3 * Φ.length := by
  induction Φ with
  | nil => rfl
  | cons C Φ ih => simp [Clause.lits, ih]; ring

/-! ### Ports -/

theorem mem_portsOf (Φ : CNF3) (n : ℕ) (l : Lit) (v : ℕ) :
    v ∈ portsOf (occL Φ n) l ↔
      ∃ j < Φ.length, ∃ r < 3, v = n + 4 * j + 1 + r ∧ litAt Φ j r = l := by
  simp only [portsOf, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨l', v'⟩, ⟨h, rfl⟩, rfl⟩
    obtain ⟨j, hj, r, hr, rfl, rfl⟩ := (mem_occL Φ n _ _).1 h
    exact ⟨j, hj, r, hr, rfl, rfl⟩
  · rintro ⟨j, hj, r, hr, rfl, rfl⟩
    exact ⟨(litAt Φ j r, n + 4 * j + 1 + r), ⟨(mem_occL Φ n _ _).2 ⟨j, hj, r, hr, rfl, rfl⟩,
      rfl⟩, rfl⟩

theorem portsOf_nodup (Φ : CNF3) (n : ℕ) (l : Lit) : (portsOf (occL Φ n) l).Nodup :=
  ((occL_pairwise Φ n).imp Nat.ne_of_lt).sublist (List.filter_sublist.map _)

theorem length_portsOf (Φ : CNF3) (n : ℕ) (l : Lit) :
    (portsOf (occL Φ n) l).length = (Φ.flatMap Clause.lits).count l := by
  rw [List.count_eq_length_filter, ← occL_fst Φ n, List.filter_map, List.length_map, portsOf,
    List.length_map]
  rfl

theorem le_foldr_max (L : List ℕ) (x : ℕ) (h : x ∈ L) : x ≤ L.foldr max 0 := by
  induction L with
  | nil => simp at h
  | cons a L ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (ih h) (le_max_right _ _)

theorem count_le_maxOcc (Φ : CNF3) (l : Lit) : (Φ.flatMap Clause.lits).count l ≤ maxOcc Φ := by
  by_cases hl : l ∈ Φ.flatMap Clause.lits
  · exact le_foldr_max _ _ (List.mem_map.2 ⟨l, hl, rfl⟩)
  · rw [List.count_eq_zero.2 hl]
    exact Nat.zero_le _

theorem maxOcc_le_pow (Φ : CNF3) : maxOcc Φ ≤ 2 ^ depth Φ :=
  le_trans (Nat.le_pow_clog (by norm_num) _)
    (Nat.pow_le_pow_right (by norm_num) (le_max_right _ _))

/-- Every literal has at most `2 ^ depth Φ` ports, so all of them reach a leaf. -/
theorem length_portsOf_le (Φ : CNF3) (n : ℕ) (l : Lit) :
    (portsOf (occL Φ n) l).length ≤ 2 ^ depth Φ := by
  rw [length_portsOf]
  exact le_trans (count_le_maxOcc Φ l) (maxOcc_le_pow Φ)

/-! ### Variables -/

theorem mem_vars (Φ : CNF3) (i : ℕ) :
    i ∈ vars Φ ↔ ∃ j < Φ.length, ∃ r < 3, (litAt Φ j r).1 = i := by
  simp only [vars, List.mem_dedup, List.mem_map, mem_flatMap_lits]
  constructor
  · rintro ⟨l, ⟨j, hj, r, hr, rfl⟩, rfl⟩
    exact ⟨j, hj, r, hr, rfl⟩
  · rintro ⟨j, hj, r, hr, rfl⟩
    exact ⟨_, ⟨j, hj, r, hr, rfl⟩, rfl⟩

theorem vars_nodup (Φ : CNF3) : (vars Φ).Nodup := List.nodup_dedup _

theorem length_vars_le (Φ : CNF3) : (vars Φ).length ≤ 3 * Φ.length := by
  rw [← length_flatMap_lits, vars]
  exact le_trans (List.Sublist.length_le (List.dedup_sublist _)) (by simp)

/-- The ports of the literals of distinct variables are at most all the occurrences. -/
theorem ind_eq (l : Lit) (a : ℕ) :
    ((if l == (a, true) then 1 else 0) + (if l == (a, false) then 1 else 0) : ℕ) =
      if a == l.1 then 1 else 0 := by
  obtain ⟨l1, l2⟩ := l
  cases l2 <;> by_cases h : l1 = a <;> simp [h, beq_iff_eq, Prod.mk.injEq] <;> omega

theorem sum_count_le (vs : List ℕ) (hvs : vs.Nodup) (L : List Lit) :
    (vs.map fun i => L.count (i, true) + L.count (i, false)).sum ≤ L.length := by
  induction L with
  | nil => simp
  | cons l L ih =>
    have key : ∀ ws : List ℕ,
        (ws.map fun i => (l :: L).count (i, true) + (l :: L).count (i, false)).sum =
          (ws.map fun i => L.count (i, true) + L.count (i, false)).sum + ws.count l.1 := by
      intro ws
      induction ws with
      | nil => simp
      | cons a ws ihw =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ihw, List.count_cons,
          List.count_cons, List.count_cons]
        have := ind_eq l a
        omega
    rw [key, List.length_cons]
    have := List.nodup_iff_count_le_one.1 hvs l.1
    omega

/-! ### Blocks of a fold -/

/-- A fold whose steps each add a block of vertices and edges: the counter adds the block sizes
and the edges are those of the blocks, each started at the sum of the sizes before it. -/
theorem foldl_blocks {α : Type} (f : α → St → St) (sz : α → ℕ) (R : α → ℕ → ℕ × ℕ → Prop)
    (hf : ∀ a s, (f a s).1 = s.1 + sz a ∧ ∀ e, e ∈ (f a s).2 ↔ e ∈ s.2 ∨ R a s.1 e)
    (L : List α) (s : St) :
    (L.foldl (fun s a => f a s) s).1 = s.1 + (L.map sz).sum ∧
    ∀ e, e ∈ (L.foldl (fun s a => f a s) s).2 ↔
      e ∈ s.2 ∨ ∃ p, ∃ hp : p < L.length, R L[p] (s.1 + ((L.take p).map sz).sum) e := by
  induction L generalizing s with
  | nil => simp
  | cons a L ih =>
    obtain ⟨h1, h2⟩ := hf a s
    obtain ⟨i1, i2⟩ := ih (f a s)
    refine ⟨by rw [List.foldl_cons, i1, h1]; simp; ring, fun e => ?_⟩
    rw [List.foldl_cons, i2, h2, h1]
    constructor
    · rintro ((h | h) | ⟨p, hp, h⟩)
      · exact Or.inl h
      · exact Or.inr ⟨0, by simp, by simpa using h⟩
      · exact Or.inr ⟨p + 1, by simp; omega, by simpa [Nat.add_assoc] using h⟩
    · rintro (h | ⟨p, hp, h⟩)
      · exact Or.inl (Or.inl h)
      · rcases p with _ | p
        · exact Or.inl (Or.inr (by simpa using h))
        · exact Or.inr ⟨p, by simp at hp; omega, by simpa [Nat.add_assoc] using h⟩

/-! ### Leaf loops -/

/-- The size of leaf-loop step `t`: a wire for `t < np`, a tail otherwise. -/
def llsz (k np t : ℕ) : ℕ := if t < np then 44 * k else 2

/-- The start of leaf-loop step `t`, relative to the start of the loop. -/
def llPre (k np t : ℕ) : ℕ := 44 * k * min t np + 2 * (t - min t np)

/-- The edges of leaf-loop step `t` started at `n`. -/
def LLE (L P : List ℕ) (k t n : ℕ) (e : ℕ × ℕ) : Prop :=
  (t < P.length ∧ e ∈ wireL L[t]! P[t]! k n) ∨
    (P.length ≤ t ∧ (e = (L[t]!, n) ∨ e = (n, n + 1)))

theorem llStep_spec (L P : List ℕ) (k t : ℕ) (s : St) :
    (llStep L P k t s).1 = s.1 + llsz k P.length t ∧
      ∀ e, e ∈ (llStep L P k t s).2 ↔ e ∈ s.2 ∨ LLE L P k t s.1 e := by
  unfold llStep LLE llsz
  by_cases ht : t < P.length
  · rw [List.getElem?_eq_getElem ht]
    simp only [ht, ↓reduceIte, true_and, List.mem_append, not_le.2 ht, false_and, or_false]
    intro e
    rw [getElem!_pos P t ht]
    tauto
  · rw [List.getElem?_eq_none (by omega)]
    simp only [ht, ↓reduceIte, false_and, false_or, List.mem_cons, not_lt.1 ht, true_and]
    intro e
    tauto

theorem sum_llsz (k np t : ℕ) : ((List.range t).map (llsz k np)).sum = llPre k np t := by
  induction t with
  | zero => simp [llPre]
  | succ t ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, llsz, llPre]
    by_cases h : t < np
    · simp only [h, ↓reduceIte]
      rw [show min (t + 1) np = t + 1 by omega, show min t np = t by omega]
      simp only [Nat.sub_self, Nat.mul_zero, Nat.add_zero]
      ring
    · simp only [h, ↓reduceIte]
      rw [show min (t + 1) np = np by omega, show min t np = np by omega]
      omega

theorem llRun_spec (L P : List ℕ) (k : ℕ) (s : St) :
    (llRun L P k s).1 = s.1 + llPre k P.length L.length ∧
      ∀ e, e ∈ (llRun L P k s).2 ↔
        e ∈ s.2 ∨ ∃ t < L.length, LLE L P k t (s.1 + llPre k P.length t) e := by
  obtain ⟨h1, h2⟩ := foldl_blocks (fun t s => llStep L P k t s) (llsz k P.length)
    (fun t n e => LLE L P k t n e) (fun t s => llStep_spec L P k t s) (List.range L.length) s
  refine ⟨by rw [llRun, h1, sum_llsz], fun e => ?_⟩
  rw [llRun, h2]
  simp only [List.length_range, List.getElem_range, List.take_range]
  constructor
  · rintro (h | ⟨t, ht, h⟩)
    · exact Or.inl h
    · refine Or.inr ⟨t, ht, ?_⟩
      rwa [show min t L.length = t by omega, sum_llsz] at h
  · rintro (h | ⟨t, ht, h⟩)
    · exact Or.inl h
    · refine Or.inr ⟨t, ht, ?_⟩
      rwa [show min t L.length = t by omega, sum_llsz]

/-! ### Variable gadgets and the whole construction -/

theorem length_leavesOf (root n d : ℕ) : (leavesOf root n d).length = 2 ^ d := by
  induction d generalizing root n with
  | zero => rfl
  | succ d ih => simp only [leavesOf, List.length_append, ih]; ring

/-- The edges added by one side of a variable: the fan-out tree below `root` started at `n`,
then its leaf loop with the ports `P`. -/
def SideE (D k : ℕ) (P : List ℕ) (root n : ℕ) (e : ℕ × ℕ) : Prop :=
  e ∈ fanL root n D ∨
    ∃ t < 2 ^ D, LLE (leavesOf root n D) P k t (n + fsz D + llPre k P.length t) e

theorem sideRun_spec (D k : ℕ) (P : List ℕ) (root : ℕ) (s : St) :
    (sideRun D k P root s).1 = s.1 + fsz D + llPre k P.length (2 ^ D) ∧
      ∀ e, e ∈ (sideRun D k P root s).2 ↔ e ∈ s.2 ∨ SideE D k P root s.1 e := by
  obtain ⟨h1, h2⟩ := llRun_spec (leavesOf root s.1 D) P k (s.1 + fsz D, fanL root s.1 D ++ s.2)
  rw [length_leavesOf] at h1 h2
  refine ⟨h1, fun e => ?_⟩
  rw [sideRun, h2, SideE, List.mem_append]
  tauto

/-- The number of vertices of the gadget of the variable `i`. -/
def vszv (D k : ℕ) (occ : List (Lit × ℕ)) (i : ℕ) : ℕ :=
  43 + fsz D + llPre k (portsOf occ (i, true)).length (2 ^ D) + fsz D +
    llPre k (portsOf occ (i, false)).length (2 ^ D)

/-- The edges of the gadget of the variable `i` started at `n`: the hub `n - (n + 21) - (n + 22)`
with the two `G₅₃` copies, and the two sides. -/
def VarE (D k : ℕ) (occ : List (Lit × ℕ)) (i n : ℕ) (e : ℕ × ℕ) : Prop :=
  e = (n + 21, n + 22) ∨ e = (n, n + 21) ∨ e ∈ nodeL (n + 22) ∨ e ∈ nodeL n ∨
    SideE D k (portsOf occ (i, true)) n (n + 43) e ∨
    SideE D k (portsOf occ (i, false)) (n + 22)
      (n + 43 + fsz D + llPre k (portsOf occ (i, true)).length (2 ^ D)) e

theorem varRun_spec (D k : ℕ) (occ : List (Lit × ℕ)) (i : ℕ) (s : St) :
    (varRun D k occ i s).1 = s.1 + vszv D k occ i ∧
      ∀ e, e ∈ (varRun D k occ i s).2 ↔ e ∈ s.2 ∨ VarE D k occ i s.1 e := by
  set s1 : St := (s.1 + 43,
    (s.1 + 21, s.1 + 22) :: (s.1, s.1 + 21) :: nodeL (s.1 + 22) ++ nodeL s.1 ++ s.2) with hs1
  obtain ⟨a1, a2⟩ := sideRun_spec D k (portsOf occ (i, true)) s.1 s1
  obtain ⟨b1, b2⟩ := sideRun_spec D k (portsOf occ (i, false)) (s.1 + 22)
    (sideRun D k (portsOf occ (i, true)) s.1 s1)
  refine ⟨?_, fun e => ?_⟩
  · rw [varRun, ← hs1, b1, a1, vszv]
    ring
  · rw [varRun, ← hs1, b2, a2, a1, VarE]
    simp only [hs1, List.mem_append, List.mem_cons]
    tauto

/-- The output of the builder in index form: `N = 4m + Σ` gadget sizes, and the edges are the
clause edges and the edges of each variable gadget, the `p`-th started after the earlier ones. -/
theorem gadgetCode_spec (Φ : CNF3) (k : ℕ) :
    (gadgetCode Φ k).1 = 4 * Φ.length + ((vars Φ).map (vszv (depth Φ) k (occL Φ 0))).sum ∧
      ∀ e, e ∈ (gadgetCode Φ k).2 ↔ ClE Φ.length 0 e ∨
        ∃ p, ∃ hp : p < (vars Φ).length, VarE (depth Φ) k (occL Φ 0) (vars Φ)[p]
          (4 * Φ.length + (((vars Φ).take p).map (vszv (depth Φ) k (occL Φ 0))).sum) e := by
  obtain ⟨c1, c2, c3⟩ := mapS_clStep Φ 0 []
  rw [gadgetCode_eq, c1]
  obtain ⟨h1, h2⟩ := foldl_blocks (fun i s => varRun (depth Φ) k (occL Φ 0) i s)
    (vszv (depth Φ) k (occL Φ 0)) (fun i n e => VarE (depth Φ) k (occL Φ 0) i n e)
    (fun i s => varRun_spec _ _ _ i s) (vars Φ) (mapS clStep Φ (0, [])).2
  refine ⟨by rw [h1, c2]; ring, fun e => ?_⟩
  rw [h2, c3, c2]
  simp only [List.not_mem_nil, false_or, Nat.zero_add]

end ReadabilityThreeBipartiteNpComplete.Red
