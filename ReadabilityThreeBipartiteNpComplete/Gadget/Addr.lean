/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Gadget.Mem
import Mathlib.Tactic.Ring

set_option autoImplicit false

/-! Addresses for the vertices of `G(Φ)`, their positions, and the abstract edge relation `AE`:
the edge list of `gadgetCode Φ k` is exactly the image of `AE` under positions
(`mem_gadgetCode`).

Variable `p` (the `p`-th entry of `vars Φ`) has side `s = true` (the literal `xᵢ`, hub node `g⁺`)
and side `s = false` (`¬xᵢ`, hub node `g⁻`). The fan-out tree of side `s` has tree nodes
`(d, x)`, `d ≤ D`, `x < 2 ^ d`, with `(0, 0)` the hub node; leaf `t` is `(D, t)`. Wire `t`
(`t < np`) has blocks `i < 2k` with the vertices `uᵢ` and the node `hᵢ`; tail `t` (`np ≤ t`)
has the vertices `a`, `b`. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete.Red

open ReadabilityThreeBipartiteNpComplete

/-! ### Layout data -/

/-- The number of variables. -/
def nvar (Φ : CNF3) : ℕ := (vars Φ).length

/-- The `p`-th variable. -/
def vr (Φ : CNF3) (p : ℕ) : ℕ := (vars Φ).getD p 0

/-- The ports of the literal of side `s` of the `p`-th variable. -/
def PL (Φ : CNF3) (p : ℕ) (s : Bool) : List ℕ := portsOf (occL Φ 0) (vr Φ p, s)

/-- The number of wires of side `s` of the `p`-th variable. -/
def np (Φ : CNF3) (p : ℕ) (s : Bool) : ℕ := (PL Φ p s).length

/-- The start of the gadget of the `p`-th variable. -/
def VS (Φ : CNF3) (k p : ℕ) : ℕ :=
  4 * Φ.length + (((vars Φ).take p).map (vszv (depth Φ) k (occL Φ 0))).sum

/-- The hub node of side `s`: `g⁺` at the start, `g⁻` at `+22`. -/
def HP (Φ : CNF3) (k p : ℕ) (s : Bool) : ℕ := if s then VS Φ k p else VS Φ k p + 22

/-- The start of the fan-out tree of side `s`. -/
def TS (Φ : CNF3) (k p : ℕ) (s : Bool) : ℕ :=
  if s then VS Φ k p + 43 else VS Φ k p + 43 + fsz (depth Φ) + llPre k (np Φ p true) (2 ^ depth Φ)

/-- The start of step `t` of the leaf loop of side `s`. -/
def LP (Φ : CNF3) (k p : ℕ) (s : Bool) (t : ℕ) : ℕ :=
  TS Φ k p s + fsz (depth Φ) + llPre k (np Φ p s) t

theorem vr_eq (Φ : CNF3) (p : ℕ) (hp : p < nvar Φ) : vr Φ p = (vars Φ)[p] := by
  simp [vr, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp]

/-! ### Addresses -/

/-- The `G₅₃` nodes: tree node `(d, x)` of side `s`, and the node `hᵢ` of wire `t`. -/
inductive NA
  | tr (p : ℕ) (s : Bool) (d x : ℕ)
  | wh (p : ℕ) (s : Bool) (t i : ℕ)
  deriving DecidableEq

/-- The vertices: clause vertices, ports, hub middles `f₀`, junction vertices `z` and `f_b`,
wire vertices `uᵢ`, tail vertices `a`, `b`, and vertex `o ≤ 20` of a `G₅₃` node (`o = 0` is
its root). -/
inductive VA
  | q (j : ℕ)
  | port (j r : ℕ)
  | f0 (p : ℕ)
  | z (p : ℕ) (s : Bool) (d x : ℕ)
  | f (p : ℕ) (s : Bool) (d x b : ℕ)
  | u (p : ℕ) (s : Bool) (t i : ℕ)
  | ta (p : ℕ) (s : Bool) (t : ℕ)
  | tb (p : ℕ) (s : Bool) (t : ℕ)
  | nd (n : NA) (o : ℕ)
  deriving DecidableEq

section Pos

variable (Φ : CNF3) (k : ℕ)

/-- The position of the root of a node. -/
def npos : NA → ℕ
  | .tr p s 0 _ => HP Φ k p s
  | .tr p s (d + 1) y => TS Φ k p s + jo (depth Φ) d (y / 2) + 2 + 22 * (y % 2)
  | .wh p s t i => LP Φ k p s t + 22 * i + 1

/-- The position of a vertex. -/
def pos : VA → ℕ
  | .q j => 4 * j
  | .port j r => 4 * j + 1 + r
  | .f0 p => VS Φ k p + 21
  | .z p s d x => TS Φ k p s + jo (depth Φ) d x
  | .f p s d x b => TS Φ k p s + jo (depth Φ) d x + 1 + 22 * b
  | .u p s t i => LP Φ k p s t + 22 * i
  | .ta p s t => LP Φ k p s t
  | .tb p s t => LP Φ k p s t + 1
  | .nd n o => npos Φ k n + o

/-- Valid nodes. -/
def NValid : NA → Prop
  | .tr p _ d x => p < nvar Φ ∧ d ≤ depth Φ ∧ x < 2 ^ d
  | .wh p s t i => p < nvar Φ ∧ t < np Φ p s ∧ i < 2 * k

/-- Valid vertices. -/
def Valid : VA → Prop
  | .q j => j < Φ.length
  | .port j r => j < Φ.length ∧ r < 3
  | .f0 p => p < nvar Φ
  | .z p _ d x => p < nvar Φ ∧ d < depth Φ ∧ x < 2 ^ d
  | .f p _ d x b => p < nvar Φ ∧ d < depth Φ ∧ x < 2 ^ d ∧ b ≤ 1
  | .u p s t i => p < nvar Φ ∧ t < np Φ p s ∧ i < 2 * k
  | .ta p s t => p < nvar Φ ∧ np Φ p s ≤ t ∧ t < 2 ^ depth Φ
  | .tb p s t => p < nvar Φ ∧ np Φ p s ≤ t ∧ t < 2 ^ depth Φ
  | .nd n o => NValid Φ k n ∧ o ≤ 20

theorem npos_tr (p : ℕ) (s : Bool) (d x : ℕ) :
    npos Φ k (.tr p s d x) = ndAt (HP Φ k p s) (TS Φ k p s) (depth Φ) d x := by
  cases d <;> rfl

theorem npos_child (p : ℕ) (s : Bool) (d x b : ℕ) (hb : b ≤ 1) :
    npos Φ k (.tr p s (d + 1) (2 * x + b)) = TS Φ k p s + jo (depth Φ) d x + 2 + 22 * b := by
  show TS Φ k p s + jo (depth Φ) d ((2 * x + b) / 2) + 2 + 22 * ((2 * x + b) % 2) = _
  rw [show (2 * x + b) / 2 = x by omega, show (2 * x + b) % 2 = b by omega]

end Pos

/-! ### The abstract edges -/

/-- The edges of `G(Φ)` on addresses, oriented as the builder adds them. -/
inductive AE (Φ : CNF3) (k : ℕ) : VA → VA → Prop
  | cl (j r : ℕ) (hj : j < Φ.length) (hr : r < 3) : AE Φ k (.q j) (.port j r)
  | hubT (p : ℕ) (hp : p < nvar Φ) : AE Φ k (.nd (.tr p true 0 0) 0) (.f0 p)
  | hubF (p : ℕ) (hp : p < nvar Φ) : AE Φ k (.f0 p) (.nd (.tr p false 0 0) 0)
  | node (n : NA) (a b : ℕ) (hn : NValid Φ k n) (hab : (a, b) ∈ g53E) :
      AE Φ k (.nd n a) (.nd n b)
  | jr (p : ℕ) (s : Bool) (d x : ℕ) (hp : p < nvar Φ) (hd : d < depth Φ) (hx : x < 2 ^ d) :
      AE Φ k (.nd (.tr p s d x) 0) (.z p s d x)
  | jz (p : ℕ) (s : Bool) (d x b : ℕ) (hp : p < nvar Φ) (hd : d < depth Φ) (hx : x < 2 ^ d)
      (hb : b ≤ 1) : AE Φ k (.z p s d x) (.f p s d x b)
  | jf (p : ℕ) (s : Bool) (d x b y : ℕ) (hp : p < nvar Φ) (hd : d < depth Φ) (hx : x < 2 ^ d)
      (hb : b ≤ 1) (hy : y = 2 * x + b) : AE Φ k (.f p s d x b) (.nd (.tr p s (d + 1) y) 0)
  | w0 (p : ℕ) (s : Bool) (d t j r : ℕ) (hp : p < nvar Φ) (hk : k = 0) (hd : d = depth Φ)
      (ht : t < np Φ p s) (hP : (PL Φ p s)[t]? = some (4 * j + 1 + r)) :
      AE Φ k (.nd (.tr p s d t) 0) (.port j r)
  | wl (p : ℕ) (s : Bool) (d t : ℕ) (hp : p < nvar Φ) (hk : 0 < k) (hd : d = depth Φ)
      (ht : t < np Φ p s) : AE Φ k (.nd (.tr p s d t) 0) (.u p s t 0)
  | wu (p : ℕ) (s : Bool) (t i : ℕ) (hp : p < nvar Φ) (ht : t < np Φ p s) (hi : i < 2 * k) :
      AE Φ k (.u p s t i) (.nd (.wh p s t i) 0)
  | wh (p : ℕ) (s : Bool) (t i : ℕ) (hp : p < nvar Φ) (ht : t < np Φ p s)
      (hi : i + 1 < 2 * k) : AE Φ k (.nd (.wh p s t i) 0) (.u p s t (i + 1))
  | we (p : ℕ) (s : Bool) (t i j r : ℕ) (hp : p < nvar Φ) (ht : t < np Φ p s)
      (hi : i + 1 = 2 * k) (hP : (PL Φ p s)[t]? = some (4 * j + 1 + r)) :
      AE Φ k (.nd (.wh p s t i) 0) (.port j r)
  | ta (p : ℕ) (s : Bool) (d t : ℕ) (hp : p < nvar Φ) (hd : d = depth Φ) (ht : np Φ p s ≤ t)
      (ht' : t < 2 ^ depth Φ) : AE Φ k (.nd (.tr p s d t) 0) (.ta p s t)
  | tb (p : ℕ) (s : Bool) (t : ℕ) (hp : p < nvar Φ) (ht : np Φ p s ≤ t)
      (ht' : t < 2 ^ depth Φ) : AE Φ k (.ta p s t) (.tb p s t)

/-! ### Edges of the builder as abstract edges -/

theorem one_le_depth (Φ : CNF3) : 1 ≤ depth Φ := le_max_left _ _

theorem np_le (Φ : CNF3) (p : ℕ) (s : Bool) : np Φ p s ≤ 2 ^ depth Φ :=
  length_portsOf_le Φ 0 _

/-- A port of the list `PL Φ p s` is a port of a clause. -/
theorem PL_port (Φ : CNF3) (p : ℕ) (s : Bool) (t : ℕ) (ht : t < np Φ p s) :
    ∃ j < Φ.length, ∃ r < 3, (PL Φ p s)[t]? = some (4 * j + 1 + r) := by
  obtain ⟨j, hj, r, hr, h, -⟩ := (mem_portsOf Φ 0 _ _).1 (List.getElem_mem ht)
  exact ⟨j, hj, r, hr, by rw [List.getElem?_eq_getElem ht, h, Nat.zero_add]⟩

theorem prv_ne (prev n i : ℕ) (h : i ≠ 0) : prv prev n i = n + 22 * (i - 1) + 1 := by
  simp [prv, h]

theorem varE_iff (Φ : CNF3) (k p : ℕ) (hp : p < nvar Φ) (E : ℕ × ℕ) :
    VarE (depth Φ) k (occL Φ 0) (vars Φ)[p] (VS Φ k p) E ↔
      E = (VS Φ k p + 21, HP Φ k p false) ∨ E = (HP Φ k p true, VS Φ k p + 21) ∨
      E ∈ nodeL (HP Φ k p false) ∨ E ∈ nodeL (HP Φ k p true) ∨
      SideE (depth Φ) k (PL Φ p true) (HP Φ k p true) (TS Φ k p true) E ∨
      SideE (depth Φ) k (PL Φ p false) (HP Φ k p false) (TS Φ k p false) E := by
  simp only [VarE, HP, TS, PL, np, vr_eq Φ p hp, ↓reduceIte, Bool.false_eq_true]

theorem pos_leaf (Φ : CNF3) (k p : ℕ) (s : Bool) (t : ℕ) (ht : t < 2 ^ depth Φ) :
    (leavesOf (HP Φ k p s) (TS Φ k p s) (depth Φ))[t]! = npos Φ k (.tr p s (depth Φ) t) := by
  have ht' : t < (leavesOf (HP Φ k p s) (TS Φ k p s) (depth Φ)).length := by
    rwa [length_leavesOf]
  rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ht', Option.getD_some,
    getElem_leavesOf, npos_tr]

theorem side_fwd (Φ : CNF3) (k p : ℕ) (hp : p < nvar Φ) (s : Bool) (E : ℕ × ℕ)
    (h : SideE (depth Φ) k (PL Φ p s) (HP Φ k p s) (TS Φ k p s) E) :
    ∃ α β, AE Φ k α β ∧ pos Φ k α = E.1 ∧ pos Φ k β = E.2 := by
  rcases h with h | ⟨t, ht, h⟩
  · obtain ⟨d, hd, x, hx, h⟩ := (mem_fanL _ _ _ E).1 h
    rcases h with rfl | ⟨b, hb, rfl | rfl | h⟩
    · exact ⟨_, _, .jr p s d x hp hd hx, by simp [pos, npos_tr], rfl⟩
    · exact ⟨_, _, .jz p s d x b hp hd hx hb, rfl, rfl⟩
    · refine ⟨_, _, .jf p s d x b _ hp hd hx hb rfl, rfl, ?_⟩
      simp only [pos, npos_child Φ k p s d x b hb, Nat.add_zero]
    · obtain ⟨ab, hab, rfl⟩ := (mem_nodeL _ E).1 h
      refine ⟨_, _, .node (.tr p s (d + 1) (2 * x + b)) ab.1 ab.2
        ⟨hp, hd, by rw [pow_succ_two]; omega⟩ hab, ?_, ?_⟩ <;>
      simp only [pos, npos_child Φ k p s d x b hb]
  · have hleaf := pos_leaf Φ k p s t ht
    have hLP : TS Φ k p s + fsz (depth Φ) + llPre k (PL Φ p s).length t = LP Φ k p s t := rfl
    rw [hLP] at h
    rcases h with ⟨htP, h⟩ | ⟨htP, h | h⟩
    · rw [hleaf, mem_wireL] at h
      rcases h with rfl | ⟨i, hi, h⟩
      · obtain ⟨j, hj, r, hr, hP⟩ := PL_port Φ p s t htP
        have hPt : (PL Φ p s)[t]! = 4 * j + 1 + r := by
          rw [List.getElem!_eq_getElem?_getD, hP]; rfl
        rcases Nat.eq_zero_or_pos k with hk | hk
        · refine ⟨_, _, .w0 p s _ t j r hp hk rfl htP hP, ?_, ?_⟩
          · simp [pos, prv, hk]
          · simp [pos, hPt]
        · refine ⟨_, _, .we p s t (2 * k - 1) j r hp htP (by omega) hP, ?_, ?_⟩
          · simp only [pos, npos, prv_ne _ _ _ (show 2 * k ≠ 0 by omega), Nat.add_zero]
          · simp [pos, hPt]
      · rcases h with rfl | rfl | h
        · rcases i with _ | i
          · exact ⟨_, _, .wl p s _ t hp (by omega) rfl htP, by simp [pos, prv], by simp [pos]⟩
          · refine ⟨_, _, .wh p s t i hp htP hi, ?_, rfl⟩
            simp only [pos, npos, prv_ne _ _ _ (show i + 1 ≠ 0 by omega), Nat.add_zero,
              Nat.add_sub_cancel]
        · exact ⟨_, _, .wu p s t i hp htP hi, rfl, by simp [pos, npos]⟩
        · obtain ⟨ab, hab, rfl⟩ := (mem_nodeL _ E).1 h
          refine ⟨_, _, .node (.wh p s t i) ab.1 ab.2 ⟨hp, htP, hi⟩ hab, ?_, ?_⟩ <;>
          simp [pos, npos]
    · subst h
      rw [hleaf]
      exact ⟨_, _, .ta p s _ t hp rfl htP ht, by simp [pos], rfl⟩
    · subst h
      exact ⟨_, _, .tb p s t hp htP ht, rfl, rfl⟩

/-- Every edge of the builder is an abstract edge. -/
theorem gadgetCode_fwd (Φ : CNF3) (k : ℕ) (E : ℕ × ℕ) (h : E ∈ (gadgetCode Φ k).2) :
    ∃ α β, AE Φ k α β ∧ pos Φ k α = E.1 ∧ pos Φ k β = E.2 := by
  rcases ((gadgetCode_spec Φ k).2 E).1 h with ⟨j, hj, r, hr, rfl⟩ | ⟨p, hp, h⟩
  · exact ⟨_, _, .cl j r hj hr, by simp [pos], by simp [pos]⟩
  · rcases (varE_iff Φ k p hp E).1 h with rfl | rfl | h | h | h | h
    · exact ⟨_, _, .hubF p hp, rfl, by simp [pos, npos]⟩
    · exact ⟨_, _, .hubT p hp, by simp [pos, npos], rfl⟩
    · obtain ⟨ab, hab, rfl⟩ := (mem_nodeL _ E).1 h
      exact ⟨_, _, .node (.tr p false 0 0) ab.1 ab.2 ⟨hp, by omega, by simp⟩ hab,
        rfl, rfl⟩
    · obtain ⟨ab, hab, rfl⟩ := (mem_nodeL _ E).1 h
      exact ⟨_, _, .node (.tr p true 0 0) ab.1 ab.2 ⟨hp, by omega, by simp⟩ hab,
        rfl, rfl⟩
    · exact side_fwd Φ k p hp true E h
    · exact side_fwd Φ k p hp false E h

/-! ### Abstract edges as edges of the builder -/

theorem mem_of_varE (Φ : CNF3) (k p : ℕ) (hp : p < nvar Φ) (E : ℕ × ℕ)
    (h : VarE (depth Φ) k (occL Φ 0) (vars Φ)[p] (VS Φ k p) E) : E ∈ (gadgetCode Φ k).2 :=
  ((gadgetCode_spec Φ k).2 E).2 (Or.inr ⟨p, hp, h⟩)

theorem mem_of_side (Φ : CNF3) (k p : ℕ) (hp : p < nvar Φ) (s : Bool) (E : ℕ × ℕ)
    (h : SideE (depth Φ) k (PL Φ p s) (HP Φ k p s) (TS Φ k p s) E) :
    E ∈ (gadgetCode Φ k).2 := by
  apply mem_of_varE Φ k p hp
  rw [varE_iff Φ k p hp]
  cases s
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))

theorem mem_of_fan (Φ : CNF3) (k p : ℕ) (hp : p < nvar Φ) (s : Bool) (d x : ℕ)
    (hd : d < depth Φ) (hx : x < 2 ^ d) (E : ℕ × ℕ)
    (h : JE (npos Φ k (.tr p s d x)) (TS Φ k p s + jo (depth Φ) d x) E) :
    E ∈ (gadgetCode Φ k).2 := by
  refine mem_of_side Φ k p hp s E (Or.inl ((mem_fanL _ _ _ E).2 ⟨d, hd, x, hx, ?_⟩))
  rwa [← npos_tr]

theorem mem_of_leaf (Φ : CNF3) (k p : ℕ) (hp : p < nvar Φ) (s : Bool) (t : ℕ)
    (ht : t < 2 ^ depth Φ) (E : ℕ × ℕ)
    (h : LLE (leavesOf (HP Φ k p s) (TS Φ k p s) (depth Φ)) (PL Φ p s) k t (LP Φ k p s t) E) :
    E ∈ (gadgetCode Φ k).2 :=
  mem_of_side Φ k p hp s E (Or.inr ⟨t, ht, h⟩)

theorem mem_of_wire (Φ : CNF3) (k p : ℕ) (hp : p < nvar Φ) (s : Bool) (t : ℕ)
    (ht : t < np Φ p s) (E : ℕ × ℕ)
    (h : E ∈ wireL (npos Φ k (.tr p s (depth Φ) t)) (PL Φ p s)[t]! k (LP Φ k p s t)) :
    E ∈ (gadgetCode Φ k).2 := by
  have ht' : t < 2 ^ depth Φ := lt_of_lt_of_le ht (np_le Φ p s)
  refine mem_of_leaf Φ k p hp s t ht' E (Or.inl ⟨ht, ?_⟩)
  rwa [pos_leaf Φ k p s t ht']

/-- Every abstract edge is an edge of the builder. -/
theorem gadgetCode_bwd (Φ : CNF3) (k : ℕ) (α β : VA) (h : AE Φ k α β) :
    (pos Φ k α, pos Φ k β) ∈ (gadgetCode Φ k).2 := by
  cases h with
  | cl j r hj hr =>
    exact ((gadgetCode_spec Φ k).2 _).2 (Or.inl ⟨j, hj, r, hr, by simp [pos]⟩)
  | hubT p hp =>
    exact mem_of_varE Φ k p hp _ ((varE_iff Φ k p hp _).2 (Or.inr (Or.inl
      (by simp [pos, npos]))))
  | hubF p hp =>
    exact mem_of_varE Φ k p hp _ ((varE_iff Φ k p hp _).2 (Or.inl (by simp [pos, npos])))
  | node n a b hn hab =>
    rcases n with ⟨p, s, d, x⟩ | ⟨p, s, t, i⟩
    · obtain ⟨hp, hd, hx⟩ := hn
      rcases d with _ | d
      · apply mem_of_varE Φ k p hp
        rw [varE_iff Φ k p hp]
        have hm : (pos Φ k (.nd (.tr p s 0 x) a), pos Φ k (.nd (.tr p s 0 x) b)) ∈
            nodeL (HP Φ k p s) := (mem_nodeL _ _).2 ⟨(a, b), hab, rfl⟩
        cases s
        · exact Or.inr (Or.inr (Or.inl hm))
        · exact Or.inr (Or.inr (Or.inr (Or.inl hm)))
      · refine mem_of_fan Φ k p hp s d (x / 2) (by omega)
          (by rw [pow_succ_two] at hx; omega) _ (Or.inr ⟨x % 2, by omega, Or.inr (Or.inr ?_)⟩)
        refine (mem_nodeL _ _).2 ⟨(a, b), hab, ?_⟩
        simp only [pos, npos]
    · obtain ⟨hp, ht, hi⟩ := hn
      refine mem_of_wire Φ k p hp s t ht _ ((mem_wireL _ _ _ _ _).2
        (Or.inr ⟨i, hi, Or.inr (Or.inr ((mem_nodeL _ _).2 ⟨(a, b), hab, ?_⟩))⟩))
      simp only [pos, npos]
  | jr p s d x hp hd hx => exact mem_of_fan Φ k p hp s d x hd hx _ (Or.inl (by simp [pos]))
  | jz p s d x b hp hd hx hb =>
    exact mem_of_fan Φ k p hp s d x hd hx _ (Or.inr ⟨b, hb, Or.inl (by simp [pos])⟩)
  | jf p s d x b y hp hd hx hb hy =>
    subst hy
    refine mem_of_fan Φ k p hp s d x hd hx _ (Or.inr ⟨b, hb, Or.inr (Or.inl ?_)⟩)
    simp only [pos, npos_child Φ k p s d x b hb, Nat.add_zero]
  | w0 p s d t j r hp hk hd ht hP =>
    subst hd
    have hPt : (PL Φ p s)[t]! = 4 * j + 1 + r := by
      rw [List.getElem!_eq_getElem?_getD, hP]; rfl
    refine mem_of_wire Φ k p hp s t ht _ ((mem_wireL _ _ _ _ _).2 (Or.inl ?_))
    simp [pos, prv, hk, hPt]
  | wl p s d t hp hk hd ht =>
    subst hd
    refine mem_of_wire Φ k p hp s t ht _ ((mem_wireL _ _ _ _ _).2
      (Or.inr ⟨0, by omega, Or.inl ?_⟩))
    simp [pos, prv]
  | wu p s t i hp ht hi =>
    refine mem_of_wire Φ k p hp s t ht _ ((mem_wireL _ _ _ _ _).2
      (Or.inr ⟨i, hi, Or.inr (Or.inl ?_)⟩))
    simp [pos, npos]
  | wh p s t i hp ht hi =>
    refine mem_of_wire Φ k p hp s t ht _ ((mem_wireL _ _ _ _ _).2
      (Or.inr ⟨i + 1, hi, Or.inl ?_⟩))
    simp only [pos, npos, prv_ne _ _ _ (show i + 1 ≠ 0 by omega), Nat.add_zero,
      Nat.add_sub_cancel]
  | we p s t i j r hp ht hi hP =>
    have hPt : (PL Φ p s)[t]! = 4 * j + 1 + r := by
      rw [List.getElem!_eq_getElem?_getD, hP]; rfl
    refine mem_of_wire Φ k p hp s t ht _ ((mem_wireL _ _ _ _ _).2 (Or.inl ?_))
    simp only [pos, npos, prv_ne _ _ _ (show 2 * k ≠ 0 by omega), hPt, Nat.add_zero,
      show 2 * k - 1 = i by omega]
  | ta p s d t hp hd ht ht' =>
    subst hd
    refine mem_of_leaf Φ k p hp s t ht' _ (Or.inr ⟨ht, Or.inl ?_⟩)
    rw [pos_leaf Φ k p s t ht']
    rfl
  | tb p s t hp ht ht' =>
    exact mem_of_leaf Φ k p hp s t ht' _ (Or.inr ⟨ht, Or.inr rfl⟩)

/-- The edge list of `gadgetCode Φ k` is the image of the abstract edges. -/
theorem mem_gadgetCode (Φ : CNF3) (k a b : ℕ) :
    (a, b) ∈ (gadgetCode Φ k).2 ↔ ∃ α β, AE Φ k α β ∧ pos Φ k α = a ∧ pos Φ k β = b := by
  constructor
  · exact gadgetCode_fwd Φ k (a, b)
  · rintro ⟨α, β, h, rfl, rfl⟩
    exact gadgetCode_bwd Φ k α β h

end ReadabilityThreeBipartiteNpComplete.Red
