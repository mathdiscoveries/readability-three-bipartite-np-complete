/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Defs

set_option autoImplicit false

/-! Graph facts used for the girth of `G(Φ)`, on any graph:

* `cycle_meets`: if every edge outside `S` joins different ranks and no vertex outside `S` has
  two lower neighbours outside `S`, every cycle meets `S`;
* `two_mul_le_length`: a closed walk through `x` and `y` is at least twice as long as the drop of
  a potential that changes by at most 1 along each edge;
* `c4Free_of_egirth`, `no_square`: girth at least 8 excludes 4-cycles. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete.Red

open ReadabilityThreeBipartiteNpComplete SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

/-- Every cycle meets `S` when ranks separate the edges outside `S` and every vertex outside `S`
has at most one lower neighbour outside `S`. -/
theorem cycle_meets [DecidableEq V] (S : Set V) (rk : V → ℕ)
    (h1 : ∀ a b, G.Adj a b → a ∉ S → b ∉ S → rk a ≠ rk b)
    (h2 : ∀ a b c, G.Adj a b → G.Adj a c → a ∉ S → b ∉ S → c ∉ S → rk b < rk a →
      rk c < rk a → b = c)
    (v : V) (c : G.Walk v v) (hc : c.IsCycle) : ∃ w ∈ c.support, w ∈ S := by
  by_contra hS
  push_neg at hS
  obtain ⟨a, ha, hmax⟩ := c.support.toFinset.exists_max_image rk ⟨v, by simp⟩
  rw [List.mem_toFinset] at ha
  have hc' : (c.rotate a ha).IsCycle := hc.rotate ha
  have hn := hc'.not_nil
  have hsupp : ∀ w ∈ (c.rotate a ha).support, w ∉ S ∧ rk w ≤ rk a := by
    intro w hw
    rw [Walk.mem_support_rotate_iff] at hw
    exact ⟨hS w hw, hmax w (List.mem_toFinset.2 hw)⟩
  have hb := hsupp _ (Walk.getVert_mem_support _ 1)
  have hb' := hsupp _ (Walk.getVert_mem_support _ ((c.rotate a ha).length - 1))
  have hab : G.Adj a (c.rotate a ha).snd := Walk.adj_snd hn
  have hab' : G.Adj a (c.rotate a ha).penultimate := (Walk.adj_penultimate hn).symm
  have ha' : a ∉ S := hS a ha
  have l1 : rk (c.rotate a ha).snd < rk a :=
    lt_of_le_of_ne hb.2 (fun h => h1 _ _ hab ha' hb.1 h.symm)
  have l2 : rk (c.rotate a ha).penultimate < rk a :=
    lt_of_le_of_ne hb'.2 (fun h => h1 _ _ hab' ha' hb'.1 h.symm)
  exact hc'.snd_ne_penultimate (h2 _ _ _ hab hab' ha' hb.1 hb'.1 l1 l2)

/-- A potential that changes by at most one along each edge changes by at most the length along
a walk. -/
theorem pot_walk (π : V → ℕ) (hπ : ∀ a b, G.Adj a b → π a ≤ π b + 1) :
    ∀ {a b : V} (w : G.Walk a b), π a ≤ π b + w.length ∧ π b ≤ π a + w.length
  | _, _, .nil => by simp
  | _, _, .cons h w => by
    have := pot_walk π hπ w
    have h1 := hπ _ _ h
    have h2 := hπ _ _ h.symm
    simp only [Walk.length_cons]
    omega

/-- A closed walk through `x` and `y` has length at least `2 (π x - π y)`. -/
theorem two_mul_le_length [DecidableEq V] (π : V → ℕ)
    (hπ : ∀ a b, G.Adj a b → π a ≤ π b + 1) {v : V} (c : G.Walk v v) {x y : V}
    (hx : x ∈ c.support) (hy : y ∈ c.support) : 2 * π x ≤ 2 * π y + c.length := by
  have hc := congrArg Walk.length (c.take_spec hx)
  rw [Walk.length_append] at hc
  have hy' : y ∈ ((c.takeUntil x hx).append (c.dropUntil x hx)).support := by
    rwa [c.take_spec hx]
  rcases (Walk.mem_support_append_iff _ _).1 hy' with hy1 | hy2
  · have hd := congrArg Walk.length ((c.takeUntil x hx).take_spec hy1)
    rw [Walk.length_append] at hd
    have a1 := pot_walk π hπ ((c.takeUntil x hx).takeUntil y hy1)
    have a2 := pot_walk π hπ ((c.takeUntil x hx).dropUntil y hy1)
    have a3 := pot_walk π hπ (c.dropUntil x hx)
    omega
  · have hd := congrArg Walk.length ((c.dropUntil x hx).take_spec hy2)
    rw [Walk.length_append] at hd
    have a1 := pot_walk π hπ ((c.dropUntil x hx).takeUntil y hy2)
    have a2 := pot_walk π hπ ((c.dropUntil x hx).dropUntil y hy2)
    have a3 := pot_walk π hπ (c.takeUntil x hx)
    omega

/-- Girth at least 8 leaves no 4-cycle `x - a - y - b - x`. -/
theorem no_square (h8 : (8 : ℕ∞) ≤ G.egirth) {x a y b : V} (hxy : x ≠ y) (hab : a ≠ b)
    (h1 : G.Adj x a) (h2 : G.Adj a y) (h3 : G.Adj y b) (h4 : G.Adj b x) : False := by
  let w : G.Walk x x := .cons h1 (.cons h2 (.cons h3 (.cons h4 .nil)))
  have hw : w.IsCycle := by
    rw [Walk.cons_isCycle_iff]
    refine ⟨?_, ?_⟩
    · rw [Walk.isPath_def]
      simp only [Walk.support_cons, Walk.support_nil, List.nodup_cons, List.mem_cons,
        List.not_mem_nil, or_false, List.nodup_nil, and_true, not_or, not_false_eq_true]
      exact ⟨⟨h2.ne, hab, h1.ne.symm⟩, ⟨h3.ne, hxy.symm⟩, h4.ne⟩
    · intro h
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_cons, List.not_mem_nil,
        or_false] at h
      rcases h with h | h | h <;> rw [Sym2.eq_iff] at h
      · rcases h with ⟨rfl, -⟩ | ⟨rfl, -⟩
        · exact h1.ne rfl
        · exact hxy rfl
      · rcases h with ⟨rfl, -⟩ | ⟨-, rfl⟩
        · exact hxy rfl
        · exact h2.ne rfl
      · rcases h with ⟨rfl, rfl⟩ | ⟨-, rfl⟩
        · exact h1.ne rfl
        · exact hab rfl
  have := (le_egirth.1 h8) x w hw
  simp [w] at this
  exact absurd (by exact_mod_cast this : 8 ≤ 4) (by decide)

/-- Girth at least 8 makes a graph `C₄`-free. -/
theorem c4Free_of_egirth (h8 : (8 : ℕ∞) ≤ G.egirth) : C4Free G := by
  rintro ⟨f⟩
  have hadj : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) :=
    fun i j h => f.toHom.map_adj h
  have hinj := f.injective
  exact no_square h8 (x := f 0) (a := f 1) (y := f 2) (b := f 3)
    (fun h => absurd (hinj h) (by decide)) (fun h => absurd (hinj h) (by decide))
    (hadj 0 1 (by decide)) (hadj 1 2 (by decide)) (hadj 2 3 (by decide)) (hadj 3 0 (by decide))

end ReadabilityThreeBipartiteNpComplete.Red
