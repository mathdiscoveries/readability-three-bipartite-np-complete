/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Defs

set_option autoImplicit false

/-! Run lemmas for the stateful builder of `G(Φ)`: each builder, run from a state `(n, E)`,
returns a value given by a formula, moves the counter by a fixed amount and adds a set of edges
described by a predicate. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete.Red

open ReadabilityThreeBipartiteNpComplete

/-- A builder state: the next free vertex and the edges so far. -/
abbrev St := ℕ × List (ℕ × ℕ)

theorem run_fresh (s : St) : fresh.run s = (s.1, (s.1 + 1, s.2)) := rfl

theorem run_edge (a b : ℕ) (s : St) : (edge a b).run s = ((), (s.1, (a, b) :: s.2)) := rfl

theorem run_bind {α β : Type} (p : Bld α) (f : α → Bld β) (s : St) :
    (p >>= f).run s = (f (p.run s).1).run (p.run s).2 := rfl

theorem run_pure {α : Type} (a : α) (s : St) : (pure a : Bld α).run s = (a, s) := rfl

/-- A loop whose body always yields runs as a left fold of its step function. -/
theorem run_forIn {α β : Type} (L : List α) (b : β) (body : α → β → Bld (ForInStep β))
    (step : α → β × St → β × St)
    (hstep : ∀ a b s, (body a b).run s = (ForInStep.yield (step a (b, s)).1, (step a (b, s)).2))
    (s : St) :
    (forIn L b body).run s = L.foldl (fun p a => step a p) (b, s) := by
  induction L generalizing b s with
  | nil => rfl
  | cons a L ih =>
    rw [List.forIn_cons, run_bind, hstep]
    exact ih _ _

/-- `mapM` runs as a pure map with a threaded state. -/
def mapS {α β : Type} (step : α → St → β × St) : List α → St → List β × St
  | [], s => ([], s)
  | a :: L, s => ((step a s).1 :: (mapS step L (step a s).2).1, (mapS step L (step a s).2).2)

theorem run_mapM {α β : Type} (L : List α) (f : α → Bld β) (step : α → St → β × St)
    (hf : ∀ a s, (f a).run s = step a s) (s : St) :
    (L.mapM f).run s = mapS step L s := by
  induction L generalizing s with
  | nil => rfl
  | cons a L ih =>
    rw [List.mapM_cons, run_bind, hf, run_bind, ih]
    rfl

/-! ### Private copies and nodes -/

/-- The edges of the private copy of `T` at `h` whose other vertices are `b, b + 1, …`. -/
def attE (T : RTree) (h b : ℕ) : List (ℕ × ℕ) :=
  T.edges.map fun e => (if e.1 = 0 then h else b + e.1 - 1, if e.2 = 0 then h else b + e.2 - 1)

theorem foldl_edges (f : ℕ × ℕ → ℕ × ℕ) (L : List (ℕ × ℕ)) (n : ℕ) (E : List (ℕ × ℕ)) :
    L.foldl (fun p e => (PUnit.unit, (p.2.1, f e :: p.2.2))) (PUnit.unit, (n, E)) =
      (PUnit.unit, (n, (L.map f).reverse ++ E)) := by
  induction L generalizing E with
  | nil => rfl
  | cons a L ih =>
    rw [List.foldl_cons, ih]
    simp

theorem run_attach (T : RTree) (h : ℕ) (s : St) :
    (attach T h).run s = ((), (s.1 + T.n, (attE T h s.1).reverse ++ s.2)) := by
  unfold attach
  simp only [run_bind]
  rw [run_forIn _ _ _ (fun e p => (PUnit.unit, (p.2.1,
    ((if e.1 = 0 then h else s.1 + e.1 - 1), (if e.2 = 0 then h else s.1 + e.2 - 1)) :: p.2.2)))]
  · rw [foldl_edges]
    rfl
  · intro _ _ _
    rfl

theorem G53_n : G53.n = 20 := rfl

/-- The edges of a `G₅₃`-node at `h`, in the order the builder prepends them. -/
def nodeL (h : ℕ) : List (ℕ × ℕ) := (attE G53 h (h + 1)).reverse

theorem run_node (s : St) : node.run s = (s.1, (s.1 + 21, nodeL s.1 ++ s.2)) := by
  unfold node
  simp only [run_bind, run_fresh, run_attach, run_pure, G53_n, nodeL]

/-! ### Wires -/

/-- One inverter block `prev - u - h` with `u = n` and `h = n + 1`, in prepend order. -/
def blkL (prev n : ℕ) : List (ℕ × ℕ) := (n, n + 1) :: (prev, n) :: nodeL (n + 1)

/-- The edges of `j` inverter blocks from `prev`, the first block at `n`. -/
def wloopL (prev n : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | j + 1 => wloopL (n + 1) (n + 22) j ++ blkL prev n

/-- The last vertex of `j` inverter blocks from `prev`, the first block at `n`. -/
def wlast (prev n : ℕ) : ℕ → ℕ
  | 0 => prev
  | j + 1 => wlast (n + 1) (n + 22) j

theorem foldl_wloop {α : Type} (L : List α) (prev n : ℕ) (E : List (ℕ × ℕ)) :
    L.foldl (fun (p : ℕ × St) (_ : α) => (p.2.1 + 1, (p.2.1 + 22, blkL p.1 p.2.1 ++ p.2.2)))
      (prev, (n, E)) = (wlast prev n L.length, (n + 22 * L.length, wloopL prev n L.length ++ E)) := by
  induction L generalizing prev n E with
  | nil => rfl
  | cons a L ih =>
    rw [List.foldl_cons, ih]
    simp only [List.length_cons, wlast, wloopL, List.append_assoc]
    congr 2
    omega

/-- The edges of `wire leaf port k` started at `n`, in prepend order. -/
def wireL (leaf port k n : ℕ) : List (ℕ × ℕ) :=
  (wlast leaf n (2 * k), port) :: wloopL leaf n (2 * k)

theorem run_wire (leaf port k : ℕ) (s : St) :
    (wire leaf port k).run s = ((), (s.1 + 44 * k, wireL leaf port k s.1 ++ s.2)) := by
  unfold wire
  simp only [run_bind]
  rw [run_forIn _ _ _ (fun _ p => (p.2.1 + 1, (p.2.1 + 22, blkL p.1 p.2.1 ++ p.2.2)))]
  · rw [foldl_wloop]
    simp only [List.length_range, run_edge, wireL, List.cons_append]
    congr 2
    omega
  · intro _ _ _
    rfl

/-! ### Fan-out trees -/

/-- The number of vertices of a fan-out tree of depth `d` below an existing root. -/
def fsz : ℕ → ℕ
  | 0 => 0
  | d + 1 => 45 + fsz d + fsz d

/-- The edges of one junction below `root`, with `z = n`, in prepend order. -/
def junL (root n : ℕ) : List (ℕ × ℕ) :=
  (n + 23, n + 24) :: (n, n + 23) :: nodeL (n + 24) ++
    (n + 1, n + 2) :: (n, n + 1) :: nodeL (n + 2) ++ [(root, n)]

/-- The edges of the fan-out tree of depth `d` below `root`, started at `n`. -/
def fanL (root n : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | d + 1 => fanL (n + 24) (n + 45 + fsz d) d ++ fanL (n + 2) (n + 45) d ++ junL root n

/-- The leaves of the fan-out tree of depth `d` below `root`, started at `n`, left to right. -/
def leavesOf (root n : ℕ) : ℕ → List ℕ
  | 0 => [root]
  | d + 1 => leavesOf (n + 2) (n + 45) d ++ leavesOf (n + 24) (n + 45 + fsz d) d

theorem run_fanout (root d : ℕ) (s : St) :
    (fanout root d).run s = (leavesOf root s.1 d, (s.1 + fsz d, fanL root s.1 d ++ s.2)) := by
  induction d generalizing root s with
  | zero => rfl
  | succ d ih =>
    obtain ⟨n, E⟩ := s
    simp only [fanout, run_bind, run_fresh, run_edge, run_node, ih, run_pure]
    simp only [leavesOf, fanL, junL, fsz, List.append_assoc, List.cons_append, Nat.add_assoc,
      Nat.reduceAdd, List.nil_append]

/-! ### The whole construction -/

/-- One step of the leaf loop: a wire to the `t`-th port, or a pendant tail when the ports are
used up. -/
def llStep (L P : List ℕ) (k t : ℕ) (s : St) : St :=
  match P[t]? with
  | some f => (s.1 + 44 * k, wireL L[t]! f k s.1 ++ s.2)
  | none => (s.1 + 2, (s.1, s.1 + 1) :: (L[t]!, s.1) :: s.2)

/-- The leaf loop over the leaves `L` with the ports `P`. -/
def llRun (L P : List ℕ) (k : ℕ) (s : St) : St :=
  (List.range L.length).foldl (fun s t => llStep L P k t s) s

/-- The ports of the literal `l` in the occurrence list `occ`. -/
def portsOf (occ : List (Lit × ℕ)) (l : Lit) : List ℕ :=
  (occ.filter fun o => o.1 == l).map Prod.snd

/-- One side of a variable: the fan-out tree below `root` and its leaf loop. -/
def sideRun (D k : ℕ) (P : List ℕ) (root : ℕ) (s : St) : St :=
  llRun (leavesOf root s.1 D) P k (s.1 + fsz D, fanL root s.1 D ++ s.2)

/-- The gadget of the variable `i`: the hub `g⁺ - f⁰ - g⁻` and its two sides. -/
def varRun (D k : ℕ) (occ : List (Lit × ℕ)) (i : ℕ) (s : St) : St :=
  sideRun D k (portsOf occ (i, false)) (s.1 + 22)
    (sideRun D k (portsOf occ (i, true)) s.1
      (s.1 + 43, (s.1 + 21, s.1 + 22) :: (s.1, s.1 + 21) :: nodeL (s.1 + 22) ++ nodeL s.1 ++ s.2))

/-- One clause: the clause vertex `q = n` and its ports `n + 1, n + 2, n + 3`. -/
def clStep (C : Clause) (s : St) : List (Lit × ℕ) × St :=
  ([(C.1, s.1 + 1), (C.2.1, s.1 + 2), (C.2.2, s.1 + 3)],
    (s.1 + 4, (s.1, s.1 + 3) :: (s.1, s.1 + 2) :: (s.1, s.1 + 1) :: s.2))

theorem run_clause (C : Clause) (s : St) :
    (do
      let q ← fresh
      C.lits.mapM fun l => do
        let f ← fresh
        edge q f
        pure (l, f) : Bld (List (Lit × ℕ))).run s = clStep C s := by
  simp only [run_bind, run_fresh]
  rw [run_mapM _ _ (fun l s' => ((l, s'.1), (s'.1 + 1, (s.1, s'.1) :: s'.2)))]
  · rfl
  · intro _ _
    rfl

theorem foldl_unit {α : Type} (f : α → St → St) (L : List α) (s : St) :
    (L.foldl (fun (p : PUnit × St) a => (PUnit.unit, f a p.2)) (PUnit.unit, s)).2 =
      L.foldl (fun s a => f a s) s := by
  induction L generalizing s with
  | nil => rfl
  | cons a L ih => exact ih _

theorem gadgetCode_eq (Φ : CNF3) (k : ℕ) :
    gadgetCode Φ k = (vars Φ).foldl (fun s i => varRun (depth Φ) k
      (mapS clStep Φ (0, [])).1.flatten i s) (mapS clStep Φ (0, [])).2 := by
  unfold gadgetCode build
  simp only [run_bind]
  rw [run_mapM _ _ clStep (fun C s => run_clause C s)]
  rw [run_forIn _ _ _ (fun i p => (PUnit.unit, varRun (depth Φ) k
      (mapS clStep Φ (0, [])).1.flatten i p.2))]
  · simp only [run_pure]
    exact foldl_unit _ _ _
  · intro i _ s
    simp only [run_bind, run_node, run_fresh, run_edge, run_pure]
    rw [run_forIn _ _ _ (fun x p => (PUnit.unit, sideRun (depth Φ) k
      (portsOf (mapS clStep Φ (0, [])).1.flatten (i, x.2)) x.1 p.2))]
    · simp only [List.foldl_cons, List.foldl_nil, varRun, Nat.add_assoc, Nat.reduceAdd,
        List.append_assoc, List.cons_append]
    · intro x _ s'
      simp only [run_bind, run_fanout, run_pure]
      rw [run_forIn _ _ _ (fun t p => (PUnit.unit, llStep (leavesOf x.1 s'.1 (depth Φ))
        (portsOf (mapS clStep Φ (0, [])).1.flatten (i, x.2)) k t p.2))]
      · rw [foldl_unit]
        rfl
      · intro t _ s''
        simp only [llStep, portsOf]
        split <;> simp only [run_bind, run_wire, run_fresh, run_edge, run_pure, *]

end ReadabilityThreeBipartiteNpComplete.Red
