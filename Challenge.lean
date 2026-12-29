/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Girth
public import Mathlib.Computability.TuringMachine.Computable
public import Mathlib.Data.Nat.Bits
public import Mathlib.Data.Nat.Log
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card

set_option autoImplicit false

/-! Main statements for the NP-completeness of recognizing bipartite graphs of overlap
readability at most 3 (`READ≤3`), for connected twin-free bipartite graphs of girth at least any
fixed `g ≥ 8` and maximum degree at most 4.

A bipartite graph is a `SimpleGraph V` with parts given by `side : V → Bool` (`false` is `V_s`,
`true` is `V_p`). Strings are `List ℕ`: `ℕ` stands for the unrestricted alphabet, and a finite
labeling uses finitely many of its symbols. An overlap of `x` onto `y` is a nonempty suffix of
`x` equal to a nonempty prefix of `y`; the whole string counts.

This file states the padding lemma, the bounded-alphabet certificate equivalence and both
directions of Theorem 1. It defines the Boolean checker `certCheck`. For a nonempty 3-CNF
formula `Φ` and a natural number `g ≥ 8`, `reduction` states the structural properties, size
bound and correctness of `red Φ g`, including `r ≥ 3` for every bipartition. Corollary 2 covers
both approximation conventions. Supporting statements C9–C19 cover automaton exactness,
the surviving states of `G₅₃`, root states of attached trees, the mode dichotomy, inverter,
fan-out and clause soundness, and readability lower bounds for `D`, `T₆₁` and `T₃₂`.

Mathlib has no class NP, and polynomial running time on a Turing machine is omitted from this formalization;
complexity-theoretic runtime bounds remain outside the formalized scope. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete

/-! ## Strings, labelings and readability -/

/-- `x` overlaps `y`: some nonempty suffix of `x` equals some nonempty prefix of `y`. The suffix
and the prefix may be the whole string, so a nonempty `x = y` overlaps itself. -/
def Overlaps (x y : List ℕ) : Prop :=
  ∃ z : List ℕ, z ≠ [] ∧ z <:+ x ∧ z <+: y

section Graphs

variable {V : Type*}

/-- `G` is bipartite with parts `V_s = {v | side v = false}` and `V_p = {v | side v = true}`:
every edge joins the two parts. -/
def IsBip (G : SimpleGraph V) (side : V → Bool) : Prop :=
  G.IsBipartiteWith {v | side v = false} {v | side v = true}

/-- An overlap labeling: for all `u ∈ V_s` and `v ∈ V_p`, `(u, v) ∈ E` iff `ℓ u` overlaps
`ℓ v`. -/
def IsLabeling (G : SimpleGraph V) (side : V → Bool) (ℓ : V → List ℕ) : Prop :=
  ∀ u v, side u = false → side v = true → (G.Adj u v ↔ Overlaps (ℓ u) (ℓ v))

/-- `r(G) ≤ k`: some overlap labeling has every string of length at most `k`. -/
def ReadLe (G : SimpleGraph V) (side : V → Bool) (k : ℕ) : Prop :=
  ∃ ℓ : V → List ℕ, IsLabeling G side ℓ ∧ ∀ x, (ℓ x).length ≤ k

/-- The readability `r(G)`: the least `k` with `r(G) ≤ k`. -/
noncomputable def readability (G : SimpleGraph V) (side : V → Bool) : ℕ :=
  sInf {k | ReadLe G side k}

/-- Twin-free: no two distinct vertices in the same part have equal neighbourhoods. -/
def TwinFree (G : SimpleGraph V) (side : V → Bool) : Prop :=
  ∀ x y, side x = side y → G.neighborSet x = G.neighborSet y → x = y

/-- `G` has no cycle of length 4 as a subgraph. -/
def C4Free (G : SimpleGraph V) : Prop :=
  (SimpleGraph.cycleGraph 4).Free G

/-- Every vertex has at most `d` neighbours. -/
def MaxDegreeLe (G : SimpleGraph V) (d : ℕ) : Prop :=
  ∀ v, (G.neighborSet v).encard ≤ d

/-- The edges of colour `i`: colour `0` is `E₁`, colour `1` is `E₂`, colour `2` is `E₃`. A map
`c : Sym2 V → Fin 3` is read as the partition `E = E₁ ⊔ E₂ ⊔ E₃` (its values off `E` are
ignored). -/
def colourClass (G : SimpleGraph V) (c : Sym2 V → Fin 3) (i : Fin 3) : SimpleGraph V :=
  SimpleGraph.fromEdgeSet {e | e ∈ G.edgeSet ∧ c e = i}

/-- Every connected component of `H` is a star: all its edges share one vertex. -/
def IsStarForest (H : SimpleGraph V) : Prop :=
  ∀ C : H.ConnectedComponent, ∃ x, ∀ u v, H.Adj u v → H.connectedComponentMk u = C →
    u = x ∨ v = x

/-- Conditions (1)-(4) of Theorem 1 on the partition given by `c`:
(1) every component of `(V, E₁)` is a star;
(2) every component of `(V, E₂)` is a star, and every leaf `x` of an `E₂`-star with at least two
edges (`x`'s `E₂`-neighbour has `E₂`-degree at least 2) has `deg_{E₁}(x) = 0`;
(3) `E₃` is a matching;
(4) every `(u, v) ∈ E₃` has `min(deg_{E₂}(u), deg_{E₂}(v)) = 0`. -/
def IsGoodPartition (G : SimpleGraph V) (c : Sym2 V → Fin 3) : Prop :=
  IsStarForest (colourClass G c 0) ∧
  (IsStarForest (colourClass G c 1) ∧
    ∀ x y, (colourClass G c 1).Adj x y → 2 ≤ ((colourClass G c 1).neighborSet y).encard →
      (colourClass G c 0).neighborSet x = ∅) ∧
  (∀ x, ((colourClass G c 2).neighborSet x).Subsingleton) ∧
  ∀ u v, (colourClass G c 2).Adj u v →
    (colourClass G c 1).neighborSet u = ∅ ∨ (colourClass G c 1).neighborSet v = ∅

/-! ## Lemma 1, Proposition 1 and Theorem 1 -/

/-- Lemma 1 (padding): `r(G) ≤ 3` iff `G` has an overlap labeling with every string of length
exactly 3. -/
theorem padding [Finite V] (G : SimpleGraph V) (side : V → Bool) (hb : IsBip G side) :
    ReadLe G side 3 ↔ ∃ ℓ : V → List ℕ, IsLabeling G side ℓ ∧ ∀ x, (ℓ x).length = 3 := by
  sorry

/-- Proposition 1 (certificate): `r(G) ≤ 3` iff there is a labeling by strings of length 3 over
the `3|V|` symbols `0, …, 3|V| - 1`. -/
theorem readLe_three_iff_certificate [Fintype V] (G : SimpleGraph V) (side : V → Bool)
    (hb : IsBip G side) :
    ReadLe G side 3 ↔ ∃ ℓ : V → List (Fin (3 * Fintype.card V)),
      IsLabeling G side (fun x => (ℓ x).map Fin.val) ∧ ∀ x, (ℓ x).length = 3 := by
  sorry

/-- Theorem 1 (⇒): a twin-free `C₄`-free bipartite graph with `r(G) ≤ 3` has a partition with
conditions (1)-(4). -/
theorem thm1_nec [Finite V] (G : SimpleGraph V) (side : V → Bool) (hb : IsBip G side)
    (ht : TwinFree G side) (h4 : C4Free G) (h : ReadLe G side 3) :
    ∃ c, IsGoodPartition G c := by
  sorry

/-- Theorem 1 (⇐): a finite bipartite graph of girth at least 8 with a partition satisfying (1)-(4)
has `r(G) ≤ 3`. -/
theorem thm1_suf [Finite V] (G : SimpleGraph V) (side : V → Bool) (hb : IsBip G side)
    (h8 : (8 : ℕ∞) ≤ G.egirth) (h : ∃ c, IsGoodPartition G c) : ReadLe G side 3 := by
  sorry

end Graphs

/-! ## Graphs from edge lists, and a decidable certificate check -/

/-- The simple graph on `Fin n` whose edges are the listed pairs (either order, loops dropped). -/
def edgeGraph (n : ℕ) (E : List (ℕ × ℕ)) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun a b => ((a : ℕ), (b : ℕ)) ∈ E

instance (n : ℕ) (E : List (ℕ × ℕ)) : DecidableRel (edgeGraph n E).Adj := fun a b =>
  inferInstanceAs (Decidable (a ≠ b ∧ (((a : ℕ), (b : ℕ)) ∈ E ∨ ((b : ℕ), (a : ℕ)) ∈ E)))

/-- A Boolean overlap test: some `i + 1 ≤ min |x| |y|` with the last `i + 1` symbols of `x` equal
to the first `i + 1` symbols of `y`. -/
def overlapsB (x y : List ℕ) : Bool :=
  (List.range (min x.length y.length)).any fun i => x.drop (x.length - (i + 1)) == y.take (i + 1)

/-- The certificate check of Proposition 1 on an input graph given as `n` and an edge list:
every string has length at most 3, and every pair `(u, v) ∈ V_s × V_p` is an edge iff `ℓ u`
overlaps `ℓ v`. -/
def certCheck (n : ℕ) (E : List (ℕ × ℕ)) (side : Fin n → Bool) (ℓ : Fin n → List ℕ) : Bool :=
  (List.finRange n).all fun u => decide ((ℓ u).length ≤ 3) &&
    (List.finRange n).all fun v => !(side u == false && side v == true) ||
      (decide ((edgeGraph n E).Adj u v) == overlapsB (ℓ u) (ℓ v))

/-! ## Rooted trees and the root-state automaton (Section 3) -/

/-- Rooted trees built from a single vertex by the two operations of Section 3: `lift T` adds a
new root joined by one edge to the root of `T`; `merge T₁ T₂` identifies the roots of disjoint
copies of `T₁` and `T₂`. -/
inductive RTree
  | leaf
  | lift (t : RTree)
  | merge (a b : RTree)
  deriving DecidableEq

namespace RTree

/-- The number of non-root vertices. -/
def n : RTree → ℕ
  | leaf => 0
  | lift t => t.n + 1
  | merge a b => a.n + b.n

/-- The edges, on vertices `0, …, n` with root `0`. In `lift t` the vertices of `t` move up by
one; in `merge a b` the root of `b` becomes `0` and its other vertices follow those of `a`. -/
def edges : RTree → List (ℕ × ℕ)
  | leaf => []
  | lift t => (0, 1) :: t.edges.map fun e => (e.1 + 1, e.2 + 1)
  | merge a b => a.edges ++ b.edges.map fun e =>
      (if e.1 = 0 then 0 else e.1 + a.n, if e.2 = 0 then 0 else e.2 + a.n)

/-- The tree as a graph on `Fin (n + 1)`, rooted at `0`. -/
def graph (T : RTree) : SimpleGraph (Fin (T.n + 1)) :=
  edgeGraph (T.n + 1) T.edges

end RTree

/-- The `E₁` coordinate of a root state: `0` (no `E₁` edge), `L1` (one `E₁` edge, to a vertex of
`E₁`-degree 1), `L2` (one `E₁` edge, to a vertex of `E₁`-degree at least 2), `C` (`E₁`-degree at
least 2). -/
inductive S1
  | zero | L1 | L2 | C
  deriving DecidableEq

instance : Fintype S1 :=
  ⟨{.zero, .L1, .L2, .C}, fun x => by cases x <;> simp⟩

/-- The `E₂` coordinate: `0`; `L1F` (one `E₂` edge, to a vertex `u` with `deg_{E₂} u = 1` and
`deg_{E₁} u = 0`); `L1L` (as `L1F` but `deg_{E₁} u ≥ 1`); `L2` (one `E₂` edge, to a vertex of
`E₂`-degree at least 2); `C` (`E₂`-degree at least 2). -/
inductive S2
  | zero | L1F | L1L | L2 | C
  deriving DecidableEq

instance : Fintype S2 :=
  ⟨{.zero, .L1F, .L1L, .L2, .C}, fun x => by cases x <;> simp⟩

/-- The `E₃` coordinate: `0`; `MF` (one `E₃` edge, partner `u` with `deg_{E₂} u = 0`); `ML` (one
`E₃` edge, partner with `deg_{E₂} u ≥ 1`). -/
inductive S3
  | zero | MF | ML
  deriving DecidableEq

instance : Fintype S3 :=
  ⟨{.zero, .MF, .ML}, fun x => by cases x <;> simp⟩

/-- A root state `(s₁, s₂, s₃)`. -/
abbrev RootState := S1 × S2 × S3

/-- A state is valid iff `s₂ = L2 → s₁ = 0` and `s₃ = ML → s₂ = 0`. -/
def RootState.Valid (s : RootState) : Prop :=
  (s.2.1 = .L2 → s.1 = .zero) ∧ (s.2.2 = .ML → s.2.1 = .zero)

instance : DecidablePred RootState.Valid := fun s =>
  inferInstanceAs (Decidable ((s.2.1 = .L2 → s.1 = .zero) ∧ (s.2.2 = .ML → s.2.1 = .zero)))

/-- The `lift` rule: the states of the new root when the new edge gets colour 1, 2 or 3, from
the state `u` of the old root. -/
def liftStates (u : RootState) : List RootState :=
  (if u.1 ≠ .L2 ∧ u.2.1 ≠ .L2 then
      [(if u.1 = .zero then .L1 else .L2, .zero, .zero)] else []) ++
  (if u.2.1 ≠ .L2 ∧ u.2.1 ≠ .L1L ∧ u.2.2 ≠ .ML then
      [(.zero, if u.2.1 = .zero then (if u.1 = .zero then .L1F else .L1L) else .L2, .zero)]
    else []) ++
  (if u.2.2 = .zero then [(.zero, .zero, if u.2.1 = .zero then .MF else .ML)] else [])

/-- The `merge` rule in `E₁`: one is `0`, or both are in `{L1, C}` (giving `C`). -/
def merge1 : S1 → S1 → Option S1
  | .zero, b => some b
  | a, .zero => some a
  | .L1, .L1 => some .C
  | .L1, .C => some .C
  | .C, .L1 => some .C
  | .C, .C => some .C
  | _, _ => none

/-- The `merge` rule in `E₂`: one is `0`, or both are in `{L1F, C}` (giving `C`). -/
def merge2 : S2 → S2 → Option S2
  | .zero, b => some b
  | a, .zero => some a
  | .L1F, .L1F => some .C
  | .L1F, .C => some .C
  | .C, .L1F => some .C
  | .C, .C => some .C
  | _, _ => none

/-- The `merge` rule in `E₃`: at least one is `0`. -/
def merge3 : S3 → S3 → Option S3
  | .zero, b => some b
  | a, .zero => some a
  | _, _ => none

/-- Two root states merge componentwise when every coordinate merges and the result is valid. -/
def mergeState (a b : RootState) : Option RootState :=
  match merge1 a.1 b.1, merge2 a.2.1 b.2.1, merge3 a.2.2 b.2.2 with
  | some x, some y, some z => if RootState.Valid (x, y, z) then some (x, y, z) else none
  | _, _, _ => none

/-- `S(T)`, computed by the automaton: `S(leaf) = {(0, 0, 0)}`, and `lift`, `merge` act by the
rules above. -/
def RTree.states : RTree → Finset RootState
  | leaf => {(.zero, .zero, .zero)}
  | lift t => t.states.biUnion fun u => (liftStates u).toFinset
  | merge a b => (a.states ×ˢ b.states).biUnion fun p => (mergeState p.1 p.2).toFinset

/-! ### The trees of the elimination ladder -/

/-- `P₂ = lift(L)`. -/
def tP2 : RTree := .lift .leaf
/-- `P₃ = lift(P₂)`. -/
def tP3 : RTree := .lift tP2
/-- `A = merge(P₂, P₃)`. -/
def tA : RTree := .merge tP2 tP3
/-- `L_A = lift(A)`. -/
def tLA : RTree := .lift tA
/-- `B = merge(P₂, L_A, L_A)`. -/
def tB : RTree := .merge tP2 (.merge tLA tLA)
/-- `L_B = lift(B)`. -/
def tLB : RTree := .lift tB
/-- `C = merge(P₂, L_A, L_B)`. -/
def tC : RTree := .merge tP2 (.merge tLA tLB)
/-- `L_C = lift(C)`. -/
def tLC : RTree := .lift tC
/-- `D = merge(P₂, P₃, L_C)`, the 20-vertex subtree. -/
def tD : RTree := .merge tP2 (.merge tP3 tLC)
/-- The 21-vertex forcing gadget `G₅₃ = lift(D)`. -/
def G53 : RTree := .lift tD
/-- `T₆₁`: three copies of `G₅₃` with their roots identified. -/
def T61 : RTree := .merge G53 (.merge G53 G53)
/-- `T₃₂ = merge(P₂, L_B, L_B, L_B)`. -/
def T32 : RTree := .merge tP2 (.merge tLB (.merge tLB tLB))

/-! ### Root states of a partition -/

section RootStates

variable {V : Type*}

/-- The `E₁` coordinate `s` holds at `r`, read on the graph `H₁ = (V, E₁)`. -/
def HasS1 (H₁ : SimpleGraph V) (r : V) : S1 → Prop
  | .zero => H₁.neighborSet r = ∅
  | .L1 => ∃ u, H₁.neighborSet r = {u} ∧ H₁.neighborSet u = {r}
  | .L2 => ∃ u, H₁.neighborSet r = {u} ∧ 2 ≤ (H₁.neighborSet u).encard
  | .C => 2 ≤ (H₁.neighborSet r).encard

/-- The `E₂` coordinate `s` holds at `r`, read on `H₁ = (V, E₁)` and `H₂ = (V, E₂)`. -/
def HasS2 (H₁ H₂ : SimpleGraph V) (r : V) : S2 → Prop
  | .zero => H₂.neighborSet r = ∅
  | .L1F => ∃ u, H₂.neighborSet r = {u} ∧ H₂.neighborSet u = {r} ∧ H₁.neighborSet u = ∅
  | .L1L => ∃ u, H₂.neighborSet r = {u} ∧ H₂.neighborSet u = {r} ∧ H₁.neighborSet u ≠ ∅
  | .L2 => ∃ u, H₂.neighborSet r = {u} ∧ 2 ≤ (H₂.neighborSet u).encard
  | .C => 2 ≤ (H₂.neighborSet r).encard

/-- The `E₃` coordinate `s` holds at `r`, read on `H₂ = (V, E₂)` and `H₃ = (V, E₃)`. -/
def HasS3 (H₂ H₃ : SimpleGraph V) (r : V) : S3 → Prop
  | .zero => H₃.neighborSet r = ∅
  | .MF => ∃ u, H₃.neighborSet r = {u} ∧ H₂.neighborSet u = ∅
  | .ML => ∃ u, H₃.neighborSet r = {u} ∧ H₂.neighborSet u ≠ ∅

/-- The partition `c` of `G` has root state `s` at `r` (Section 3). -/
def HasRootState (G : SimpleGraph V) (c : Sym2 V → Fin 3) (r : V) (s : RootState) : Prop :=
  HasS1 (colourClass G c 0) r s.1 ∧
  HasS2 (colourClass G c 0) (colourClass G c 1) r s.2.1 ∧
  HasS3 (colourClass G c 1) (colourClass G c 2) r s.2.2

end RootStates

section Attached

variable {V : Type*}

/-- `φ` places a private copy of the rooted tree `T` in `G`: it is injective, it is an induced
copy, and only the root `φ 0` has neighbours outside the copy. -/
structure IsAttached (G : SimpleGraph V) (T : RTree) (φ : Fin (T.n + 1) → V) : Prop where
  injective : Function.Injective φ
  adj_iff : ∀ i j, T.graph.Adj i j ↔ G.Adj (φ i) (φ j)
  closed : ∀ i, i ≠ 0 → ∀ w, G.Adj (φ i) w → w ∈ Set.range φ

/-- A `G₅₃`-node: `φ 0` carries a private copy of `G₅₃` and has exactly two neighbours `e₁ ≠ e₂`
outside it. -/
def IsG53Node (G : SimpleGraph V) (φ : Fin (G53.n + 1) → V) (e₁ e₂ : V) : Prop :=
  IsAttached G G53 φ ∧ e₁ ≠ e₂ ∧ G.neighborSet (φ 0) \ Set.range φ = {e₁, e₂}

/-- Mode 1 of a `G₅₃`-node `g` with outside neighbours `e₁, e₂`: both outside edges are in `E₁`.
Otherwise the node is in mode 0 (Lemma 3). -/
def ModeOne (G : SimpleGraph V) (c : Sym2 V → Fin 3) (g e₁ e₂ : V) : Prop :=
  (colourClass G c 0).Adj g e₁ ∧ (colourClass G c 0).Adj g e₂

/-- The fan-out junction of Lemma 5: `z` has the three neighbours `g_in = φ₀ 0`, `f_L`, `f_R`;
`f_L` has the two neighbours `z`, `g_L = φL 0`; `f_R` has `z`, `g_R = φR 0`; and the three are
`G₅₃`-nodes with outside neighbours `(z, x₀)`, `(f_L, y_L)`, `(f_R, y_R)`. -/
def IsFanout (G : SimpleGraph V) (φ₀ φL φR : Fin (G53.n + 1) → V) (z fL fR x₀ yL yR : V) :
    Prop :=
  IsG53Node G φ₀ z x₀ ∧ IsG53Node G φL fL yL ∧ IsG53Node G φR fR yR ∧
  G.neighborSet z = {φ₀ 0, fL, fR} ∧ φ₀ 0 ≠ fL ∧ φ₀ 0 ≠ fR ∧ fL ≠ fR ∧
  G.neighborSet fL = {z, φL 0} ∧ z ≠ φL 0 ∧ G.neighborSet fR = {z, φR 0} ∧ z ≠ φR 0

end Attached

/-! ## 3-SAT and the graph `G(Φ)` (Section 5) -/

/-- A literal: a variable index and a sign; `(i, true)` is `xᵢ` and `(i, false)` is `¬xᵢ`. -/
abbrev Lit := ℕ × Bool

/-- A clause of three literals. A clause may repeat a variable and may contain `xᵢ` and `¬xᵢ`. -/
abbrev Clause := Lit × Lit × Lit

/-- A 3-CNF formula: a list of clauses. -/
abbrev CNF3 := List Clause

/-- The three literals of a clause. -/
def Clause.lits (C : Clause) : List Lit := [C.1, C.2.1, C.2.2]

/-- `Φ` is satisfiable: some truth assignment makes a literal of every clause true. -/
def Sat (Φ : CNF3) : Prop :=
  ∃ α : ℕ → Bool, ∀ C ∈ Φ, ∃ l ∈ C.lits, α l.1 = l.2

/-- The variables that occur in `Φ`, without repetition. -/
def vars (Φ : CNF3) : List ℕ :=
  ((Φ.flatMap Clause.lits).map Prod.fst).dedup

/-- The variable-clause incidence graph: clause `i` is adjacent to variable `j` when the
variable occurs in the clause. -/
def incidenceGraph (Φ : CNF3) : SimpleGraph (Fin Φ.length ⊕ Fin (vars Φ).length) :=
  SimpleGraph.fromRel fun a b =>
    match a, b with
    | .inl i, .inr j => (vars Φ)[j] ∈ Φ[i].lits.map Prod.fst
    | _, _ => False

/-- The connectifying step: a fresh variable `w` and the clauses `(xᵢ ∨ ¬xᵢ ∨ w)` for every
variable `xᵢ` of `Φ`. -/
def connectify (Φ : CNF3) : CNF3 :=
  Φ ++ (vars Φ).map fun i => ((i, true), (i, false), ((vars Φ).foldr max 0 + 1, true))

/-- The largest number of occurrences of one literal, `M`. -/
def maxOcc (Φ : CNF3) : ℕ :=
  ((Φ.flatMap Clause.lits).map fun l => (Φ.flatMap Clause.lits).count l).foldr max 0

/-- The fan-out depth `D = max(1, ⌈log₂ M⌉)`. -/
def depth (Φ : CNF3) : ℕ :=
  max 1 (Nat.clog 2 (maxOcc Φ))

/-- The padding constant `k = ⌈g / 8⌉`. -/
def padK (g : ℕ) : ℕ :=
  (g + 7) / 8

/-- A graph under construction: the next free vertex and the edges so far. -/
abbrev Bld := StateM (ℕ × List (ℕ × ℕ))

/-- A new vertex. -/
def fresh : Bld ℕ :=
  modifyGet fun s => (s.1, (s.1 + 1, s.2))

/-- A new edge. -/
def edge (a b : ℕ) : Bld Unit :=
  modify fun s => (s.1, (a, b) :: s.2)

/-- Attach a private copy of `T` whose root is the existing vertex `h`. -/
def attach (T : RTree) (h : ℕ) : Bld Unit := do
  let base ← modifyGet fun s => (s.1, (s.1 + T.n, s.2))
  for e in T.edges do
    edge (if e.1 = 0 then h else base + e.1 - 1) (if e.2 = 0 then h else base + e.2 - 1)

/-- A new `G₅₃`-node: a new vertex with a private copy of `G₅₃` attached at its root. -/
def node : Bld ℕ := do
  let h ← fresh
  attach G53 h
  pure h

/-- The identity padding wire of `2k` inverter blocks from a leaf to a clause port:
`leaf = h₀ - u₁ - h₁ - ⋯ - u_{2k} - h_{2k} - port`, every `hₜ` (`t ≥ 1`) a new `G₅₃`-node. -/
def wire (leaf port k : ℕ) : Bld Unit := do
  let mut prev := leaf
  for _ in List.range (2 * k) do
    let u ← fresh
    let h ← node
    edge prev u
    edge u h
    prev := h
  edge prev port

/-- The complete binary fan-out tree of depth `d` below the `G₅₃`-node `root`; returns its
depth-`d` leaves from left to right. Each junction is `root - z`, `z - f_L - g_L`, `z - f_R - g_R`
with new `G₅₃`-nodes `g_L`, `g_R`. -/
def fanout (root : ℕ) : ℕ → Bld (List ℕ)
  | 0 => pure [root]
  | d + 1 => do
    let z ← fresh
    edge root z
    let fL ← fresh
    let gL ← node
    edge z fL
    edge fL gL
    let fR ← fresh
    let gR ← node
    edge z fR
    edge fR gR
    return (← fanout gL d) ++ (← fanout gR d)

/-- The construction of `G(Φ)` with padding `k`: clause vertices with their three ports; for
each variable a hub `g⁺ - f⁰ - g⁻`, a fan-out tree of depth `D` below `g⁺` and below `g⁻`, the
positive (negative) occurrences wired in order to the leaves of the `g⁺` (`g⁻`) tree, and a
pendant tail `g - a - b` at every unused leaf. -/
def build (Φ : CNF3) (k : ℕ) : Bld Unit := do
  let occs ← Φ.mapM fun C => do
    let q ← fresh
    C.lits.mapM fun l => do
      let f ← fresh
      edge q f
      pure (l, f)
  let occ := occs.flatten
  for i in vars Φ do
    let gp ← node
    let f0 ← fresh
    let gm ← node
    edge gp f0
    edge f0 gm
    for (root, s) in [(gp, true), (gm, false)] do
      let leaves ← fanout root (depth Φ)
      let ports := (occ.filter fun o => o.1 == (i, s)).map Prod.snd
      for t in List.range leaves.length do
        match ports[t]? with
        | some f => wire leaves[t]! f k
        | none => do
          let a ← fresh
          let b ← fresh
          edge leaves[t]! a
          edge a b

/-- The output of the construction: the number of vertices and the edge list. -/
def gadgetCode (Φ : CNF3) (k : ℕ) : ℕ × List (ℕ × ℕ) :=
  ((build Φ k).run (0, [])).2

/-- `G(Φ)` for target girth `g`, with padding `k = ⌈g / 8⌉`. -/
def GPhi (Φ : CNF3) (g : ℕ) : SimpleGraph (Fin (gadgetCode Φ (padK g)).1) :=
  edgeGraph _ (gadgetCode Φ (padK g)).2

/-- The reduction: connectify, then build `G(Φ)`. -/
def redCode (Φ : CNF3) (g : ℕ) : ℕ × List (ℕ × ℕ) :=
  gadgetCode (connectify Φ) (padK g)

/-- The graph produced by the reduction. -/
def red (Φ : CNF3) (g : ℕ) : SimpleGraph (Fin (redCode Φ g).1) :=
  edgeGraph _ (redCode Φ g).2

/-! ### The reduction from 3-SAT -/

/-- Theorem 2, reduction half: for `g ≥ 8` and every 3-CNF `Φ` with at least one clause, the
graph `red Φ g` is connected and bipartite; for every bipartition it is twin-free, has maximum
degree at most 4 and girth at least `g`, satisfies `r ≤ 3` iff `Φ` is satisfiable, and has
`r ≥ 3`; and it has at most `32000 m (m + g)` vertices for `m` clauses. -/
theorem reduction (Φ : CNF3) (hΦ : Φ ≠ []) (g : ℕ) (hg : 8 ≤ g) :
    (red Φ g).Connected ∧ (∃ side, IsBip (red Φ g) side) ∧
    (∀ side, IsBip (red Φ g) side →
      TwinFree (red Φ g) side ∧ MaxDegreeLe (red Φ g) 4 ∧ (g : ℕ∞) ≤ (red Φ g).egirth ∧
      (Sat Φ ↔ ReadLe (red Φ g) side 3) ∧ ¬ReadLe (red Φ g) side 2) ∧
    (redCode Φ g).1 ≤ 32000 * Φ.length * (Φ.length + g) := by
  sorry

/-! ## Corollary 2 -/

/-- Corollary 2, one-sided convention.
For any 3-CNF formula `Φ`, natural number `g ≥ 8` and bipartition
`side` of `red Φ g`, let `r = readability (red Φ g) side`.
For real numbers `ρ` and `A` with `ρ < 4/3` and `r ≤ A ≤ ρ r`,
`Φ` is satisfiable iff `A < 4`. -/
theorem gap_one_sided (Φ : CNF3) (g : ℕ) (hg : 8 ≤ g) (side : Fin (redCode Φ g).1 → Bool)
    (hb : IsBip (red Φ g) side) (ρ A : ℝ) (hρ : ρ < 4 / 3)
    (h₁ : (readability (red Φ g) side : ℝ) ≤ A) (h₂ : A ≤ ρ * readability (red Φ g) side) :
    Sat Φ ↔ A < 4 := by
  sorry

/-- Corollary 2, two-sided convention.
For any 3-CNF formula `Φ`, natural number `g ≥ 8` and bipartition
`side` of `red Φ g`, let `r = readability (red Φ g) side`.
For real numbers `ρ` and `A` with `0 < ρ`, `ρ² < 4/3` and `r / ρ ≤ A ≤ ρ r`,
`Φ` is satisfiable iff `A < 4 / ρ`. -/
theorem gap_two_sided (Φ : CNF3) (g : ℕ) (hg : 8 ≤ g) (side : Fin (redCode Φ g).1 → Bool)
    (hb : IsBip (red Φ g) side) (ρ A : ℝ) (h₀ : 0 < ρ) (hρ : ρ ^ 2 < 4 / 3)
    (h₁ : (readability (red Φ g) side : ℝ) / ρ ≤ A) (h₂ : A ≤ ρ * readability (red Φ g) side) :
    Sat Φ ↔ A < 4 / ρ := by
  sorry

/-! ## Supporting statements (Draft 1 C9-C19) -/

section Supporting

variable {V : Type*}

/-! ### The root-state automaton and attached trees -/

/-- C9 (exactness of the 38-state automaton): for every rooted tree `T` and every root state `s`,
`s ∈ S(T)` iff `T` has a partition satisfying conditions (1)-(4) whose root state at the root of
`T` is `s`. -/
theorem automaton_exact (T : RTree) (s : RootState) :
    s ∈ T.states ↔ ∃ c : Sym2 (Fin (T.n + 1)) → Fin 3,
      IsGoodPartition T.graph c ∧ HasRootState T.graph c 0 s := by
  sorry

/-- C10 (surviving states of `G₅₃`): the 21-vertex rooted tree `G₅₃` has
`S(G₅₃) = {(0, 0, M_L), (0, L₂, 0), (L₂, 0, 0)}`. -/
theorem states_G53 :
    G53.n + 1 = 21 ∧
      G53.states = {(S1.zero, S2.zero, S3.ML), (S1.zero, S2.L2, S3.zero),
        (S1.L2, S2.zero, S3.zero)} := by
  sorry

/-- C11 (root-state heritability): if `φ` places a private copy of the rooted tree `T` in `G` and
`c` is a partition of `G` satisfying conditions (1)-(4), then the restriction of `c` to the edges
of the copy, read on `T` as `e ↦ c (φ e)`, has at the root of `T` a root state that lies in
`S(T)`. -/
theorem rootState_attached (G : SimpleGraph V) (T : RTree) (φ : Fin (T.n + 1) → V)
    (hφ : IsAttached G T φ) (c : Sym2 V → Fin 3) (hc : IsGoodPartition G c) :
    ∃ s ∈ T.states, HasRootState T.graph (c ∘ Sym2.map φ) 0 s := by
  sorry

/-! ### Mode dichotomy and the gadgets -/

/-- C12 (mode dichotomy): let `g = φ 0` be a `G₅₃`-node with outside neighbours `e₁ ≠ e₂`, and
let `c` be a partition of `G` satisfying conditions (1)-(4). Then exactly one of the following
holds: (mode 1) the attached copy of `G₅₃` has root state `(0, 0, M_L)` at `g` and both edges
`(g, e₁)`, `(g, e₂)` lie in `E₁`; (mode 0) the attached copy has root state `(L₂, 0, 0)` at `g`
and neither `(g, e₁)` nor `(g, e₂)` lies in `E₁`. -/
theorem mode_dichotomy (G : SimpleGraph V) (φ : Fin (G53.n + 1) → V) (e₁ e₂ : V)
    (hg : IsG53Node G φ e₁ e₂) (c : Sym2 V → Fin 3) (hc : IsGoodPartition G c) :
    Xor'
      (HasRootState G53.graph (c ∘ Sym2.map φ) 0 (S1.zero, S2.zero, S3.ML) ∧
        ModeOne G c (φ 0) e₁ e₂)
      (HasRootState G53.graph (c ∘ Sym2.map φ) 0 (S1.L2, S2.zero, S3.zero) ∧
        ¬(colourClass G c 0).Adj (φ 0) e₁ ∧ ¬(colourClass G c 0).Adj (φ 0) e₂) := by
  sorry

/-- C13 (wire inverter and variable hub): let `g₁ = φ₁ 0` and `g₂ = φ₂ 0` be distinct
`G₅₃`-nodes joined through a vertex `f` with `N(f) = {g₁, g₂}`, where `f` is an outside neighbour
of each (their other outside neighbours are `a₁`, `a₂`). In every partition of `G` satisfying
conditions (1)-(4), `g₁` and `g₂` have opposite modes. -/
theorem inverter (G : SimpleGraph V) (φ₁ φ₂ : Fin (G53.n + 1) → V) (f a₁ a₂ : V)
    (h₁ : IsG53Node G φ₁ f a₁) (h₂ : IsG53Node G φ₂ f a₂) (hne : φ₁ 0 ≠ φ₂ 0)
    (hf : G.neighborSet f = {φ₁ 0, φ₂ 0}) (c : Sym2 V → Fin 3) (hc : IsGoodPartition G c) :
    (ModeOne G c (φ₁ 0) f a₁ ↔ ¬ModeOne G c (φ₂ 0) f a₂) := by
  sorry

/-- C14 (fan-out soundness at mode 1): in every partition of `G` satisfying conditions (1)-(4),
if the input node `g_in = φ₀ 0` of a fan-out junction is in mode 1, then both output nodes
`g_L = φL 0` and `g_R = φR 0` are in mode 1. -/
theorem fanout_one (G : SimpleGraph V) (φ₀ φL φR : Fin (G53.n + 1) → V)
    (z fL fR x₀ yL yR : V) (h : IsFanout G φ₀ φL φR z fL fR x₀ yL yR) (c : Sym2 V → Fin 3)
    (hc : IsGoodPartition G c) (h₀ : ModeOne G c (φ₀ 0) z x₀) :
    ModeOne G c (φL 0) fL yL ∧ ModeOne G c (φR 0) fR yR := by
  sorry

/-- C15 (fan-out exactness at mode 0): in every partition of `G` satisfying conditions (1)-(4),
if the input node `g_in = φ₀ 0` of a fan-out junction is in mode 0, then the output nodes
`g_L = φL 0` and `g_R = φR 0` are not both in mode 1. -/
theorem fanout_zero (G : SimpleGraph V) (φ₀ φL φR : Fin (G53.n + 1) → V)
    (z fL fR x₀ yL yR : V) (h : IsFanout G φ₀ φL φR z fL fR x₀ yL yR) (c : Sym2 V → Fin 3)
    (hc : IsGoodPartition G c) (h₀ : ¬ModeOne G c (φ₀ 0) z x₀) :
    ¬(ModeOne G c (φL 0) fL yL ∧ ModeOne G c (φR 0) fR yR) := by
  sorry

/-- C16 (clause soundness): let `q` have exactly the three distinct neighbours `f₁, f₂, f₃`, and
let each port `fⱼ` have exactly the two neighbours `q` and `gⱼ = φⱼ 0`, where `gⱼ` is a
`G₅₃`-node with outside neighbours `fⱼ` and `aⱼ`. In every partition of `G` satisfying
conditions (1)-(4), the nodes `g₁, g₂, g₃` are not all in mode 1. -/
theorem clause_sound (G : SimpleGraph V) (φ₁ φ₂ φ₃ : Fin (G53.n + 1) → V)
    (q f₁ f₂ f₃ a₁ a₂ a₃ : V) (hq : G.neighborSet q = {f₁, f₂, f₃}) (h₁₂ : f₁ ≠ f₂)
    (h₁₃ : f₁ ≠ f₃) (h₂₃ : f₂ ≠ f₃)
    (hf₁ : G.neighborSet f₁ = {q, φ₁ 0}) (hq₁ : q ≠ φ₁ 0)
    (hf₂ : G.neighborSet f₂ = {q, φ₂ 0}) (hq₂ : q ≠ φ₂ 0)
    (hf₃ : G.neighborSet f₃ = {q, φ₃ 0}) (hq₃ : q ≠ φ₃ 0)
    (hg₁ : IsG53Node G φ₁ f₁ a₁) (hg₂ : IsG53Node G φ₂ f₂ a₂) (hg₃ : IsG53Node G φ₃ f₃ a₃)
    (c : Sym2 V → Fin 3) (hc : IsGoodPartition G c) :
    ¬(ModeOne G c (φ₁ 0) f₁ a₁ ∧ ModeOne G c (φ₂ 0) f₂ a₂ ∧ ModeOne G c (φ₃ 0) f₃ a₃) := by
  sorry

end Supporting

/-! ### Readability lower bounds for explicit trees -/

/-- C17 (length-2 lower bound on `D`): the 20-vertex rooted tree `D = merge(P₂, P₃, L_C)` has
`r(D) ≥ 3` under every bipartition. -/
theorem lower2_D :
    tD.n + 1 = 20 ∧ ∀ side, IsBip tD.graph side → ¬ReadLe tD.graph side 2 := by
  sorry

/-- C18 (the 61-vertex witness `T₆₁`): `T₆₁ = merge(G₅₃, G₅₃, G₅₃)` has 61 vertices and
`r(T₆₁) ≥ 4` under every bipartition. -/
theorem t61_read_ge_four :
    T61.n + 1 = 61 ∧ ∀ side, IsBip T61.graph side → ¬ReadLe T61.graph side 3 := by
  sorry

/-- C19 (the 32-vertex witness `T₃₂`): `T₃₂ = merge(P₂, L_B, L_B, L_B)` has 32 vertices and
`r(T₃₂) ≥ 4` under every bipartition. -/
theorem t32_read_ge_four :
    T32.n + 1 = 32 ∧ ∀ side, IsBip T32.graph side → ¬ReadLe T32.graph side 3 := by
  sorry

end ReadabilityThreeBipartiteNpComplete
