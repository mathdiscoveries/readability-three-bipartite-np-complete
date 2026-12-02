/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Defs

set_option autoImplicit false

/-! Helper definitions and lemmas supporting `Sanity.lean` witness and mutant checks. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete.Sanity

open ReadabilityThreeBipartiteNpComplete SimpleGraph

/-! ## Edge lists -/

/-- The neighbours of `v` in the edge list `E`, as numbers. -/
def nb (E : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  E.filterMap fun e => if e.1 = v then some e.2 else if e.2 = v then some e.1 else none

/-- Membership in `nb E v` is an edge at `v`, in either orientation. -/
theorem mem_nb {E : List (ℕ × ℕ)} {v w : ℕ} : w ∈ nb E v ↔ (v, w) ∈ E ∨ (w, v) ∈ E := by
  simp only [nb, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, he, h⟩
    dsimp only at h
    split_ifs at h with h1 h2
    · cases h; subst h1; exact Or.inl he
    · cases h; subst h2; exact Or.inr he
  · rintro (h | h)
    · exact ⟨(v, w), h, by simp⟩
    · refine ⟨(w, v), h, ?_⟩
      by_cases hwv : w = v
      · subst hwv; simp
      · simp [hwv]

/-- Adjacency in `edgeGraph`, through `nb`. -/
theorem edgeGraph_adj {n : ℕ} {E : List (ℕ × ℕ)} {a b : Fin n} :
    (edgeGraph n E).Adj a b ↔ (a : ℕ) ≠ b ∧ (b : ℕ) ∈ nb E a := by
  simp only [edgeGraph, SimpleGraph.fromRel_adj, mem_nb, ne_eq, Fin.ext_iff]

/-- A two-colouring of the numbers that splits every listed edge makes `edgeGraph` bipartite. -/
theorem isBip_edgeGraph {n : ℕ} {E : List (ℕ × ℕ)} (s : ℕ → Bool)
    (h : E.all (fun e => s e.1 != s e.2) = true) :
    IsBip (edgeGraph n E) (fun i => s i) := by
  have h' : ∀ e ∈ E, s e.1 ≠ s e.2 := by simpa using h
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro v h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    exact Bool.false_ne_true h2
  · intro v w hvw
    rw [edgeGraph, SimpleGraph.fromRel_adj] at hvw
    have hne : s v ≠ s w := by
      rcases hvw.2 with h | h
      · exact h' _ h
      · exact (h' _ h).symm
    simp only [Set.mem_ofPred_eq]
    cases hv : s v <;> cases hw : s w <;> simp_all

/-! ## Star forests -/

/-- In `H`, every neighbour of `x` has no neighbour other than `x`. -/
def StarAt {V : Type*} (H : SimpleGraph V) (x : V) : Prop :=
  ∀ w, H.Adj x w → ∀ w', H.Adj w w' → w' = x

/-- Every vertex reachable from a star centre `x` is `x` or a neighbour of `x`. -/
theorem reach_starAt {V : Type*} {H : SimpleGraph V} {x : V} (hx : StarAt H x) {u : V}
    (hu : H.Reachable x u) : u = x ∨ H.Adj x u := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hu
  induction hu with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    rcases ih with rfl | hxb
    · exact Or.inr hbc
    · exact Or.inl (hx _ hxb _ hbc)

/-- `H` has no walk `a - b - c - d` with `a ≠ c` and `b ≠ d`. -/
def NoP4 {V : Type*} (H : SimpleGraph V) : Prop :=
  ∀ a b c d, H.Adj a b → H.Adj b c → H.Adj c d → a ≠ c → b ≠ d → False

/-- Without such walks, a vertex with two distinct neighbours is a star centre. -/
theorem starAt_of_two {V : Type*} {H : SimpleGraph V} (h4 : NoP4 H) {x a b : V}
    (ha : H.Adj x a) (hb : H.Adj x b) (hab : a ≠ b) : StarAt H x := by
  intro w hw w' hw'
  by_contra hne
  by_cases haw : a = w
  · subst haw
    exact h4 b x a w' hb.symm hw hw' (Ne.symm hab) (Ne.symm hne)
  · exact h4 a x w w' ha.symm hw hw' haw (Ne.symm hne)

/-- Without such walks, every vertex reaches a star centre. -/
theorem exists_starAt {V : Type*} {H : SimpleGraph V} (h4 : NoP4 H) (r : V) :
    ∃ x, H.Reachable r x ∧ StarAt H x := by
  by_cases hr : StarAt H r
  · exact ⟨r, SimpleGraph.Reachable.refl r, hr⟩
  · simp only [StarAt, not_forall] at hr
    obtain ⟨w, hw, w', hw', hne⟩ := hr
    exact ⟨w, hw.reachable, starAt_of_two h4 hw.symm hw' (Ne.symm hne)⟩

/-- A graph with no walk `a - b - c - d` (`a ≠ c`, `b ≠ d`) is a star forest. -/
theorem isStarForest_of_noP4 {V : Type*} {H : SimpleGraph V} (h4 : NoP4 H) :
    IsStarForest H := by
  intro C
  induction C using SimpleGraph.ConnectedComponent.ind with
  | h r =>
    obtain ⟨x, hrx, hx⟩ := exists_starAt h4 r
    refine ⟨x, fun u v huv hu => ?_⟩
    have hxu : H.Reachable x u :=
      hrx.symm.trans (SimpleGraph.ConnectedComponent.eq.1 hu).symm
    rcases reach_starAt hx hxu with rfl | hxu'
    · exact Or.inl rfl
    · exact Or.inr (hx u hxu' v huv)

/-- A star forest has no walk `a - b - c - d` with `a ≠ c` and `b ≠ d`. -/
theorem noP4_of_isStarForest {V : Type*} {H : SimpleGraph V} (hH : IsStarForest H) :
    NoP4 H := by
  intro a b c d hab hbc hcd hac hbd
  obtain ⟨x, hx⟩ := hH (H.connectedComponentMk b)
  have h1 := hx b a hab.symm rfl
  have h2 := hx b c hbc rfl
  have h3 := hx c d hcd (SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj hbc).symm
  rcases h2 with rfl | rfl
  · rcases h3 with h | h
    · exact H.ne_of_adj hbc h.symm
    · exact hbd h.symm
  · rcases h1 with h | h
    · exact H.ne_of_adj hbc h
    · exact hac h

/-! ## Conditions (1)-(4) as local checks on coloured neighbour lists -/

/-- The local form of conditions (1)-(4) at `v`, where `N i v` lists the colour-`i` neighbours
of `v`: no two-sided path of three edges in colour 0 or 1, the leaf rule, the matching rule and
condition (4). -/
def LocalOK (N : Fin 3 → ℕ → List ℕ) (v : ℕ) : Prop :=
  (∀ i : Fin 3, i ≠ 2 → ∀ w ∈ N i v, (∀ a ∈ N i v, a = w) ∨ ∀ d ∈ N i w, d = v) ∧
  (∀ x ∈ N 1 v, (∀ z ∈ N 1 v, z = x) ∨ N 0 x = []) ∧
  (∀ a ∈ N 2 v, ∀ b ∈ N 2 v, b = a) ∧
  ∀ w ∈ N 2 v, N 1 v = [] ∨ N 1 w = []

/-- The local checks are decidable. -/
instance (N : Fin 3 → ℕ → List ℕ) (v : ℕ) : Decidable (LocalOK N v) :=
  inferInstanceAs (Decidable
    ((∀ i : Fin 3, i ≠ 2 → ∀ w ∈ N i v, (∀ a ∈ N i v, a = w) ∨ ∀ d ∈ N i w, d = v) ∧
    (∀ x ∈ N 1 v, (∀ z ∈ N 1 v, z = x) ∨ N 0 x = []) ∧
    (∀ a ∈ N 2 v, ∀ b ∈ N 2 v, b = a) ∧
    ∀ w ∈ N 2 v, N 1 v = [] ∨ N 1 w = []))

/-- Local checks at every vertex give a partition with (1)-(4). -/
theorem isGood_of_local {n : ℕ} {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 3}
    {N : Fin 3 → ℕ → List ℕ}
    (hN : ∀ i a b, (colourClass G c i).Adj a b ↔ (a : ℕ) ≠ b ∧ (b : ℕ) ∈ N i a)
    (h : ∀ v ∈ List.range n, LocalOK N v) : IsGoodPartition G c := by
  have hv : ∀ v : Fin n, LocalOK N v := fun v => h v (List.mem_range.2 v.2)
  have h4 : ∀ i : Fin 3, i ≠ 2 → NoP4 (colourClass G c i) := by
    intro i hi a b c' d hab hbc hcd hac hbd
    rcases (hv b).1 i hi c' ((hN i b c').1 hbc).2 with h' | h'
    · exact hac (Fin.ext (h' a ((hN i b a).1 hab.symm).2))
    · exact hbd (Fin.ext (h' d ((hN i c' d).1 hcd).2)).symm
  refine ⟨isStarForest_of_noP4 (h4 0 (by decide)),
    ⟨isStarForest_of_noP4 (h4 1 (by decide)), ?_⟩, ?_, ?_⟩
  · intro x y hxy h2
    obtain ⟨a, b, ha, hb, hab⟩ :=
      Set.one_lt_encard_iff.1 (lt_of_lt_of_le (by norm_num) h2)
    have hyx : (x : ℕ) ∈ N 1 y := ((hN 1 y x).1 hxy.symm).2
    rcases (hv y).2.1 x hyx with h' | h'
    · exact absurd ((Fin.ext (h' a ((hN 1 y a).1 ha).2)).trans
        (Fin.ext (h' b ((hN 1 y b).1 hb).2)).symm) hab
    · refine Set.eq_empty_iff_forall_notMem.2 fun w hw => ?_
      have := ((hN 0 x w).1 hw).2
      rw [h'] at this
      exact List.not_mem_nil this
  · intro x a ha b hb
    exact (Fin.ext ((hv x).2.2.1 a ((hN 2 x a).1 ha).2 b ((hN 2 x b).1 hb).2)).symm
  · intro u v huv
    rcases (hv u).2.2.2 v ((hN 2 u v).1 huv).2 with h' | h'
    · refine Or.inl (Set.eq_empty_iff_forall_notMem.2 fun w hw => ?_)
      have := ((hN 1 u w).1 hw).2
      rw [h'] at this
      exact List.not_mem_nil this
    · refine Or.inr (Set.eq_empty_iff_forall_notMem.2 fun w hw => ?_)
      have := ((hN 1 v w).1 hw).2
      rw [h'] at this
      exact List.not_mem_nil this

/-- Conversely, a partition with (1)-(4) passes the local checks on any coloured neighbour lists
that list only edges of the right colour. -/
theorem local_of_isGood {n : ℕ} {G : SimpleGraph (Fin n)} {c : Sym2 (Fin n) → Fin 3}
    (hc : IsGoodPartition G c) {N : Fin 3 → ℕ → List ℕ}
    (hN : ∀ i (a b : ℕ), b ∈ N i a →
      ∃ a' b' : Fin n, (a' : ℕ) = a ∧ (b' : ℕ) = b ∧ (colourClass G c i).Adj a' b')
    (v : ℕ) : LocalOK N v := by
  obtain ⟨h1, ⟨h2, hleaf⟩, h3, h4⟩ := hc
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi w hw
    by_contra hcon
    simp only [not_or, not_forall] at hcon
    obtain ⟨⟨a, ha, hav⟩, ⟨d, hd, hdv⟩⟩ := hcon
    obtain ⟨v1, w1, rfl, rfl, hvw⟩ := hN i v w hw
    obtain ⟨v2, a2, hv2, rfl, hva⟩ := hN i _ a ha
    obtain ⟨w3, d3, hw3, rfl, hwd⟩ := hN i _ d hd
    obtain rfl : v1 = v2 := (Fin.ext hv2).symm
    obtain rfl : w1 = w3 := (Fin.ext hw3).symm
    have hstar : IsStarForest (colourClass G c i) := by
      rcases (by decide : ∀ j : Fin 3, j ≠ 2 → j = 0 ∨ j = 1) i hi with rfl | rfl
      · exact h1
      · exact h2
    exact noP4_of_isStarForest hstar _ _ _ _ hva.symm hvw hwd
      (fun h => hav (congrArg Fin.val h)) (fun h => hdv (congrArg Fin.val h).symm)
  · intro x hx
    by_contra hcon
    simp only [not_or, not_forall] at hcon
    obtain ⟨⟨z, hz, hzx⟩, hne⟩ := hcon
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
    obtain ⟨v1, x1, rfl, rfl, hvx⟩ := hN 1 v x hx
    obtain ⟨v2, z2, hv2, rfl, hvz⟩ := hN 1 _ z hz
    obtain ⟨x3, y3, hx3, rfl, hxy⟩ := hN 0 _ y hy
    obtain rfl : v1 = v2 := (Fin.ext hv2).symm
    obtain rfl : x1 = x3 := (Fin.ext hx3).symm
    have h2le : 2 ≤ ((colourClass G c 1).neighborSet v1).encard := by
      have hsub : ({x1, z2} : Set (Fin n)) ⊆ (colourClass G c 1).neighborSet v1 := by
        intro t ht
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ht
        rcases ht with rfl | rfl
        · exact hvx
        · exact hvz
      have hne' : x1 ≠ z2 := fun h => hzx (congrArg Fin.val h).symm
      rw [← Set.encard_pair hne']
      exact Set.encard_le_encard hsub
    have := hleaf x1 v1 hvx.symm h2le
    rw [Set.eq_empty_iff_forall_notMem] at this
    exact this y3 hxy
  · intro a ha b hb
    obtain ⟨v1, a1, rfl, rfl, hva⟩ := hN 2 v a ha
    obtain ⟨v2, b2, hv2, rfl, hvb⟩ := hN 2 _ b hb
    obtain rfl : v1 = v2 := (Fin.ext hv2).symm
    exact congrArg Fin.val (h3 v1 hvb hva)
  · intro w hw
    obtain ⟨v1, w1, rfl, rfl, hvw⟩ := hN 2 v w hw
    rcases h4 v1 w1 hvw with h' | h'
    · refine Or.inl ?_
      by_contra hne
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨v2, y2, hv2, rfl, hvy⟩ := hN 1 _ y hy
      obtain rfl : v1 = v2 := (Fin.ext hv2).symm
      rw [Set.eq_empty_iff_forall_notMem] at h'
      exact h' y2 hvy
    · refine Or.inr ?_
      by_contra hne
      obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ hne
      obtain ⟨w2, y2, hw2, rfl, hwy⟩ := hN 1 _ y hy
      obtain rfl : w1 = w2 := (Fin.ext hw2).symm
      rw [Set.eq_empty_iff_forall_notMem] at h'
      exact h' y2 hwy

/-! ## Coloured edge lists -/

/-- The graph of a coloured edge list `(a, b, colour)`. -/
def cgraph (n : ℕ) (CE : List (ℕ × ℕ × Fin 3)) : SimpleGraph (Fin n) :=
  edgeGraph n (CE.map fun t => (t.1, t.2.1))

/-- The colour of `{a, b}`: that of the first entry of `CE` listing it, `0` if none does. -/
def colOf (CE : List (ℕ × ℕ × Fin 3)) (a b : ℕ) : Fin 3 :=
  ((CE.find? fun t => (t.1 == a && t.2.1 == b) || (t.1 == b && t.2.1 == a)).map
    fun t => t.2.2).getD 0

/-- `colOf` is symmetric. -/
theorem colOf_comm (CE : List (ℕ × ℕ × Fin 3)) (a b : ℕ) : colOf CE a b = colOf CE b a := by
  simp only [colOf, Bool.or_comm]

/-- The edge colouring given by `CE`. -/
def ccol (n : ℕ) (CE : List (ℕ × ℕ × Fin 3)) : Sym2 (Fin n) → Fin 3 :=
  Sym2.lift ⟨fun a b => colOf CE a b, fun a b => colOf_comm CE a b⟩

/-- The colour-`i` neighbours of `v` in `CE`. -/
def cnb (CE : List (ℕ × ℕ × Fin 3)) (i : Fin 3) (v : ℕ) : List ℕ :=
  (nb (CE.map fun t => (t.1, t.2.1)) v).filter fun w => colOf CE v w == i

/-- `(colourClass G c i).Adj a b` unfolds to an edge of colour `i`. -/
theorem colourClass_adj {V : Type*} {G : SimpleGraph V} {c : Sym2 V → Fin 3} {i : Fin 3}
    {a b : V} : (colourClass G c i).Adj a b ↔ G.Adj a b ∧ c s(a, b) = i := by
  simp only [colourClass, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet]
  exact ⟨fun h => h.1, fun h => ⟨h, h.1.ne⟩⟩

/-- The colour classes of a coloured edge list, through `cnb`. -/
theorem colourClass_cgraph {n : ℕ} {CE : List (ℕ × ℕ × Fin 3)} (i : Fin 3) (a b : Fin n) :
    (colourClass (cgraph n CE) (ccol n CE) i).Adj a b ↔
      (a : ℕ) ≠ b ∧ (b : ℕ) ∈ cnb CE i a := by
  simp only [colourClass, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq,
    SimpleGraph.mem_edgeSet, cnb, List.mem_filter, ccol, Sym2.lift_mk, beq_iff_eq, cgraph,
    edgeGraph_adj, ne_eq, Fin.ext_iff]
  tauto

/-- The local checks on a coloured edge list give a partition with (1)-(4). -/
theorem good_of_check {n : ℕ} {CE : List (ℕ × ℕ × Fin 3)}
    (h : ∀ v ∈ List.range n, LocalOK (cnb CE) v) : IsGoodPartition (cgraph n CE) (ccol n CE) :=
  isGood_of_local (fun i a b => colourClass_cgraph i a b) h

/-! ## K₂ -/

/-- `K₂` with parts `{0}` and `{1}`. -/
abbrev K2 : SimpleGraph (Fin 2) := edgeGraph 2 [(0, 1)]

/-- The parts of `K₂`: `side i = (i = 1)`. -/
def sideK2 (i : Fin 2) : Bool := (i : ℕ) == 1

/-- `Overlaps` through the finite list of suffixes. -/
theorem overlaps_iff_tails (x y : List ℕ) :
    Overlaps x y ↔ ∃ z ∈ x.tails, z ≠ [] ∧ z <+: y := by
  simp only [Overlaps, List.mem_tails]
  exact exists_congr fun z => by tauto

/-- `Overlaps` is decidable. -/
instance (x y : List ℕ) : Decidable (Overlaps x y) :=
  decidable_of_iff _ (overlaps_iff_tails x y).symm

/-- `K₂` is bipartite with parts `{0}`, `{1}`. -/
theorem k2_bip : IsBip K2 sideK2 :=
  isBip_edgeGraph (fun k => k == 1) (by decide)

/-- `K₂` is twin-free. -/
theorem k2_twinFree : TwinFree K2 sideK2 := by
  intro x y h _
  exact (by decide : ∀ x y : Fin 2, sideK2 x = sideK2 y → x = y) x y h

/-- `K₂` has no `C₄`: `Fin 4` does not inject into `Fin 2`. -/
theorem k2_c4Free : C4Free K2 := by
  rintro ⟨f⟩
  have := Fintype.card_le_of_injective f f.injective
  simp at this

/-- `r(K₂) ≤ 3`, by the labeling `[0], [0]`. -/
theorem k2_readLe : ReadLe K2 sideK2 3 :=
  ⟨fun _ => [0], by unfold IsLabeling; decide, fun _ => (by decide : [0].length ≤ 3)⟩

/-- A graph on at most two vertices is acyclic. -/
theorem isAcyclic_of_card_le_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    (h : Fintype.card V ≤ 2) : G.IsAcyclic := by
  intro v c hc
  have h1 := hc.three_le_length
  have h2 := hc.support_nodup.length_le_card
  have h3 : c.support.tail.length = c.length := by simp [SimpleGraph.Walk.length_support]
  omega

/-- `K₂` has girth `⊤ ≥ 8`. -/
theorem k2_girth : (8 : ℕ∞) ≤ K2.egirth := by
  rw [SimpleGraph.egirth_eq_top.2 (isAcyclic_of_card_le_two _ (by simp))]
  exact le_top

/-- `K₂` has a partition with (1)-(4). -/
theorem k2_good : IsGoodPartition K2 (ccol 2 [(0, 1, 0)]) :=
  good_of_check (CE := [(0, 1, 0)]) (by decide)

/-! ## Private copies of rooted trees -/

/-- The vertex map of a copy of `T` on `o, o + 1, …, o + T.n` inside `Fin n`. -/
def emb (T : RTree) (o n : ℕ) (h : o + T.n + 1 ≤ n) : Fin (T.n + 1) → Fin n :=
  fun i => ⟨o + i, by have := i.isLt; omega⟩

/-- The range of `emb` is the interval `[o, o + T.n]`. -/
theorem mem_range_emb {T : RTree} {o n : ℕ} {h : o + T.n + 1 ≤ n} {w : Fin n} :
    w ∈ Set.range (emb T o n h) ↔ o ≤ (w : ℕ) ∧ (w : ℕ) < o + T.n + 1 := by
  constructor
  · rintro ⟨i, rfl⟩
    have := i.isLt
    simp only [emb]
    omega
  · rintro ⟨h1, h2⟩
    exact ⟨⟨w - o, by omega⟩, Fin.ext (by simp only [emb]; omega)⟩

/-- A copy on consecutive vertices is attached when two local checks hold. -/
theorem isAttached_emb {n : ℕ} {E : List (ℕ × ℕ)} (T : RTree) (o : ℕ) (h : o + T.n + 1 ≤ n)
    (hadj : ∀ i ∈ List.range (T.n + 1), ∀ j ∈ List.range (T.n + 1),
      (j ∈ nb T.edges i ↔ o + j ∈ nb E (o + i)))
    (hcl : ∀ i ∈ List.range (T.n + 1), i ≠ 0 →
      ∀ w ∈ nb E (o + i), o ≤ w ∧ w < o + T.n + 1) :
    IsAttached (edgeGraph n E) T (emb T o n h) where
  injective i j hij := Fin.ext (by have := congrArg Fin.val hij; simp only [emb] at this; omega)
  adj_iff i j := by
    rw [RTree.graph, edgeGraph_adj, edgeGraph_adj]
    simp only [emb]
    have := hadj i (List.mem_range.2 i.isLt) j (List.mem_range.2 j.isLt)
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, this.1 h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by omega, this.2 h2⟩
  closed i hi w hw := by
    rw [edgeGraph_adj] at hw
    rw [mem_range_emb]
    refine hcl i (List.mem_range.2 i.isLt) (fun h0 => hi ?_) w hw.2
    rw [Fin.ext_iff]
    simpa using h0

/-- A `G₅₃`-node from an attached copy and its outside neighbours. -/
theorem isG53Node_emb {n : ℕ} {E : List (ℕ × ℕ)} (o : ℕ) (h : o + G53.n + 1 ≤ n)
    (e₁ e₂ : Fin n) (hA : IsAttached (edgeGraph n E) G53 (emb G53 o n h)) (hne : e₁ ≠ e₂)
    (hout : ∀ w ∈ List.range n, (w ≠ o ∧ w ∈ nb E o ∧ ¬(o ≤ w ∧ w < o + G53.n + 1)) ↔
      (w = e₁ ∨ w = e₂)) :
    IsG53Node (edgeGraph n E) (emb G53 o n h) e₁ e₂ := by
  refine ⟨hA, hne, ?_⟩
  ext w
  have := hout w (List.mem_range.2 w.isLt)
  rw [Set.mem_sdiff, SimpleGraph.mem_neighborSet, edgeGraph_adj, mem_range_emb,
    Set.mem_insert_iff, Set.mem_singleton_iff, Fin.ext_iff, Fin.ext_iff]
  simp only [emb, Fin.val_zero, add_zero]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact this.1 ⟨Ne.symm h1, h2, h3⟩
  · intro hw
    obtain ⟨h1, h2, h3⟩ := this.2 hw
    exact ⟨⟨Ne.symm h1, h2⟩, h3⟩

/-- A neighbour set with two elements, from a check over the vertices. -/
theorem nbrSet_pair {n : ℕ} {E : List (ℕ × ℕ)} (v a b : Fin n)
    (h : ∀ w ∈ List.range n, (w ≠ v ∧ w ∈ nb E v) ↔ (w = a ∨ w = b)) :
    (edgeGraph n E).neighborSet v = {a, b} := by
  ext w
  have := h w (List.mem_range.2 w.isLt)
  rw [SimpleGraph.mem_neighborSet, edgeGraph_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
    Fin.ext_iff, Fin.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact this.1 ⟨Ne.symm h1, h2⟩
  · intro hw
    obtain ⟨h1, h2⟩ := this.2 hw
    exact ⟨Ne.symm h1, h2⟩

/-- A neighbour set with three elements, from a check over the vertices. -/
theorem nbrSet_triple {n : ℕ} {E : List (ℕ × ℕ)} (v a b c : Fin n)
    (h : ∀ w ∈ List.range n, (w ≠ v ∧ w ∈ nb E v) ↔ (w = a ∨ w = b ∨ w = c)) :
    (edgeGraph n E).neighborSet v = {a, b, c} := by
  ext w
  have := h w (List.mem_range.2 w.isLt)
  rw [SimpleGraph.mem_neighborSet, edgeGraph_adj, Set.mem_insert_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff, Fin.ext_iff, Fin.ext_iff, Fin.ext_iff]
  constructor
  · rintro ⟨h1, h2⟩
    exact this.1 ⟨Ne.symm h1, h2⟩
  · intro hw
    obtain ⟨h1, h2⟩ := this.2 hw
    exact ⟨Ne.symm h1, h2⟩

/-! ## Gadget graphs -/

/-- The edges of `G₅₃` moved up by `o`, coloured by `cs` in the order of `G53.edges`. -/
def g53C (o : ℕ) (cs : List (Fin 3)) : List (ℕ × ℕ × Fin 3) :=
  (G53.edges.zip cs).map fun p => (p.1.1 + o, p.1.2 + o, p.2)

/-- A colouring of `G₅₃` with root state `(0, 0, ML)` (the copy of a node in mode 1). -/
def modeOneCols : List (Fin 3) := [2, 1, 1, 2, 0, 2, 0, 2, 1, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1, 2]

/-- A colouring of `G₅₃` with root state `(L2, 0, 0)` (the copy of a node in mode 0). -/
def modeZeroCols : List (Fin 3) := [0, 0, 0, 2, 2, 0, 0, 2, 1, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1, 2]

/-- `G₅₃` has 21 vertices. -/
theorem g53_le (o n : ℕ) (h : o + 21 ≤ n) : o + G53.n + 1 ≤ n := by
  have : G53.n = 20 := by decide
  omega

/-- One `G₅₃`-node `0` with outside neighbours `21`, `22`. -/
def mdCE : List (ℕ × ℕ × Fin 3) := g53C 0 modeOneCols ++ [(0, 21, 0), (0, 22, 0)]

/-- Vertex `0` of `mdCE` is a `G₅₃`-node with outside neighbours `21`, `22`. -/
theorem md_node : IsG53Node (cgraph 23 mdCE) (emb G53 0 23 (g53_le 0 23 (by decide))) 21 22 :=
  isG53Node_emb 0 _ 21 22 (isAttached_emb _ _ _ (by decide +kernel) (by decide +kernel))
    (by decide) (by decide +kernel)

/-- `mdCE` is a partition with (1)-(4). -/
theorem md_good : IsGoodPartition (cgraph 23 mdCE) (ccol 23 mdCE) :=
  good_of_check (by decide +kernel)

/-- Two `G₅₃`-nodes `0`, `21` joined through `f = 42`, with outside neighbours `43`, `44`. -/
def invCE : List (ℕ × ℕ × Fin 3) :=
  g53C 0 modeZeroCols ++ g53C 21 modeOneCols ++
    [(0, 42, 1), (21, 42, 0), (0, 43, 2), (21, 44, 0)]

/-- Vertex `0` of `invCE` is a `G₅₃`-node with outside neighbours `42`, `43`. -/
theorem inv_node₁ :
    IsG53Node (cgraph 45 invCE) (emb G53 0 45 (g53_le 0 45 (by decide))) 42 43 :=
  isG53Node_emb 0 _ 42 43 (isAttached_emb _ _ _ (by decide +kernel) (by decide +kernel))
    (by decide) (by decide +kernel)

/-- Vertex `21` of `invCE` is a `G₅₃`-node with outside neighbours `42`, `44`. -/
theorem inv_node₂ :
    IsG53Node (cgraph 45 invCE) (emb G53 21 45 (g53_le 21 45 (by decide))) 42 44 :=
  isG53Node_emb 21 _ 42 44 (isAttached_emb _ _ _ (by decide +kernel) (by decide +kernel))
    (by decide) (by decide +kernel)

/-- The two nodes of `invCE` are distinct. -/
theorem inv_ne :
    emb G53 0 45 (g53_le 0 45 (by decide)) 0 ≠ emb G53 21 45 (g53_le 21 45 (by decide)) 0 := by
  decide

/-- The vertex `f = 42` of `invCE` has exactly the two nodes as neighbours. -/
theorem inv_f : (cgraph 45 invCE).neighborSet 42 =
    {emb G53 0 45 (g53_le 0 45 (by decide)) 0, emb G53 21 45 (g53_le 21 45 (by decide)) 0} :=
  nbrSet_pair _ _ _ (by decide +kernel)

/-- `invCE` is a partition with (1)-(4). -/
theorem inv_good : IsGoodPartition (cgraph 45 invCE) (ccol 45 invCE) :=
  good_of_check (by decide +kernel)

/-- The fan-out junction: nodes `0`, `21`, `42`, `z = 63`, `f_L = 64`, `f_R = 65`, outside
neighbours `x₀ = 66`, `y_L = 67`, `y_R = 68`; the input node in mode 1. -/
def fan1CE : List (ℕ × ℕ × Fin 3) :=
  g53C 0 modeOneCols ++ g53C 21 modeOneCols ++ g53C 42 modeOneCols ++
  [(0, 63, 0), (0, 66, 0), (63, 64, 1), (63, 65, 2), (64, 21, 0), (65, 42, 0), (21, 67, 0),
    (42, 68, 0)]

/-- `fan1CE` is a partition with (1)-(4). -/
theorem fan1_good : IsGoodPartition (cgraph 69 fan1CE) (ccol 69 fan1CE) :=
  good_of_check (by decide +kernel)

/-- The graph of `fan1CE` is a fan-out junction. -/
theorem fan1_isFanout :
    IsFanout (cgraph 69 fan1CE) (emb G53 0 69 (g53_le 0 69 (by decide)))
      (emb G53 21 69 (g53_le 21 69 (by decide))) (emb G53 42 69 (g53_le 42 69 (by decide)))
      63 64 65 66 67 68 :=
  ⟨isG53Node_emb 0 _ 63 66 (isAttached_emb _ _ _ (by decide +kernel) (by decide +kernel))
      (by decide) (by decide +kernel),
    isG53Node_emb 21 _ 64 67 (isAttached_emb _ _ _ (by decide +kernel) (by decide +kernel))
      (by decide) (by decide +kernel),
    isG53Node_emb 42 _ 65 68 (isAttached_emb _ _ _ (by decide +kernel) (by decide +kernel))
      (by decide) (by decide +kernel),
    nbrSet_triple _ _ _ _ (by decide +kernel), by decide, by decide, by decide,
    nbrSet_pair _ _ _ (by decide +kernel), by decide, nbrSet_pair _ _ _ (by decide +kernel),
    by decide⟩

/-- The input node of `fan1CE` is in mode 1. -/
theorem fan1_modeOne :
    ModeOne (cgraph 69 fan1CE) (ccol 69 fan1CE) (emb G53 0 69 (g53_le 0 69 (by decide)) 0)
      63 66 :=
  ⟨(colourClass_cgraph 0 _ _).2 (by decide +kernel),
    (colourClass_cgraph 0 _ _).2 (by decide +kernel)⟩

/-- The same fan-out junction with the input node in mode 0. -/
def fan0CE : List (ℕ × ℕ × Fin 3) :=
  g53C 0 modeZeroCols ++ g53C 21 modeZeroCols ++ g53C 42 modeOneCols ++
  [(0, 63, 1), (0, 66, 2), (63, 64, 0), (63, 65, 2), (64, 21, 2), (65, 42, 0), (21, 67, 1),
    (42, 68, 0)]

/-- `fan0CE` and `fan1CE` colour the same graph. -/
theorem fan0_graph : cgraph 69 fan0CE = cgraph 69 fan1CE :=
  congrArg (edgeGraph 69) (by decide +kernel)

/-- `fan0CE` is a partition with (1)-(4) of the fan-out graph. -/
theorem fan0_good : IsGoodPartition (cgraph 69 fan1CE) (ccol 69 fan0CE) :=
  fan0_graph ▸ good_of_check (by decide +kernel)

/-- The input node of `fan0CE` is in mode 0. -/
theorem fan0_not_modeOne :
    ¬ModeOne (cgraph 69 fan1CE) (ccol 69 fan0CE) (emb G53 0 69 (g53_le 0 69 (by decide)) 0)
      63 66 :=
  fun h => absurd (colourClass_adj.1 h.1).2 (by decide +kernel)

/-- The clause gate: nodes `0`, `21`, `42`, clause vertex `q = 63`, ports `64`, `65`, `66`, outside
neighbours `67`, `68`, `69`. -/
def clCE : List (ℕ × ℕ × Fin 3) :=
  g53C 0 modeZeroCols ++ g53C 21 modeOneCols ++ g53C 42 modeOneCols ++
  [(63, 64, 0), (63, 65, 1), (63, 66, 2), (64, 0, 2), (65, 21, 0), (66, 42, 0), (0, 67, 1),
    (21, 68, 0), (42, 69, 0)]

/-- Vertex `0` of `clCE` is a `G₅₃`-node with outside neighbours `64`, `67`. -/
theorem cl_node₁ :
    IsG53Node (cgraph 70 clCE) (emb G53 0 70 (g53_le 0 70 (by decide))) 64 67 :=
  isG53Node_emb 0 _ 64 67 (isAttached_emb _ _ _ (by decide +kernel) (by decide +kernel))
    (by decide) (by decide +kernel)

/-- Vertex `21` of `clCE` is a `G₅₃`-node with outside neighbours `65`, `68`. -/
theorem cl_node₂ :
    IsG53Node (cgraph 70 clCE) (emb G53 21 70 (g53_le 21 70 (by decide))) 65 68 :=
  isG53Node_emb 21 _ 65 68 (isAttached_emb _ _ _ (by decide +kernel) (by decide +kernel))
    (by decide) (by decide +kernel)

/-- Vertex `42` of `clCE` is a `G₅₃`-node with outside neighbours `66`, `69`. -/
theorem cl_node₃ :
    IsG53Node (cgraph 70 clCE) (emb G53 42 70 (g53_le 42 70 (by decide))) 66 69 :=
  isG53Node_emb 42 _ 66 69 (isAttached_emb _ _ _ (by decide +kernel) (by decide +kernel))
    (by decide) (by decide +kernel)

/-- The clause vertex `63` has the three ports as neighbours. -/
theorem cl_q : (cgraph 70 clCE).neighborSet 63 = {64, 65, 66} :=
  nbrSet_triple _ _ _ _ (by decide +kernel)

/-- Port `64` joins the clause vertex and the first node. -/
theorem cl_f₁ :
    (cgraph 70 clCE).neighborSet 64 = {63, emb G53 0 70 (g53_le 0 70 (by decide)) 0} :=
  nbrSet_pair _ _ _ (by decide +kernel)

/-- Port `65` joins the clause vertex and the second node. -/
theorem cl_f₂ :
    (cgraph 70 clCE).neighborSet 65 = {63, emb G53 21 70 (g53_le 21 70 (by decide)) 0} :=
  nbrSet_pair _ _ _ (by decide +kernel)

/-- Port `66` joins the clause vertex and the third node. -/
theorem cl_f₃ :
    (cgraph 70 clCE).neighborSet 66 = {63, emb G53 42 70 (g53_le 42 70 (by decide)) 0} :=
  nbrSet_pair _ _ _ (by decide +kernel)

/-- `clCE` is a partition with (1)-(4). -/
theorem cl_good : IsGoodPartition (cgraph 70 clCE) (ccol 70 clCE) :=
  good_of_check (by decide +kernel)

/-! ## Trees and formulas -/

/-- The depth parity of the vertices of `T` (root `false`), in the numbering of `RTree.edges`. -/
def par : RTree → ℕ → Bool
  | .leaf, _ => false
  | .lift _, 0 => false
  | .lift t, i + 1 => !par t i
  | .merge a b, i => if i ≤ a.n then par a i else par b (i - a.n)

/-- `D` is bipartite by depth parity. -/
theorem tD_bip : IsBip tD.graph (fun i => par tD i) :=
  isBip_edgeGraph (par tD) (by decide +kernel)

/-- `T₆₁` is bipartite by depth parity. -/
theorem T61_bip : IsBip T61.graph (fun i => par T61 i) :=
  isBip_edgeGraph (par T61) (by decide +kernel)

/-- `T₃₂` is bipartite by depth parity. -/
theorem T32_bip : IsBip T32.graph (fun i => par T32 i) :=
  isBip_edgeGraph (par T32) (by decide +kernel)

/-- The one-clause formula `x₀ ∨ x₀ ∨ ¬x₀`. -/
def Φ1 : CNF3 := [((0, true), (0, true), (0, false))]

/-- A bipartition of `G(Φ1)` at `g = 8` (271 vertices), as a bit mask. -/
def gpSide (k : ℕ) : Bool :=
  Nat.testBit
    1327998981691374878238582057511288682778403556062210899898560790792401851778282206 k

/-- `G(Φ1)` at `g = 8` is bipartite by the mask `gpSide`. -/
theorem gp_bip : IsBip (GPhi Φ1 8) (fun i => gpSide i) :=
  isBip_edgeGraph gpSide (by decide +kernel)

/-- `G([])` (no vertices) is bipartite. -/
theorem gp0_bip : IsBip (GPhi [] 8) (fun i => (fun _ => false) i) :=
  isBip_edgeGraph (fun _ => false) (by decide)

/-- `red [] 8` (no vertices) is bipartite. -/
theorem red0_bip : IsBip (red [] 8) (fun i => (fun _ => false) i) :=
  isBip_edgeGraph (fun _ => false) (by decide)

/-- `red [] 8` has no vertices. -/
theorem red0_card : (redCode [] 8).1 = 0 := by decide

/-- The reduction's graph for the empty formula is empty, so its readability is `0`. -/
theorem red0_readability (side : Fin (redCode [] 8).1 → Bool) :
    readability (red [] 8) side = 0 := by
  unfold readability
  rw [Nat.sInf_eq_zero]
  left
  show ReadLe (red [] 8) side 0
  exact ⟨fun _ => [], fun u => absurd u.isLt (by have := red0_card; omega), fun _ => le_refl _⟩

/-- The one-clause formula `x₀ ∨ x₀ ∨ x₀`. -/
def Φ0 : CNF3 := [((0, true), (0, true), (0, true))]

/-- The incidence graph of `Φ0` (one clause, one variable) is connected. -/
theorem incid_connected : (incidenceGraph Φ0).Connected := by
  have hadj : ∀ j, (incidenceGraph Φ0).Adj (.inl ⟨0, by decide⟩) (.inr j) := by
    intro j
    rw [incidenceGraph, SimpleGraph.fromRel_adj]
    refine ⟨Sum.inl_ne_inr, Or.inl ?_⟩
    show (vars Φ0)[j] ∈ (Φ0[(⟨0, by decide⟩ : Fin Φ0.length)]).lits.map Prod.fst
    revert j
    decide
  have hreach : ∀ u, (incidenceGraph Φ0).Reachable (.inl ⟨0, by decide⟩) u := by
    rintro (i | j)
    · obtain rfl : i = ⟨0, by decide⟩ := Fin.ext (by have := i.isLt; simp [Φ0] at this; omega)
      exact SimpleGraph.Reachable.refl _
    · exact (hadj j).reachable
  have : Nonempty (Fin Φ0.length ⊕ Fin (vars Φ0).length) := ⟨.inl ⟨0, by decide⟩⟩
  exact ⟨fun u v => (hreach u).symm.trans (hreach v)⟩


/-- `1 < 4 / 3` in `ℝ`. -/
theorem four_thirds : (1 : ℝ) < 4 / 3 :=
  (one_lt_div zero_lt_three).2 (by exact_mod_cast (show (3 : ℕ) < 4 by decide))


/-- The edges of `W`: parts `{0, …, 3}` and `{4, …, 7}`, girth 4, twin-free. -/
def wE : List (ℕ × ℕ) :=
  [(0, 4), (0, 5), (0, 6), (0, 7), (1, 4), (1, 5), (1, 7), (2, 4), (2, 5), (2, 6), (3, 4)]

/-- The 8-vertex girth-4 twin-free counterexample graph `W` for dropping `C₄`-free from Theorem 1. -/
abbrev W : SimpleGraph (Fin 8) := edgeGraph 8 wE

/-- The parts of `W`: `side i = (4 ≤ i)`. -/
def sideW (i : Fin 8) : Bool := decide (4 ≤ (i : ℕ))

/-- A labeling of `W` by strings of length 3. -/
def labW (i : Fin 8) : List ℕ :=
  [[0, 0, 1], [0, 0, 0], [1, 0, 1], [0, 1, 2], [0, 1, 2], [0, 1, 0], [1, 0, 0], [0, 0, 1]].getD i []


/-- `k` as a vertex of `W`. -/
def toF (k : ℕ) : Fin 8 := ⟨k % 8, Nat.mod_lt _ (by decide)⟩

/-- The 4-cycle `0 - 4 - 1 - 5` of `W`. -/
def c4W (i : Fin 4) : Fin 8 := toF ([0, 4, 1, 5].getD i 0)


/-- The colour-`i` neighbours of `v` in a list of edges with colours. -/
def pnb (CE : List ((ℕ × ℕ) × Fin 3)) (i : Fin 3) (v : ℕ) : List ℕ :=
  CE.filterMap fun t =>
    if t.2 = i then (if t.1.1 = v then some t.1.2 else if t.1.2 = v then some t.1.1 else none)
    else none

/-- Membership in `pnb` is a listed edge of the given colour at `v`. -/
theorem mem_pnb {CE : List ((ℕ × ℕ) × Fin 3)} {i : Fin 3} {v w : ℕ} (h : w ∈ pnb CE i v) :
    ∃ t ∈ CE, t.2 = i ∧ ((t.1.1 = v ∧ t.1.2 = w) ∨ (t.1.2 = v ∧ t.1.1 = w)) := by
  simp only [pnb, List.mem_filterMap] at h
  obtain ⟨t, ht, h⟩ := h
  split_ifs at h with h1 h2 h3 <;> cases h
  · exact ⟨t, ht, h1, Or.inl ⟨h2, rfl⟩⟩
  · exact ⟨t, ht, h1, Or.inr ⟨h3, rfl⟩⟩

/-- The local checks on the first edges of `S`, coloured by `cs`. -/
def okPre (S : List (ℕ × ℕ)) (vs : List ℕ) (cs : List (Fin 3)) : Bool :=
  decide (∀ v ∈ vs, LocalOK (pnb (S.zip cs)) v)

/-- A pruned search: no extension of the colours `pre` by `k` more colours passes the local
checks on every prefix of `S`. -/
def noExt (S : List (ℕ × ℕ)) (vs : List ℕ) : List (Fin 3) → ℕ → Bool
  | pre, 0 => !okPre S vs pre
  | pre, k + 1 => (List.finRange 3).all fun x =>
      !okPre S vs (pre ++ [x]) || noExt S vs (pre ++ [x]) k

/-- If the search says no, no colouring passes the checks on every prefix. -/
theorem noExt_sound (S : List (ℕ × ℕ)) (vs : List ℕ) :
    ∀ (k : ℕ) (pre cs : List (Fin 3)), cs.length = k →
      (∀ j, okPre S vs (pre ++ cs.take j) = true) → noExt S vs pre k = false
  | 0, pre, cs, _, h => by
    have := h 0
    simp only [List.take_zero, List.append_nil] at this
    simp [noExt, this]
  | k + 1, pre, x :: cs, hl, h => by
    have h1 : okPre S vs (pre ++ [x]) = true := by simpa using h 1
    have h2 := noExt_sound S vs k (pre ++ [x]) cs (by simpa using hl)
      (fun j => by simpa using h (j + 1))
    rw [noExt, Bool.eq_false_iff]
    intro hall
    rw [List.all_eq_true] at hall
    have := hall x (List.mem_finRange x)
    rw [h1, h2] at this
    exact Bool.false_ne_true this

/-- An entry of `S` zipped with a prefix of `S.map f` is `(e, f e)`. -/
theorem mem_zip_take_map {α β : Type*} (f : α → β) :
    ∀ (S : List α) (j : ℕ) (t : α × β), t ∈ S.zip ((S.map f).take j) → t.1 ∈ S ∧ t.2 = f t.1
  | [], _, _, h => by simp at h
  | _ :: _, 0, _, h => by simp at h
  | a :: S, j + 1, t, h => by
    simp only [List.map_cons, List.take_succ_cons, List.zip_cons_cons, List.mem_cons] at h
    rcases h with rfl | h
    · exact ⟨List.mem_cons_self .., rfl⟩
    · obtain ⟨h1, h2⟩ := mem_zip_take_map f S j t h
      exact ⟨List.mem_cons_of_mem _ h1, h2⟩

/-- Nine edges of `W` (a `K₂,₃` and three more), in the order of the search. -/
def wS : List (ℕ × ℕ) := [(0, 4), (1, 4), (0, 5), (1, 5), (2, 5), (2, 4), (2, 6), (1, 7), (0, 6)]

/-- The nine search edges are edges of `W`. -/
theorem wS_spec : ∀ e ∈ wS, e.1 < 8 ∧ e.2 < 8 ∧ W.Adj (toF e.1) (toF e.2) := by decide

/-- The pruned search over the colourings of `wS` finds none. -/
theorem wS_search : noExt wS (List.range 8) [] wS.length = true := by decide +kernel


end ReadabilityThreeBipartiteNpComplete.Sanity
