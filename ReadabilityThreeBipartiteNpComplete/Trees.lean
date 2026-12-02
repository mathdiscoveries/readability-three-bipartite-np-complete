/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Automaton
public import ReadabilityThreeBipartiteNpComplete.States
public import ReadabilityThreeBipartiteNpComplete.Theorem1Nec

set_option autoImplicit false

/-! Lower bounds on the concrete trees: `r(D) ≥ 3` (`treeD_not_readLe_two`),
`r(T₆₁) ≥ 4` (`T61_not_readLe_three`), and `r(T₃₂) ≥ 4` (`T32_not_readLe_three`).

`C₄`-freeness holds for every `RTree` by structural induction (`noC4_rtree`). Twin-freeness
of `D`, `T₆₁` and `T₃₂` is verified by a linear-time leaf-parent uniqueness check (`decide`
on the 20/32/61 vertices). The length-2 obstruction is stated in general form
(`CFH.not_readLe_two_of_star3`) so lane (g) can reuse it directly for `GPhi_not_readLe_two`. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete

namespace CFH

variable {V : Type*}

/-! ### `NoC4` and `C₄`-freeness of every `RTree` -/

/-- No 4-cycle `a - b - c - d - a` with `a ≠ c` and `b ≠ d`. -/
def NoC4 (G : SimpleGraph V) : Prop :=
  ∀ a b c d, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → a ≠ c → b ≠ d → False

theorem c4Free_of_noC4 {G : SimpleGraph V} (h : NoC4 G) : C4Free G := by
  intro ⟨⟨⟨f, hmap⟩, hinj⟩⟩
  have a01 : (SimpleGraph.cycleGraph 4).Adj 0 1 :=
    (SimpleGraph.cycleGraph_adj (n := 2)).mpr (by decide)
  have a12 : (SimpleGraph.cycleGraph 4).Adj 1 2 :=
    (SimpleGraph.cycleGraph_adj (n := 2)).mpr (by decide)
  have a23 : (SimpleGraph.cycleGraph 4).Adj 2 3 :=
    (SimpleGraph.cycleGraph_adj (n := 2)).mpr (by decide)
  have a30 : (SimpleGraph.cycleGraph 4).Adj 3 0 :=
    (SimpleGraph.cycleGraph_adj (n := 2)).mpr (by decide)
  exact h (f 0) (f 1) (f 2) (f 3) (hmap a01) (hmap a12) (hmap a23) (hmap a30)
    (fun e => absurd (hinj e) (by decide))
    (fun e => absurd (hinj e) (by decide))

theorem noC4_rtree : ∀ T : RTree, NoC4 T.graph
  | .leaf => fun a b _ _ hab _ _ _ _ _ => leaf_no_adj a b hab
  | .lift t => by
    have ih := noC4_rtree t
    intro a b c d hab hbc hcd hda hac hbd
    have no0 : ∀ {x y z : Fin ((RTree.lift t).n + 1)},
        (RTree.lift t).graph.Adj x y → (RTree.lift t).graph.Adj x z → y ≠ z → x ≠ 0 := by
      intro x y z hxy hxz hyz hx
      subst hx
      rw [lift_adj_zero] at hxy hxz
      exact hyz (hxy.trans hxz.symm)
    obtain ⟨a', rfl⟩ := (mem_range_sc t).mpr (no0 hab hda.symm hbd)
    obtain ⟨b', rfl⟩ := (mem_range_sc t).mpr (no0 hab.symm hbc hac)
    obtain ⟨c', rfl⟩ := (mem_range_sc t).mpr (no0 hbc.symm hcd hbd)
    obtain ⟨d', rfl⟩ := (mem_range_sc t).mpr (no0 hcd.symm hda hac.symm)
    exact ih a' b' c' d'
      ((lift_adj_sc t _ _).mp hab) ((lift_adj_sc t _ _).mp hbc)
      ((lift_adj_sc t _ _).mp hcd) ((lift_adj_sc t _ _).mp hda)
      (fun e => hac (congrArg (sc t) e)) (fun e => hbd (congrArg (sc t) e))
  | .merge a b => by
    have iha := noC4_rtree a
    have ihb := noC4_rtree b
    let G := (RTree.merge a b).graph
    let A := Set.range (ia a b)
    let B := Set.range (ib a b)
    have sp := split_merge a b (fun _ => 0)
    have hedge : ∀ x y, G.Adj x y → (x ∈ A ∧ y ∈ A) ∨ (x ∈ B ∧ y ∈ B) := fun x y h =>
      sp.edge 0 x y (colourClass_adj.mpr ⟨h, rfl⟩)
    have stepA : ∀ {x y}, G.Adj x y → x ∈ A → x ≠ 0 → y ∈ A := fun h hx hx0 =>
      (hedge _ _ h).elim And.right fun hb => absurd (sp.inter _ hx hb.1) hx0
    have stepB : ∀ {x y}, G.Adj x y → x ∈ B → x ≠ 0 → y ∈ B := fun h hx hx0 =>
      (hedge _ _ h).elim (fun ha => absurd (sp.inter _ ha.1 hx) hx0) And.right
    have inA : ∀ v0 v1 v2 v3, G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v0 →
        v0 ≠ v2 → v1 ≠ v3 → v0 ∈ A → v1 ∈ A → v2 ∈ A → v3 ∈ A → False := by
      rintro _ _ _ _ h01 h12 h23 h30 h02 h13 ⟨a0, rfl⟩ ⟨a1, rfl⟩ ⟨a2, rfl⟩ ⟨a3, rfl⟩
      exact iha a0 a1 a2 a3
        ((merge_adj_ia a b _ _).mp h01) ((merge_adj_ia a b _ _).mp h12)
        ((merge_adj_ia a b _ _).mp h23) ((merge_adj_ia a b _ _).mp h30)
        (fun e => h02 (congrArg (ia a b) e)) (fun e => h13 (congrArg (ia a b) e))
    have inB : ∀ v0 v1 v2 v3, G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v0 →
        v0 ≠ v2 → v1 ≠ v3 → v0 ∈ B → v1 ∈ B → v2 ∈ B → v3 ∈ B → False := by
      rintro _ _ _ _ h01 h12 h23 h30 h02 h13 ⟨b0, rfl⟩ ⟨b1, rfl⟩ ⟨b2, rfl⟩ ⟨b3, rfl⟩
      exact ihb b0 b1 b2 b3
        ((merge_adj_ib a b _ _).mp h01) ((merge_adj_ib a b _ _).mp h12)
        ((merge_adj_ib a b _ _).mp h23) ((merge_adj_ib a b _ _).mp h30)
        (fun e => h02 (congrArg (ib a b) e)) (fun e => h13 (congrArg (ib a b) e))
    have zeroCase : ∀ v0 v1 v2 v3, G.Adj v0 v1 → G.Adj v1 v2 → G.Adj v2 v3 → G.Adj v3 v0 →
        v0 ≠ v2 → v1 ≠ v3 → v0 = 0 → False := by
      intro v0 v1 v2 v3 h01 h12 h23 h30 h02 h13 hv0
      subst hv0
      have hv2 : v2 ≠ 0 := h02.symm
      rcases hedge v1 v2 h12 with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact inA 0 v1 v2 v3 h01 h12 h23 h30 h02 h13 sp.memA h1 h2 (stepA h23 h2 hv2)
      · exact inB 0 v1 v2 v3 h01 h12 h23 h30 h02 h13 sp.memB h1 h2 (stepB h23 h2 hv2)
    intro v0 v1 v2 v3 h01 h12 h23 h30 h02 h13
    by_cases hv0 : v0 = 0
    · exact zeroCase v0 v1 v2 v3 h01 h12 h23 h30 h02 h13 hv0
    by_cases hv1 : v1 = 0
    · exact zeroCase v1 v2 v3 v0 h12 h23 h30 h01 h13 h02.symm hv1
    by_cases hv2 : v2 = 0
    · exact zeroCase v2 v3 v0 v1 h23 h30 h01 h12 h02.symm h13.symm hv2
    by_cases hv3 : v3 = 0
    · exact zeroCase v3 v0 v1 v2 h30 h01 h12 h23 h13.symm h02 hv3
    rcases hedge v0 v1 h01 with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have h2 := stepA h12 h1 hv1
      exact inA v0 v1 v2 v3 h01 h12 h23 h30 h02 h13 h0 h1 h2 (stepA h23 h2 hv2)
    · have h2 := stepB h12 h1 hv1
      exact inB v0 v1 v2 v3 h01 h12 h23 h30 h02 h13 h0 h1 h2 (stepB h23 h2 hv2)

/-! ### Linear-time twin-freeness check on edge lists -/

/-- Neighbours of `v` in an edge list `E`. -/
def nbrs (E : List (ℕ × ℕ)) (v : ℕ) : List ℕ :=
  E.filterMap fun e => if e.1 = v then some e.2 else if e.2 = v then some e.1 else none

theorem mem_nbrs {E : List (ℕ × ℕ)} {v w : ℕ} :
    w ∈ nbrs E v ↔ (v, w) ∈ E ∨ (w, v) ∈ E := by
  simp only [nbrs, List.mem_filterMap]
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

/-- Classification of a neighbour list into 0, 1 (with its unique element), or ≥ 2 distinct
elements. -/
inductive NbrKind
  | zero
  | one (p : ℕ)
  | many
  deriving DecidableEq

def nbrKind : List ℕ → NbrKind
  | [] => .zero
  | a :: l => if l.all (· == a) then .one a else .many

theorem nbrKind_one {l : List ℕ} {p : ℕ} (h : nbrKind l = .one p) :
    p ∈ l ∧ ∀ w ∈ l, w = p := by
  cases l with
  | nil => cases h
  | cons a t =>
    dsimp only [nbrKind] at h
    split_ifs at h with hall
    cases h
    refine ⟨List.mem_cons_self, fun w hw => ?_⟩
    rcases List.mem_cons.mp hw with rfl | hwt
    · rfl
    · exact beq_iff_eq.mp ((List.all_eq_true.mp hall) w hwt)

theorem nbrKind_many {l : List ℕ} (h : nbrKind l = .many) :
    ∃ a b, a ∈ l ∧ b ∈ l ∧ a ≠ b := by
  cases l with
  | nil => cases h
  | cons a t =>
    dsimp only [nbrKind] at h
    split_ifs at h with hall
    have hne : ¬∀ b ∈ t, (b == a) = true := fun ha => hall (List.all_eq_true.mpr ha)
    push Not at hne
    obtain ⟨b, hbt, hba⟩ := hne
    exact ⟨a, b, List.mem_cons_self, List.mem_cons_of_mem a hbt,
      fun e => hba (beq_iff_eq.mpr e.symm)⟩

theorem filterMap_nodup_inj {α β : Type*} {f : α → Option β} {l : List α}
    (hl : l.Nodup) (hf : (l.filterMap f).Nodup) {a b : α} {p : β}
    (ha : a ∈ l) (hb : b ∈ l) (hfa : f a = some p) (hfb : f b = some p) : a = b := by
  induction l with
  | nil => cases ha
  | cons h t ih =>
    obtain ⟨hnt, ht⟩ := List.nodup_cons.mp hl
    cases hfh : f h with
    | none =>
      simp only [List.filterMap_cons, hfh] at hf
      rcases List.mem_cons.mp ha with rfl | hat
      · rw [hfa] at hfh; cases hfh
      rcases List.mem_cons.mp hb with rfl | hbt
      · rw [hfb] at hfh; cases hfh
      exact ih ht hf hat hbt
    | some q =>
      simp only [List.filterMap_cons, hfh, List.nodup_cons] at hf
      obtain ⟨hqnt, hft⟩ := hf
      rcases List.mem_cons.mp ha with rfl | hat <;> rcases List.mem_cons.mp hb with rfl | hbt
      · rfl
      · rw [hfa] at hfh
        cases hfh
        exact absurd (List.mem_filterMap.mpr ⟨b, hbt, hfb⟩) hqnt
      · rw [hfb] at hfh
        cases hfh
        exact absurd (List.mem_filterMap.mpr ⟨a, hat, hfa⟩) hqnt
      · exact ih ht hft hat hbt

/-- The parent list of all degree-1 vertices in `0, …, n - 1`. -/
def leafParents (n : ℕ) (E : List (ℕ × ℕ)) : List ℕ :=
  (List.range n).filterMap fun v =>
    match nbrKind (nbrs E v) with
    | .one p => some p
    | _ => none

theorem twinFree_of_check {n : ℕ} {E : List (ℕ × ℕ)} {side : Fin n → Bool}
    (h4 : NoC4 (edgeGraph n E))
    (hbnd : ∀ e ∈ E, e.1 ≠ e.2 ∧ e.1 < n ∧ e.2 < n)
    (hno0 : ∀ v ∈ List.range n, nbrKind (nbrs E v) ≠ .zero)
    (hnodup : (leafParents n E).Nodup) :
    TwinFree (edgeGraph n E) side := by
  have adj_of_mem : ∀ (x : Fin n) (w : ℕ), w ∈ nbrs E x →
      ∃ y : Fin n, (y : ℕ) = w ∧ (edgeGraph n E).Adj x y := by
    intro x w hw
    rcases mem_nbrs.mp hw with h | h
    · have hb := hbnd _ h
      exact ⟨⟨w, hb.2.2⟩, rfl, fun e => hb.1 (congrArg Fin.val e), Or.inl h⟩
    · have hb := hbnd _ h
      exact ⟨⟨w, hb.2.1⟩, rfl, fun e => hb.1 (congrArg Fin.val e).symm, Or.inr h⟩
  intro x y _ hxy
  by_contra hne
  have not_many : ∀ (u v : Fin n), u ≠ v → (edgeGraph n E).neighborSet u = (edgeGraph n E).neighborSet v →
      nbrKind (nbrs E u) ≠ .many := by
    intro u v huv heq hm
    obtain ⟨a, b, ha, hb, hab⟩ := nbrKind_many hm
    obtain ⟨a', rfl, hua⟩ := adj_of_mem u a ha
    obtain ⟨b', rfl, hub⟩ := adj_of_mem u b hb
    have hva : (edgeGraph n E).Adj v a' := by
      change a' ∈ (edgeGraph n E).neighborSet v
      rw [← heq]
      exact hua
    have hvb : (edgeGraph n E).Adj v b' := by
      change b' ∈ (edgeGraph n E).neighborSet v
      rw [← heq]
      exact hub
    exact h4 u a' v b' hua hva.symm hvb hub.symm huv (fun e => hab (congrArg Fin.val e))
  have hx0 := hno0 x (List.mem_range.mpr x.2)
  have hy0 := hno0 y (List.mem_range.mpr y.2)
  have hxm := not_many x y hne hxy
  have hym := not_many y x (Ne.symm hne) hxy.symm
  cases hkx : nbrKind (nbrs E x) with
  | zero => exact hx0 hkx
  | many => exact hxm hkx
  | one px =>
    cases hky : nbrKind (nbrs E y) with
    | zero => exact hy0 hky
    | many => exact hym hky
    | one py =>
      obtain ⟨hpx, -⟩ := nbrKind_one hkx
      obtain ⟨-, hpy_uniq⟩ := nbrKind_one hky
      obtain ⟨p', rfl, hxp⟩ := adj_of_mem x px hpx
      have hyp : (edgeGraph n E).Adj y p' := by
        change p' ∈ (edgeGraph n E).neighborSet y
        rw [← hxy]
        exact hxp
      have hp_mem : (p' : ℕ) ∈ nbrs E y := mem_nbrs.mpr hyp.2
      have hpeq : (p' : ℕ) = py := hpy_uniq _ hp_mem
      have heq_val : (x : ℕ) = y :=
        filterMap_nodup_inj (p := (p' : ℕ)) List.nodup_range hnodup
          (List.mem_range.mpr x.2) (List.mem_range.mpr y.2)
          (by simp [hkx]) (by simp [hky, hpeq])
      exact hne (Fin.ext heq_val)

theorem not_readLe_three_of_empty {T : RTree} {side : Fin (T.n + 1) → Bool}
    (hb : IsBip T.graph side) (ht : TwinFree T.graph side) (hempty : T.states = ∅) :
    ¬ReadLe T.graph side 3 := by
  intro hread
  obtain ⟨c, hc⟩ := thm1_nec_aux T.graph side hb ht (c4Free_of_noC4 (noC4_rtree T)) hread
  obtain ⟨s, hs⟩ := RS_exists ((good_iff T.graph c).mp hc) 0
  have hmem : s ∈ T.states := (states_spec_aux T s).mpr ⟨c, hc, (rs_iff T.graph c 0 s).mpr hs⟩
  rw [hempty] at hmem
  exact Finset.notMem_empty s hmem

/-! ### General length-2 obstruction (`not_readLe_two_of_star3`) -/

theorem overlaps_reverse {x y : List ℕ} : Overlaps x y ↔ Overlaps y.reverse x.reverse := by
  have fwd : ∀ {a b : List ℕ}, Overlaps a b → Overlaps b.reverse a.reverse := by
    rintro a b ⟨z, hz, ⟨s, hs⟩, ⟨t, ht⟩⟩
    refine ⟨z.reverse, fun e => hz (by simpa using e), ⟨t.reverse, ?_⟩, ⟨s.reverse, ?_⟩⟩
    · rw [← List.reverse_append, ht]
    · rw [← List.reverse_append, hs]
  exact ⟨fwd, fun h => by simpa using fwd h⟩

theorem isBip_flip {G : SimpleGraph V} {side : V → Bool} (hb : IsBip G side) :
    IsBip G (fun v => !side v) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro v h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2
    exact Bool.false_ne_true h2
  · intro u v huv
    have hne := side_ne hb huv
    simp only [Set.mem_ofPred_eq]
    cases hu : side u <;> cases hv : side v <;> simp_all

theorem twinFree_flip {G : SimpleGraph V} {side : V → Bool} (ht : TwinFree G side) :
    TwinFree G (fun v => !side v) := by
  intro x y hxy hnbr
  exact ht x y (by cases hx : side x <;> cases hy : side y <;> simp_all) hnbr

theorem readLe_flip {G : SimpleGraph V} {side : V → Bool} {k : ℕ} (hr : ReadLe G side k) :
    ReadLe G (fun v => !side v) k := by
  obtain ⟨ℓ, hℓ, hlen⟩ := hr
  refine ⟨fun v => (ℓ v).reverse, ?_, fun x => by simpa using hlen x⟩
  intro u v hu hv
  have hu' : side u = true := by cases h : side u <;> simp_all
  have hv' : side v = false := by cases h : side v <;> simp_all
  rw [G.adj_comm, hℓ v u hv' hu', overlaps_reverse]

theorem len_le_two_cases {l : List ℕ} (h : l.length ≤ 2) :
    l = [] ∨ (∃ a, l = [a]) ∨ (∃ a b, l = [a, b]) := by
  match l, h with
  | [], _ => exact Or.inl rfl
  | [a], _ => exact Or.inr (Or.inl ⟨a, rfl⟩)
  | [a, b], _ => exact Or.inr (Or.inr ⟨a, b, rfl⟩)
  | _ :: _ :: _ :: _, h => simp at h

theorem overlaps_nil_left {y : List ℕ} : ¬Overlaps [] y := by
  rintro ⟨z, hz, ⟨s, hs⟩, -⟩
  cases z
  · exact hz rfl
  · cases s <;> simp at hs

theorem overlaps_single_left {a : ℕ} {y : List ℕ} (h : Overlaps [a] y) :
    ∃ t, y = a :: t := by
  obtain ⟨z, hz, ⟨s, hs⟩, ⟨t, ht⟩⟩ := h
  cases s with
  | nil =>
    simp only [List.nil_append] at hs
    subst hs
    exact ⟨t, ht.symm⟩
  | cons x s' =>
    cases s' <;> cases z <;> simp_all

theorem overlaps_pair_left {a b : ℕ} {y : List ℕ} (hy : y.length ≤ 2) (h : Overlaps [a, b] y) :
    y = [a, b] ∨ ∃ t, y = b :: t := by
  obtain ⟨z, hz, ⟨s, hs⟩, ⟨t, ht⟩⟩ := h
  cases s with
  | nil =>
    simp only [List.nil_append] at hs
    subst hs
    cases t with
    | nil => exact Or.inl (by simpa using ht.symm)
    | cons _ _ =>
      rw [← ht] at hy
      simp at hy
  | cons x s' =>
    cases s' with
    | nil =>
      simp only [List.singleton_append, List.cons.injEq] at hs
      obtain ⟨-, rfl⟩ := hs
      exact Or.inr ⟨t, ht.symm⟩
    | cons _ s'' =>
      cases z with
      | nil => exact absurd rfl hz
      | cons _ _ =>
        have := congrArg List.length hs
        simp at this

theorem overlaps_of_end_start {s t : List ℕ} {b : ℕ} : Overlaps (s ++ [b]) (b :: t) :=
  ⟨[b], by simp, ⟨s, rfl⟩, ⟨t, rfl⟩⟩

theorem eq_of_overlaps_start {x y : List ℕ} {b : ℕ} (hx : x.length ≤ 2) (hy : y.length ≤ 2)
    (hyb : ∃ t, y = b :: t) (hov : Overlaps x y) (hnoend : ¬∃ s, x = s ++ [b]) :
    x = y := by
  obtain ⟨t, rfl⟩ := hyb
  obtain ⟨z, hz, ⟨s, hs⟩, ⟨u, hu⟩⟩ := hov
  cases t with
  | nil =>
    cases z with
    | nil => exact absurd rfl hz
    | cons z0 z' =>
      cases z' with
      | nil =>
        simp only [List.singleton_append, List.cons.injEq] at hu
        obtain ⟨rfl, -⟩ := hu
        exact absurd ⟨s, hs.symm⟩ hnoend
      | cons _ _ =>
        have := congrArg List.length hu
        simp at this
  | cons d t' =>
    cases t' with
    | nil =>
      cases z with
      | nil => exact absurd rfl hz
      | cons z0 z' =>
        cases z' with
        | nil =>
          simp only [List.singleton_append, List.cons.injEq] at hu
          obtain ⟨rfl, -⟩ := hu
          exact absurd ⟨s, hs.symm⟩ hnoend
        | cons z1 z'' =>
          cases z'' with
          | nil =>
            simp only [List.cons_append, List.nil_append, List.cons.injEq] at hu
            obtain ⟨rfl, rfl, -⟩ := hu
            cases s with
            | nil => simpa using hs.symm
            | cons _ _ =>
              rw [← hs] at hx
              simp at hx
          | cons _ _ =>
            have := congrArg List.length hu
            simp at this
    | cons _ _ =>
      simp at hy

theorem not_readLe_two_of_star3_false {G : SimpleGraph V} {side : V → Bool}
    (hb : IsBip G side) (ht : TwinFree G side) (h4 : NoC4 G)
    {c w₁ w₂ w₃ u₁ v₁ u₂ v₂ : V} (hc_side : side c = false)
    (hw1 : G.Adj c w₁) (hw2 : G.Adj c w₂) (hw3 : G.Adj c w₃)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hu1 : G.Adj w₁ u₁) (hv1 : G.Adj w₁ v₁) (huv1 : u₁ ≠ v₁) (hu1c : u₁ ≠ c) (hv1c : v₁ ≠ c)
    (hu2 : G.Adj w₂ u₂) (hv2 : G.Adj w₂ v₂) (huv2 : u₂ ≠ v₂) (hu2c : u₂ ≠ c) (hv2c : v₂ ≠ c) :
    ¬ReadLe G side 2 := by
  rintro ⟨ℓ, hℓ, hlen⟩
  have side_of_adj_false : ∀ {x y}, side x = false → G.Adj x y → side y = true := fun hx h => by
    have hne := side_ne hb h
    rw [hx] at hne
    exact bool_ne hne
  have side_of_adj_true : ∀ {x y}, side x = true → G.Adj x y → side y = false := fun hx h => by
    have hne := side_ne hb h
    rw [hx] at hne
    exact bool_ne hne
  have label_inj : ∀ {x y}, side x = side y → ℓ x = ℓ y → x = y := by
    intro x y hsxy hxy
    refine ht x y hsxy (Set.ext fun z => ?_)
    simp only [SimpleGraph.mem_neighborSet]
    cases hx : side x
    · have hy : side y = false := hsxy.symm.trans hx
      cases hz : side z
      · exact ⟨fun h => absurd (hx.trans hz.symm) (side_ne hb h),
          fun h => absurd (hy.trans hz.symm) (side_ne hb h)⟩
      · rw [hℓ x z hx hz, hℓ y z hy hz, hxy]
    · have hy : side y = true := hsxy.symm.trans hx
      cases hz : side z
      · rw [G.adj_comm, G.adj_comm y z, hℓ z x hz hx, hℓ z y hz hy, hxy]
      · exact ⟨fun h => absurd (hx.trans hz.symm) (side_ne hb h),
          fun h => absurd (hy.trans hz.symm) (side_ne hb h)⟩
  have sw1 := side_of_adj_false hc_side hw1
  have sw2 := side_of_adj_false hc_side hw2
  have sw3 := side_of_adj_false hc_side hw3
  have kill : ∀ {b : ℕ} {w w' u v : V},
      G.Adj c w → G.Adj c w' → w ≠ w' →
      side w = true → side w' = true →
      (∃ t, ℓ w = b :: t) → (∃ t, ℓ w' = b :: t) →
      G.Adj w u → G.Adj w v → u ≠ v → u ≠ c → v ≠ c → False := by
    intro b w w' u v hcw hcw' hww' hsw hsw' hwb hw'b hwu hwv huv huc hvc
    have no_end : ∀ {x : V}, side x = false → x ≠ c → ¬∃ s, ℓ x = s ++ [b] := by
      rintro x hsx hxc ⟨s, hx⟩
      obtain ⟨t, ht'⟩ := hwb
      obtain ⟨t', ht''⟩ := hw'b
      have hxw : G.Adj x w := (hℓ x w hsx hsw).mpr (by rw [hx, ht']; exact overlaps_of_end_start)
      have hxw' : G.Adj x w' := (hℓ x w' hsx hsw').mpr (by rw [hx, ht'']; exact overlaps_of_end_start)
      exact h4 c w x w' hcw hxw.symm hxw' hcw'.symm hxc.symm hww'
    have hsu := side_of_adj_true hsw hwu
    have hsv := side_of_adj_true hsw hwv
    have hequ : ℓ u = ℓ w := eq_of_overlaps_start (hlen u) (hlen w) hwb
      ((hℓ u w hsu hsw).mp hwu.symm) (no_end hsu huc)
    have heqv : ℓ v = ℓ w := eq_of_overlaps_start (hlen v) (hlen w) hwb
      ((hℓ v w hsv hsw).mp hwv.symm) (no_end hsv hvc)
    exact huv (label_inj (hsu.trans hsv.symm) (hequ.trans heqv.symm))
  rcases len_le_two_cases (hlen c) with hc0 | ⟨a, hc1⟩ | ⟨a, b, hc2⟩
  · have := (hℓ c w₁ hc_side sw1).mp hw1
    rw [hc0] at this
    exact overlaps_nil_left this
  · have h1 := overlaps_single_left (hc1 ▸ (hℓ c w₁ hc_side sw1).mp hw1)
    have h2 := overlaps_single_left (hc1 ▸ (hℓ c w₂ hc_side sw2).mp hw2)
    exact kill hw1 hw2 h12 sw1 sw2 h1 h2 hu1 hv1 huv1 hu1c hv1c
  · have h1 := overlaps_pair_left (hlen w₁) (hc2 ▸ (hℓ c w₁ hc_side sw1).mp hw1)
    have h2 := overlaps_pair_left (hlen w₂) (hc2 ▸ (hℓ c w₂ hc_side sw2).mp hw2)
    have h3 := overlaps_pair_left (hlen w₃) (hc2 ▸ (hℓ c w₃ hc_side sw3).mp hw3)
    rcases h1 with h1e | h1b
    · rcases h2 with h2e | h2b
      · exact h12 (label_inj (sw1.trans sw2.symm) (h1e.trans h2e.symm))
      · rcases h3 with h3e | h3b
        · exact h13 (label_inj (sw1.trans sw3.symm) (h1e.trans h3e.symm))
        · exact kill hw2 hw3 h23 sw2 sw3 h2b h3b hu2 hv2 huv2 hu2c hv2c
    · rcases h2 with h2e | h2b
      · rcases h3 with h3e | h3b
        · exact h23 (label_inj (sw2.trans sw3.symm) (h2e.trans h3e.symm))
        · exact kill hw1 hw3 h13 sw1 sw3 h1b h3b hu1 hv1 huv1 hu1c hv1c
      · exact kill hw1 hw2 h12 sw1 sw2 h1b h2b hu1 hv1 huv1 hu1c hv1c

/-- General length-2 obstruction: in a twin-free `C₄`-free bipartite graph, a vertex `c` with
three pairwise distinct neighbours `w₁, w₂, w₃` where `w₁` and `w₂` each have two distinct
neighbours other than `c` prevents any overlap labeling of length at most 2. -/
theorem not_readLe_two_of_star3 {G : SimpleGraph V} {side : V → Bool}
    (hb : IsBip G side) (ht : TwinFree G side) (h4 : NoC4 G)
    {c w₁ w₂ w₃ u₁ v₁ u₂ v₂ : V}
    (hw1 : G.Adj c w₁) (hw2 : G.Adj c w₂) (hw3 : G.Adj c w₃)
    (h12 : w₁ ≠ w₂) (h13 : w₁ ≠ w₃) (h23 : w₂ ≠ w₃)
    (hu1 : G.Adj w₁ u₁) (hv1 : G.Adj w₁ v₁) (huv1 : u₁ ≠ v₁) (hu1c : u₁ ≠ c) (hv1c : v₁ ≠ c)
    (hu2 : G.Adj w₂ u₂) (hv2 : G.Adj w₂ v₂) (huv2 : u₂ ≠ v₂) (hu2c : u₂ ≠ c) (hv2c : v₂ ≠ c) :
    ¬ReadLe G side 2 := by
  cases hsc : side c
  · exact not_readLe_two_of_star3_false hb ht h4 hsc hw1 hw2 hw3 h12 h13 h23
      hu1 hv1 huv1 hu1c hv1c hu2 hv2 huv2 hu2c hv2c
  · intro hr
    exact not_readLe_two_of_star3_false (isBip_flip hb) (twinFree_flip ht) h4
      (by simp [hsc]) hw1 hw2 hw3 h12 h13 h23
      hu1 hv1 huv1 hu1c hv1c hu2 hv2 huv2 hu2c hv2c (readLe_flip hr)

/-! ### Concrete checks for `D`, `T₆₁` and `T₃₂` -/

theorem tD_twinFree (side : Fin (tD.n + 1) → Bool) : TwinFree tD.graph side :=
  twinFree_of_check (noC4_rtree tD) (by decide) (by decide) (by decide)

theorem T32_twinFree (side : Fin (T32.n + 1) → Bool) : TwinFree T32.graph side :=
  twinFree_of_check (noC4_rtree T32) (by decide) (by decide) (by decide)

theorem T61_twinFree (side : Fin (T61.n + 1) → Bool) : TwinFree T61.graph side :=
  twinFree_of_check (noC4_rtree T61) (by decide) (by decide) (by decide)

end CFH

open CFH in
/-- `D` (20 vertices, twin-free) has readability at least 3. -/
theorem treeD_not_readLe_two_aux (side : Fin (tD.n + 1) → Bool) (hb : IsBip tD.graph side) :
    ¬ReadLe tD.graph side 2 :=
  not_readLe_two_of_star3 hb (tD_twinFree side) (noC4_rtree tD)
    (c := ⟨4, by decide⟩) (w₁ := ⟨0, by decide⟩) (w₂ := ⟨6, by decide⟩) (w₃ := ⟨10, by decide⟩)
    (u₁ := ⟨1, by decide⟩) (v₁ := ⟨2, by decide⟩) (u₂ := ⟨7, by decide⟩) (v₂ := ⟨8, by decide⟩)
    (by rw [graph_adj]; decide) (by rw [graph_adj]; decide) (by rw [graph_adj]; decide)
    (by decide) (by decide) (by decide)
    (by rw [graph_adj]; decide) (by rw [graph_adj]; decide) (by decide) (by decide) (by decide)
    (by rw [graph_adj]; decide) (by rw [graph_adj]; decide) (by decide) (by decide) (by decide)

open CFH in
/-- `T₆₁` has readability at least 4. -/
theorem T61_not_readLe_three_aux (side : Fin (T61.n + 1) → Bool) (hb : IsBip T61.graph side) :
    ¬ReadLe T61.graph side 3 :=
  not_readLe_three_of_empty hb (T61_twinFree side) states_T61_aux

open CFH in
/-- `T₃₂` has readability at least 4. -/
theorem T32_not_readLe_three_aux (side : Fin (T32.n + 1) → Bool) (hb : IsBip T32.graph side) :
    ¬ReadLe T32.graph side 3 :=
  not_readLe_three_of_empty hb (T32_twinFree side) states_T32_aux

end ReadabilityThreeBipartiteNpComplete
