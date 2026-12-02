/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.StatesGlue

set_option autoImplicit false

/-! Exactness of the automaton (`states_spec`) and root-state heritability (`states_attached`).
Induction on the tree: `lift t` is the copy of `t` on the vertices `1, …, n` (by `Fin.succ`)
glued at `1` to the edge `0 - 1`; `merge a b` is the copy of `a` on `0, …, a.n` (by `ia`) glued
at `0` to the copy of `b` on `0` and `a.n + 1, …` (by `ib`). The gluing lemmas of `StatesGlue`
do the rest. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete

namespace CFH

/-! ### Edge lists of rooted trees -/

theorem graph_adj (T : RTree) {v w : Fin (T.n + 1)} :
    T.graph.Adj v w ↔ v ≠ w ∧ (((v : ℕ), (w : ℕ)) ∈ T.edges ∨ ((w : ℕ), (v : ℕ)) ∈ T.edges) :=
  Iff.rfl

theorem edges_bound : ∀ (T : RTree), ∀ e ∈ T.edges, e.1 ≤ T.n ∧ e.2 ≤ T.n
  | .leaf => by simp [RTree.edges]
  | .lift t => by
    intro e he
    simp only [RTree.edges, List.mem_cons, List.mem_map] at he
    rcases he with rfl | ⟨e', he', rfl⟩
    · dsimp only [RTree.n]
      omega
    · have := edges_bound t e' he'
      dsimp only [RTree.n]
      omega
  | .merge a b => by
    intro e he
    simp only [RTree.edges, List.mem_append, List.mem_map] at he
    rcases he with he | ⟨e', he', rfl⟩
    · have := edges_bound a e he
      dsimp only [RTree.n]
      omega
    · have := edges_bound b e' he'
      dsimp only [RTree.n]
      split_ifs <;> omega

/-! ### `lift` -/

theorem lift_mem {t : RTree} {x y : ℕ} :
    (x, y) ∈ (RTree.lift t).edges ↔
      (x = 0 ∧ y = 1) ∨ ∃ x' y', (x', y') ∈ t.edges ∧ x = x' + 1 ∧ y = y' + 1 := by
  simp only [RTree.edges, List.mem_cons, List.mem_map, Prod.mk.injEq]
  constructor
  · rintro (h | ⟨e, he, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e.1, e.2, he, h1.symm, h2.symm⟩
  · rintro (h | ⟨x', y', h, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(x', y'), h, rfl, rfl⟩

/-- The copy of `t` in `lift t`. -/
def sc (t : RTree) (i : Fin (t.n + 1)) : Fin ((RTree.lift t).n + 1) :=
  ⟨i + 1, by have := i.2; dsimp only [RTree.n]; omega⟩

theorem val_sc (t : RTree) (i : Fin (t.n + 1)) : (sc t i : ℕ) = i + 1 := rfl

theorem sc_injective (t : RTree) : Function.Injective (sc t) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; rw [val_sc, val_sc] at this; omega)

theorem sc_ne_zero (t : RTree) (i : Fin (t.n + 1)) : sc t i ≠ 0 := by
  intro h
  have := congrArg Fin.val h
  rw [val_sc, Fin.val_zero] at this
  omega

theorem mem_range_sc (t : RTree) {v : Fin ((RTree.lift t).n + 1)} :
    v ∈ Set.range (sc t) ↔ v ≠ 0 := by
  constructor
  · rintro ⟨i, rfl⟩
    exact sc_ne_zero t i
  · intro h
    have hv := v.2
    dsimp only [RTree.n] at hv
    have h0 : (v : ℕ) ≠ 0 := fun e => h (Fin.ext (by rw [e, Fin.val_zero]))
    exact ⟨⟨v - 1, by omega⟩, Fin.ext (by rw [val_sc]; dsimp only; omega)⟩

theorem lift_adj_sc (t : RTree) (i j : Fin (t.n + 1)) :
    (RTree.lift t).graph.Adj (sc t i) (sc t j) ↔ t.graph.Adj i j := by
  rw [graph_adj, graph_adj, val_sc, val_sc, lift_mem, lift_mem, Ne, Ne,
    (sc_injective t).eq_iff]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases h with (⟨h, -⟩ | ⟨x', y', h, hx, hy⟩) | (⟨h, -⟩ | ⟨x', y', h, hx, hy⟩)
    · omega
    · have e1 : (i : ℕ) = x' := by omega
      have e2 : (j : ℕ) = y' := by omega
      rw [e1, e2]
      exact Or.inl h
    · omega
    · have e1 : (j : ℕ) = x' := by omega
      have e2 : (i : ℕ) = y' := by omega
      rw [e1, e2]
      exact Or.inr h
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases h with h | h
    · exact Or.inl (Or.inr ⟨i, j, h, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨j, i, h, rfl, rfl⟩)

theorem lift_adj_zero (t : RTree) (w : Fin ((RTree.lift t).n + 1)) :
    (RTree.lift t).graph.Adj 0 w ↔ w = sc t 0 := by
  rw [graph_adj, lift_mem, lift_mem, Fin.val_zero]
  constructor
  · rintro ⟨-, (⟨-, h⟩ | ⟨x', y', -, h, -⟩) | (⟨-, h⟩ | ⟨x', y', -, -, h⟩)⟩
    · exact Fin.ext (by rw [h, val_sc, Fin.val_zero])
    · omega
    · omega
    · omega
  · rintro rfl
    exact ⟨(sc_ne_zero t 0).symm, Or.inl (Or.inl ⟨rfl, by rw [val_sc, Fin.val_zero]⟩)⟩

theorem split_lift (t : RTree) (c : Sym2 (Fin ((RTree.lift t).n + 1)) → Fin 3) :
    Split (colourClass (RTree.lift t).graph c) (Set.range (sc t)) {0, sc t 0} (sc t 0) := by
  refine ⟨⟨0, rfl⟩, Or.inr rfl, fun v hA hB => ?_, fun i x y h => ?_⟩
  · rw [mem_range_sc] at hA
    rcases hB with h | h
    · exact absurd h hA
    · exact h
  · have hG := adj_of_class h
    by_cases hx : x = 0
    · subst hx
      rw [lift_adj_zero] at hG
      exact Or.inr ⟨Or.inl rfl, Or.inr hG⟩
    by_cases hy : y = 0
    · subst hy
      rw [(RTree.lift t).graph.adj_comm, lift_adj_zero] at hG
      exact Or.inr ⟨Or.inr hG, Or.inl rfl⟩
    exact Or.inl ⟨(mem_range_sc t).mpr hx, (mem_range_sc t).mpr hy⟩

theorem lift_build (t : RTree) {u x : RootState} (d : Sym2 (Fin (t.n + 1)) → Fin 3)
    (hgd : Good3 (colourClass t.graph d)) (hrd : RS (colourClass t.graph d) 0 u) (k : Fin 3)
    (hx : mergeState u (edgeSt k) = some x) :
    ∃ c, Good3 (colourClass (RTree.lift t).graph c) ∧
      RS (colourClass (RTree.lift t).graph c) 0 (liftComp k u) := by
  classical
  let π : Fin ((RTree.lift t).n + 1) → Fin (t.n + 1) := fun v =>
    ⟨v - 1, by have := v.2; dsimp only [RTree.n] at this; omega⟩
  have hπ : ∀ i, π (sc t i) = i := fun i => Fin.ext (by simp only [π, val_sc]; omega)
  let c : Sym2 (Fin ((RTree.lift t).n + 1)) → Fin 3 := fun e =>
    if e = s(0, sc t 0) then k else d (e.map π)
  have hck : c s(0, sc t 0) = k := by simp [c]
  have hd : ∀ x y, t.graph.Adj x y → d s(x, y) = c s(sc t x, sc t y) := by
    intro x y _
    have hne : s(sc t x, sc t y) ≠ s(0, sc t 0) := by
      intro h
      have h0 : (0 : Fin ((RTree.lift t).n + 1)) ∈ s(sc t x, sc t y) := by
        rw [h]
        exact Sym2.mem_mk_left _ _
      rcases Sym2.mem_iff.mp h0 with h' | h'
      · exact sc_ne_zero t _ h'.symm
      · exact sc_ne_zero t _ h'.symm
    simp only [c, hne, ite_false, Sym2.map_mk, hπ]
  have hs := split_lift t c
  have hcopy : ∀ i, IsCopy (sc t) (colourClass t.graph d i)
      (restr (colourClass (RTree.lift t).graph c i) (Set.range (sc t))) :=
    copy_colour (sc_injective t) (fun x y => (lift_adj_sc t x y).symm) d c hd
  have hgA := (good_copy hcopy).mp hgd
  have huA := (RS_copy hcopy 0 u).mp hrd
  have hne : (0 : Fin ((RTree.lift t).n + 1)) ≠ sc t 0 := (sc_ne_zero t 0).symm
  have hadj : (RTree.lift t).graph.Adj 0 (sc t 0) := (lift_adj_zero t _).mpr rfl
  have hrB := RS_edge (c := c) hne hadj
  rw [hck] at hrB
  refine ⟨c, hs.good_merge hgA (good_edge hne hadj) huA hrB hx, ?_⟩
  have hr := RS_lift hs hne hadj huA
  rw [hck] at hr
  exact hr

theorem lift_read (t : RTree)
    (ih : ∀ s, s ∈ t.states ↔ ∃ c, Good3 (colourClass t.graph c) ∧ RS (colourClass t.graph c) 0 s)
    {s : RootState} (c : Sym2 (Fin ((RTree.lift t).n + 1)) → Fin 3)
    (hg : Good3 (colourClass (RTree.lift t).graph c))
    (hs : RS (colourClass (RTree.lift t).graph c) 0 s) :
    ∃ u ∈ t.states, s ∈ liftStates u := by
  have sp := split_lift t c
  have hgA := good_restr hg (Set.range (sc t))
  obtain ⟨u, huA⟩ := RS_exists hgA (sc t 0)
  have hcopy : ∀ i, IsCopy (sc t) (colourClass t.graph (fun e => c (e.map (sc t))) i)
      (restr (colourClass (RTree.lift t).graph c i) (Set.range (sc t))) :=
    copy_colour (sc_injective t) (fun x y => (lift_adj_sc t x y).symm) _ c (fun x y _ => rfl)
  have hu : u ∈ t.states :=
    (ih u).mpr ⟨_, (good_copy hcopy).mpr hgA, (RS_copy hcopy 0 u).mpr huA⟩
  have hne : (0 : Fin ((RTree.lift t).n + 1)) ≠ sc t 0 := (sc_ne_zero t 0).symm
  have hadj : (RTree.lift t).graph.Adj 0 (sc t 0) := (lift_adj_zero t _).mpr rfl
  obtain ⟨x, hx, -⟩ := sp.merge_of_good hg huA (RS_edge hne hadj)
  have hmem := liftStates_of _ u (Option.isSome_iff_exists.mpr ⟨x, hx⟩)
  rw [RS_unique hs (RS_lift sp hne hadj huA)]
  exact ⟨u, hu, hmem⟩

/-! ### `merge` -/

/-- The shift of the non-root vertices of `b` in `merge a b`. -/
def gsh (m x : ℕ) : ℕ :=
  if x = 0 then 0 else x + m

theorem gsh_le {m x : ℕ} : gsh m x ≤ m ↔ x = 0 := by
  unfold gsh
  split_ifs <;> omega

theorem gsh_inj {m x y : ℕ} : gsh m x = gsh m y ↔ x = y := by
  unfold gsh
  split_ifs <;> omega

theorem merge_mem {a b : RTree} {x y : ℕ} :
    (x, y) ∈ (RTree.merge a b).edges ↔
      (x, y) ∈ a.edges ∨ ∃ x' y', (x', y') ∈ b.edges ∧ x = gsh a.n x' ∧ y = gsh a.n y' := by
  simp only [RTree.edges, List.mem_append, List.mem_map, Prod.mk.injEq, gsh]
  constructor
  · rintro (h | ⟨e, he, h1, h2⟩)
    · exact Or.inl h
    · exact Or.inr ⟨e.1, e.2, he, h1.symm, h2.symm⟩
  · rintro (h | ⟨x', y', h, rfl, rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨(x', y'), h, rfl, rfl⟩

/-- The copy of `a` in `merge a b`. -/
def ia (a b : RTree) (i : Fin (a.n + 1)) : Fin ((RTree.merge a b).n + 1) :=
  ⟨i, by have := i.2; dsimp only [RTree.n]; omega⟩

/-- The copy of `b` in `merge a b`. -/
def ib (a b : RTree) (j : Fin (b.n + 1)) : Fin ((RTree.merge a b).n + 1) :=
  ⟨gsh a.n j, by have := j.2; dsimp only [RTree.n]; unfold gsh; split <;> omega⟩

section Merge

variable (a b : RTree)

theorem val_ia (i : Fin (a.n + 1)) : (ia a b i : ℕ) = i := rfl

theorem val_ib (j : Fin (b.n + 1)) : (ib a b j : ℕ) = gsh a.n j := rfl

theorem ia_injective : Function.Injective (ia a b) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; rwa [val_ia, val_ia] at this)

theorem ib_injective : Function.Injective (ib a b) := fun i j h =>
  Fin.ext (by have := congrArg Fin.val h; rwa [val_ib, val_ib, gsh_inj] at this)

theorem ia_zero : ia a b 0 = 0 := Fin.ext rfl

theorem ib_zero : ib a b 0 = 0 := Fin.ext (by simp [val_ib, gsh])

theorem mem_range_ia {v : Fin ((RTree.merge a b).n + 1)} :
    v ∈ Set.range (ia a b) ↔ (v : ℕ) ≤ a.n := by
  constructor
  · rintro ⟨i, rfl⟩
    have := i.2
    rw [val_ia]
    omega
  · intro h
    exact ⟨⟨v, by omega⟩, Fin.ext rfl⟩

theorem mem_range_ib {v : Fin ((RTree.merge a b).n + 1)} :
    v ∈ Set.range (ib a b) ↔ (v : ℕ) = 0 ∨ a.n < v := by
  constructor
  · rintro ⟨j, rfl⟩
    rw [val_ib]
    unfold gsh
    split_ifs <;> omega
  · intro h
    have hv := v.2
    dsimp only [RTree.n] at hv
    by_cases h0 : (v : ℕ) = 0
    · exact ⟨0, Fin.ext (by rw [val_ib, h0]; rfl)⟩
    · refine ⟨⟨v - a.n, by omega⟩, Fin.ext ?_⟩
      rw [val_ib]
      unfold gsh
      split_ifs <;> simp_all <;> omega

theorem merge_adj_ia (i j : Fin (a.n + 1)) :
    (RTree.merge a b).graph.Adj (ia a b i) (ia a b j) ↔ a.graph.Adj i j := by
  rw [graph_adj, graph_adj, val_ia, val_ia, merge_mem, merge_mem, Ne, Ne,
    (ia_injective a b).eq_iff]
  have hi := i.2
  have hj := j.2
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    have hne' : (i : ℕ) ≠ j := fun e => hne (Fin.ext e)
    rcases h with (h | ⟨x', y', -, hx, hy⟩) | (h | ⟨x', y', -, hx, hy⟩)
    · exact Or.inl h
    · have h1 := gsh_le.mp (hx ▸ (by omega : (i : ℕ) ≤ a.n))
      have h2 := gsh_le.mp (hy ▸ (by omega : (j : ℕ) ≤ a.n))
      simp only [h1, h2, gsh] at hx hy
      omega
    · exact Or.inr h
    · have h1 := gsh_le.mp (hx ▸ (by omega : (j : ℕ) ≤ a.n))
      have h2 := gsh_le.mp (hy ▸ (by omega : (i : ℕ) ≤ a.n))
      simp only [h1, h2, gsh] at hx hy
      omega
  · rintro ⟨hne, h⟩
    exact ⟨hne, h.imp Or.inl Or.inl⟩

theorem merge_adj_ib (i j : Fin (b.n + 1)) :
    (RTree.merge a b).graph.Adj (ib a b i) (ib a b j) ↔ b.graph.Adj i j := by
  rw [graph_adj, graph_adj, val_ib, val_ib, merge_mem, merge_mem, Ne, Ne,
    (ib_injective a b).eq_iff]
  constructor
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    have hne' : (i : ℕ) ≠ j := fun e => hne (Fin.ext e)
    rcases h with (h | ⟨x', y', h, hx, hy⟩) | (h | ⟨x', y', h, hx, hy⟩)
    · have hb := edges_bound a _ h
      exact absurd ((gsh_le.mp hb.1).trans (gsh_le.mp hb.2).symm) hne'
    · rw [gsh_inj] at hx hy
      rw [hx, hy]
      exact Or.inl h
    · have hb := edges_bound a _ h
      exact absurd ((gsh_le.mp hb.2).trans (gsh_le.mp hb.1).symm) hne'
    · rw [gsh_inj] at hx hy
      rw [hx, hy]
      exact Or.inr h
  · rintro ⟨hne, h⟩
    refine ⟨hne, ?_⟩
    rcases h with h | h
    · exact Or.inl (Or.inr ⟨i, j, h, rfl, rfl⟩)
    · exact Or.inr (Or.inr ⟨j, i, h, rfl, rfl⟩)

theorem split_merge (c : Sym2 (Fin ((RTree.merge a b).n + 1)) → Fin 3) :
    Split (colourClass (RTree.merge a b).graph c) (Set.range (ia a b)) (Set.range (ib a b))
      0 := by
  refine ⟨(mem_range_ia a b).mpr (by simp), (mem_range_ib a b).mpr (Or.inl (by simp)),
    fun v hA hB => ?_, fun i x y h => ?_⟩
  · rw [mem_range_ia] at hA
    rw [mem_range_ib] at hB
    exact Fin.ext (by simp only [Fin.val_zero]; omega)
  · have hG := adj_of_class h
    rw [graph_adj, merge_mem, merge_mem] at hG
    obtain ⟨-, (h' | ⟨x', y', -, hx, hy⟩) | (h' | ⟨x', y', -, hx, hy⟩)⟩ := hG
    · have := edges_bound a _ h'
      exact Or.inl ⟨(mem_range_ia a b).mpr this.1, (mem_range_ia a b).mpr this.2⟩
    · refine Or.inr ⟨(mem_range_ib a b).mpr ?_, (mem_range_ib a b).mpr ?_⟩ <;>
        [rw [hx]; rw [hy]] <;> unfold gsh <;> split_ifs <;> omega
    · have := edges_bound a _ h'
      exact Or.inl ⟨(mem_range_ia a b).mpr this.2, (mem_range_ia a b).mpr this.1⟩
    · refine Or.inr ⟨(mem_range_ib a b).mpr ?_, (mem_range_ib a b).mpr ?_⟩ <;>
        [rw [hy]; rw [hx]] <;> unfold gsh <;> split_ifs <;> omega

theorem merge_build {sa sb s : RootState} (da : Sym2 (Fin (a.n + 1)) → Fin 3)
    (db : Sym2 (Fin (b.n + 1)) → Fin 3)
    (hga : Good3 (colourClass a.graph da)) (hra : RS (colourClass a.graph da) 0 sa)
    (hgb : Good3 (colourClass b.graph db)) (hrb : RS (colourClass b.graph db) 0 sb)
    (hm : mergeState sa sb = some s) :
    ∃ c, Good3 (colourClass (RTree.merge a b).graph c) ∧
      RS (colourClass (RTree.merge a b).graph c) 0 s := by
  classical
  let πa : Fin ((RTree.merge a b).n + 1) → Fin (a.n + 1) := fun v =>
    ⟨min (v : ℕ) a.n, by omega⟩
  let πb : Fin ((RTree.merge a b).n + 1) → Fin (b.n + 1) := fun v =>
    ⟨if a.n < (v : ℕ) then v - a.n else 0, by
      have h := v.2
      dsimp only [RTree.n] at h
      split <;> omega⟩
  have hπa : ∀ i, πa (ia a b i) = i := fun i => by
    have := i.2
    exact Fin.ext (by simp only [πa, val_ia]; omega)
  have hπb : ∀ j, πb (ib a b j) = j := fun j => by
    apply Fin.ext
    simp only [πb, val_ib, gsh]
    split_ifs <;> omega
  let c : Sym2 (Fin ((RTree.merge a b).n + 1)) → Fin 3 := fun e =>
    if ∀ v ∈ e, v ∈ Set.range (ia a b) then da (e.map πa) else db (e.map πb)
  have hda : ∀ x y, a.graph.Adj x y → da s(x, y) = c s(ia a b x, ia a b y) := by
    intro x y _
    have hin : ∀ v ∈ s(ia a b x, ia a b y), v ∈ Set.range (ia a b) := by
      intro v hv
      rcases Sym2.mem_iff.mp hv with rfl | rfl
      · exact ⟨x, rfl⟩
      · exact ⟨y, rfl⟩
    dsimp only [c]
    rw [ite_eq_left hin, Sym2.map_mk, hπa, hπa]
  have hdb : ∀ x y, b.graph.Adj x y → db s(x, y) = c s(ib a b x, ib a b y) := by
    intro x y hxy
    have hout : ¬∀ v ∈ s(ib a b x, ib a b y), v ∈ Set.range (ia a b) := by
      intro h
      have hx := (mem_range_ia a b).mp (h _ (Sym2.mem_mk_left _ _))
      have hy := (mem_range_ia a b).mp (h _ (Sym2.mem_mk_right _ _))
      rw [val_ib, gsh_le] at hx hy
      exact b.graph.ne_of_adj hxy (Fin.ext (hx.trans hy.symm))
    dsimp only [c]
    rw [ite_eq_right hout, Sym2.map_mk, hπb, hπb]
  have hs := split_merge a b c
  have hca : ∀ i, IsCopy (ia a b) (colourClass a.graph da i)
      (restr (colourClass (RTree.merge a b).graph c i) (Set.range (ia a b))) :=
    copy_colour (ia_injective a b) (fun x y => (merge_adj_ia a b x y).symm) da c hda
  have hcb : ∀ i, IsCopy (ib a b) (colourClass b.graph db i)
      (restr (colourClass (RTree.merge a b).graph c i) (Set.range (ib a b))) :=
    copy_colour (ib_injective a b) (fun x y => (merge_adj_ib a b x y).symm) db c hdb
  have hrA := (RS_copy hca 0 sa).mp hra
  have hrB := (RS_copy hcb 0 sb).mp hrb
  rw [ia_zero] at hrA
  rw [ib_zero] at hrB
  exact ⟨c, hs.good_merge ((good_copy hca).mp hga) ((good_copy hcb).mp hgb) hrA hrB hm,
    hs.RS_merge hrA hrB hm⟩

theorem merge_read
    (iha : ∀ s, s ∈ a.states ↔ ∃ c, Good3 (colourClass a.graph c) ∧ RS (colourClass a.graph c) 0 s)
    (ihb : ∀ s, s ∈ b.states ↔ ∃ c, Good3 (colourClass b.graph c) ∧ RS (colourClass b.graph c) 0 s)
    {s : RootState} (c : Sym2 (Fin ((RTree.merge a b).n + 1)) → Fin 3)
    (hg : Good3 (colourClass (RTree.merge a b).graph c))
    (hs : RS (colourClass (RTree.merge a b).graph c) 0 s) :
    ∃ sa ∈ a.states, ∃ sb ∈ b.states, mergeState sa sb = some s := by
  have sp := split_merge a b c
  have hgA := good_restr hg (Set.range (ia a b))
  have hgB := good_restr hg (Set.range (ib a b))
  obtain ⟨sa, hrA⟩ := RS_exists hgA 0
  obtain ⟨sb, hrB⟩ := RS_exists hgB 0
  have hca : ∀ i, IsCopy (ia a b) (colourClass a.graph (fun e => c (e.map (ia a b))) i)
      (restr (colourClass (RTree.merge a b).graph c i) (Set.range (ia a b))) :=
    copy_colour (ia_injective a b) (fun x y => (merge_adj_ia a b x y).symm) _ c
      (fun x y _ => rfl)
  have hcb : ∀ i, IsCopy (ib a b) (colourClass b.graph (fun e => c (e.map (ib a b))) i)
      (restr (colourClass (RTree.merge a b).graph c i) (Set.range (ib a b))) :=
    copy_colour (ib_injective a b) (fun x y => (merge_adj_ib a b x y).symm) _ c
      (fun x y _ => rfl)
  have ha : sa ∈ a.states := (iha sa).mpr ⟨_, (good_copy hca).mpr hgA,
    (RS_copy hca 0 sa).mpr (by rw [ia_zero]; exact hrA)⟩
  have hb : sb ∈ b.states := (ihb sb).mpr ⟨_, (good_copy hcb).mpr hgB,
    (RS_copy hcb 0 sb).mpr (by rw [ib_zero]; exact hrB)⟩
  obtain ⟨x, hx, hrx⟩ := sp.merge_of_good hg hrA hrB
  rw [RS_unique hs hrx]
  exact ⟨sa, ha, sb, hb, hx⟩

end Merge

/-! ### Exactness -/

theorem leaf_no_adj (v w : Fin (RTree.leaf.n + 1)) : ¬RTree.leaf.graph.Adj v w := by
  intro h
  rw [graph_adj] at h
  simp [RTree.edges] at h

/-- `states_spec` in local form. -/
theorem spec_local (T : RTree) (s : RootState) :
    s ∈ T.states ↔ ∃ c, Good3 (colourClass T.graph c) ∧ RS (colourClass T.graph c) 0 s := by
  induction T generalizing s with
  | leaf =>
    have hno : ∀ (c : Sym2 (Fin (RTree.leaf.n + 1)) → Fin 3) (i : Fin 3) v w,
        ¬(colourClass RTree.leaf.graph c i).Adj v w :=
      fun c i v w h => leaf_no_adj v w (adj_of_class h)
    have zero_rs : ∀ c, RS (colourClass RTree.leaf.graph c) 0 (.zero, .zero, .zero) :=
      fun c => ⟨fun w h => hno c 0 0 w h, fun w h => hno c 1 0 w h, fun w h => hno c 2 0 w h⟩
    rw [show RTree.leaf.states = {(.zero, .zero, .zero)} from rfl, Finset.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨fun _ => 0, ⟨fun p q _ _ h => absurd h (hno _ 0 p q),
        fun p q _ _ h => absurd h (hno _ 1 p q), fun x y h => absurd h (hno _ 1 x y),
        fun x p q h => absurd h (hno _ 2 x p), fun u v h => absurd h (hno _ 2 u v)⟩,
        zero_rs _⟩
    · rintro ⟨c, -, hc⟩
      exact RS_unique hc (zero_rs c)
  | lift t ih =>
    rw [show (RTree.lift t).states = t.states.biUnion fun u => (liftStates u).toFinset from rfl,
      Finset.mem_biUnion]
    constructor
    · rintro ⟨u, hu, hsu⟩
      rw [List.mem_toFinset] at hsu
      obtain ⟨d, hgd, hrd⟩ := (ih u).mp hu
      obtain ⟨k, hk, rfl⟩ := liftStates_inv u (valid_of_good hgd hrd) s hsu
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.mp hk
      exact lift_build t d hgd hrd k hx
    · rintro ⟨c, hg, hs⟩
      obtain ⟨u, hu, hsu⟩ := lift_read t ih c hg hs
      exact ⟨u, hu, List.mem_toFinset.mpr hsu⟩
  | merge a b iha ihb =>
    rw [show (RTree.merge a b).states = (a.states ×ˢ b.states).biUnion
      (fun p => (mergeState p.1 p.2).toFinset) from rfl, Finset.mem_biUnion]
    constructor
    · rintro ⟨⟨sa, sb⟩, hp, hm⟩
      rw [Finset.mem_product] at hp
      rw [Option.mem_toFinset, Option.mem_def] at hm
      obtain ⟨da, hga, hra⟩ := (iha sa).mp hp.1
      obtain ⟨db, hgb, hrb⟩ := (ihb sb).mp hp.2
      exact merge_build a b da db hga hra hgb hrb hm
    · rintro ⟨c, hg, hs⟩
      obtain ⟨sa, ha, sb, hb, hm⟩ := merge_read a b iha ihb c hg hs
      exact ⟨(sa, sb), Finset.mem_product.mpr ⟨ha, hb⟩, by
        rw [Option.mem_toFinset, Option.mem_def]
        exact hm⟩

end CFH

open CFH in
/-- The automaton is exact. -/
theorem states_spec_aux (T : RTree) (s : RootState) :
    s ∈ T.states ↔ ∃ c, IsGoodPartition T.graph c ∧ HasRootState T.graph c 0 s := by
  rw [spec_local]
  exact exists_congr fun c => and_congr (good_iff _ c).symm (rs_iff _ c 0 s).symm

open CFH in
/-- Root-state heritability. -/
theorem states_attached_aux {V : Type*} (G : SimpleGraph V) (T : RTree) (φ : Fin (T.n + 1) → V)
    (hφ : IsAttached G T φ) (c : Sym2 V → Fin 3) (hc : IsGoodPartition G c) :
    ∃ s ∈ T.states, HasRootState T.graph (fun e => c (e.map φ)) 0 s := by
  have hcopy : ∀ i, IsCopy φ (colourClass T.graph (fun e => c (e.map φ)) i)
      (restr (colourClass G c i) (Set.range φ)) :=
    copy_colour hφ.injective hφ.adj_iff _ c (fun x y _ => rfl)
  have hgK := (good_copy hcopy).mpr (good_restr ((good_iff G c).mp hc) _)
  obtain ⟨s, hs⟩ := RS_exists hgK 0
  exact ⟨s, (spec_local T s).mpr ⟨_, hgK, hs⟩, (rs_iff _ _ _ _).mpr hs⟩

end ReadabilityThreeBipartiteNpComplete
