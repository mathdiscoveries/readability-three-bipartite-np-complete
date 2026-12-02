/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Gadget.Graph

set_option autoImplicit false

/-! Completeness half of `G(Φ)`: from a satisfying assignment `α` of `Φ`, construct an explicit
edge 3-colouring `gcol Φ k α` of `GG Φ k` (`k ≥ 1`) satisfying conditions (1)-(4)
(`GG_goodPartition_of_sat`). -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete.Red

open ReadabilityThreeBipartiteNpComplete SimpleGraph

/-! ### Star-forest criterion (local) -/

def StarAt {V : Type*} (H : SimpleGraph V) (x : V) : Prop :=
  ∀ w, H.Adj x w → ∀ w', H.Adj w w' → w' = x

theorem reach_starAt {V : Type*} {H : SimpleGraph V} {x : V} (hx : StarAt H x) {u : V}
    (hu : H.Reachable x u) : u = x ∨ H.Adj x u := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at hu
  induction hu with
  | refl => exact Or.inl rfl
  | tail _ hbc ih =>
    rcases ih with rfl | hxb
    · exact Or.inr hbc
    · exact Or.inl (hx _ hxb _ hbc)

def NoP4 {V : Type*} (H : SimpleGraph V) : Prop :=
  ∀ a b c d, H.Adj a b → H.Adj b c → H.Adj c d → a ≠ c → b ≠ d → False

theorem starAt_of_two {V : Type*} {H : SimpleGraph V} (h4 : NoP4 H) {x a b : V}
    (ha : H.Adj x a) (hb : H.Adj x b) (hab : a ≠ b) : StarAt H x := by
  intro w hw w' hw'
  by_contra hne
  by_cases haw : a = w
  · subst haw
    exact h4 b x a w' hb.symm hw hw' (Ne.symm hab) (Ne.symm hne)
  · exact h4 a x w w' ha.symm hw hw' haw (Ne.symm hne)

theorem exists_starAt {V : Type*} {H : SimpleGraph V} (h4 : NoP4 H) (r : V) :
    ∃ x, H.Reachable r x ∧ StarAt H x := by
  by_cases hr : StarAt H r
  · exact ⟨r, SimpleGraph.Reachable.refl r, hr⟩
  · simp only [StarAt, not_forall] at hr
    obtain ⟨w, hw, w', hw', hne⟩ := hr
    exact ⟨w, hw.reachable, starAt_of_two h4 hw.symm hw' (Ne.symm hne)⟩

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

theorem noP4_of_edge_leaf {V : Type*} {H : SimpleGraph V}
    (h : ∀ a b, H.Adj a b → (∀ c, H.Adj a c → c = b) ∨ (∀ c, H.Adj b c → c = a)) :
    NoP4 H := by
  intro a b c d hab hbc hcd hac hbd
  rcases h b c hbc with hb | hc
  · exact hac (hb a hab.symm)
  · exact hbd (hc d hcd).symm

/-! ### Explicit colourings of `G₅₃` in mode 1 and mode 0 -/

/-- Edge colours of `G₅₃` in mode 1 (root state `(0, 0, ML)`). -/
def modeOneCols : List (Fin 3) :=
  [2, 1, 1, 2, 0, 2, 0, 2, 1, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1, 2]

/-- Edge colours of `G₅₃` in mode 0 (root state `(L2, 0, 0)`). -/
def modeZeroCols : List (Fin 3) :=
  [0, 0, 0, 2, 2, 0, 0, 2, 1, 2, 1, 2, 0, 2, 1, 2, 0, 2, 1, 2]

def g53CE (m1 : Bool) : List ((ℕ × ℕ) × Fin 3) :=
  g53E.zip (if m1 then modeOneCols else modeZeroCols)

def g53Col (m1 : Bool) (a b : ℕ) : Fin 3 :=
  (((g53CE m1).find? fun p => p.1 == (a, b) || p.1 == (b, a)).map Prod.snd).getD 0

theorem g53Col_comm (m1 : Bool) (a b : ℕ) : g53Col m1 a b = g53Col m1 b a := by
  simp only [g53Col, Bool.or_comm]

def g53ColNb (m1 : Bool) (i : Fin 3) (o : ℕ) : List ℕ :=
  (g53Nb o).filter fun x => g53Col m1 o x == i

theorem mem_g53ColNb (m1 : Bool) (i : Fin 3) (o x : ℕ) :
    x ∈ g53ColNb m1 i o ↔ ((o, x) ∈ g53E ∨ (x, o) ∈ g53E) ∧ g53Col m1 o x = i := by
  simp [g53ColNb, mem_g53Nb]

theorem g53Col_e1_leaf :
    ∀ m1 : Bool, ∀ ab ∈ g53E, g53Col m1 ab.1 ab.2 = 0 →
      (g53ColNb m1 0 ab.1 = [ab.2] ∨ g53ColNb m1 0 ab.2 = [ab.1]) := by
  decide

theorem g53Col_e1_modeOne_ne_zero :
    ∀ ab ∈ g53E, g53Col true ab.1 ab.2 = 0 → ab.1 ≠ 0 ∧ ab.2 ≠ 0 := by
  decide

theorem g53Col_e2_leaf :
    ∀ m1 : Bool, ∀ ab ∈ g53E, g53Col m1 ab.1 ab.2 = 1 →
      ab.1 ≠ 0 ∧ ab.2 ≠ 0 ∧ (g53ColNb m1 1 ab.1 = [ab.2] ∨ g53ColNb m1 1 ab.2 = [ab.1]) := by
  decide

theorem g53Col_e2_rule :
    ∀ m1 : Bool, ∀ a ∈ List.range 21, ∀ b ∈ g53ColNb m1 1 a,
      2 ≤ (g53ColNb m1 1 b).length → g53ColNb m1 0 a = [] := by
  decide

theorem g53Col_e3_matching :
    ∀ m1 : Bool, ∀ a ∈ List.range 21, ∀ b ∈ g53ColNb m1 2 a, ∀ c ∈ g53ColNb m1 2 a, b = c := by
  decide

theorem g53Col_e3_cond4 :
    ∀ m1 : Bool, ∀ ab ∈ g53E, g53Col m1 ab.1 ab.2 = 2 →
      g53ColNb m1 1 ab.1 = [] ∨ g53ColNb m1 1 ab.2 = [] := by
  decide

theorem g53Col_zero_e1_modeOne : g53ColNb true 0 0 = [] := by decide
theorem g53Col_zero_e2 : ∀ m1 : Bool, g53ColNb m1 1 0 = [] := by decide
theorem g53Col_zero_e3_modeZero : g53ColNb false 2 0 = [] := by decide

theorem g53Col_e3_modeZero_ne_zero :
    ∀ ab ∈ g53E, g53Col false ab.1 ab.2 = 2 → ab.1 ≠ 0 ∧ ab.2 ≠ 0 := by
  decide

/-! ### The global colouring from an assignment `α` -/

/-- Whether literal `(vr Φ p, s)` is true under `α`. -/
def litTrue (Φ : CNF3) (α : ℕ → Bool) (p : ℕ) (s : Bool) : Bool :=
  α (vr Φ p) == s

/-- Mode of a `G₅₃`-node (`true` = mode 1 / FALSE, `false` = mode 0 / TRUE). -/
def nodeModeOne (Φ : CNF3) (α : ℕ → Bool) : NA → Bool
  | .tr p s _ _ => !litTrue Φ α p s
  | .wh p s _ i => if i % 2 = 0 then litTrue Φ α p s else !litTrue Φ α p s

/-- Whether literal `r` of clause `j` is true under `α`. -/
def clLitTrue (Φ : CNF3) (α : ℕ → Bool) (j r : ℕ) : Bool :=
  α (litAt Φ j r).1 == (litAt Φ j r).2

/-- Colour of clause edge `(.q j, .port j r)`: `0` if true, `1` for the first false literal,
`2` for any later false literal. -/
def clEdgeCol (Φ : CNF3) (α : ℕ → Bool) (j r : ℕ) : Fin 3 :=
  if clLitTrue Φ α j r then 0
  else if r = 0 ∨ (r = 1 ∧ clLitTrue Φ α j 0) ∨
      (r = 2 ∧ clLitTrue Φ α j 0 ∧ clLitTrue Φ α j 1) then 1
  else 2

/-- Oriented edge colouring on `VA`, matching `AE` directions. -/
def vaColDir (Φ : CNF3) (α : ℕ → Bool) : VA → VA → Option (Fin 3)
  | .q j, .port _ r => some (clEdgeCol Φ α j r)
  | .nd (.tr p true 0 0) 0, .f0 _ => some (if nodeModeOne Φ α (.tr p true 0 0) then 0 else 2)
  | .f0 _, .nd (.tr p false 0 0) 0 => some (if nodeModeOne Φ α (.tr p false 0 0) then 0 else 2)
  | .nd n a, .nd n' b => if n = n' ∧ a < b then some (g53Col (nodeModeOne Φ α n) a b) else none
  | .nd (.tr p s d x) 0, .z _ _ _ _ => some (if nodeModeOne Φ α (.tr p s d x) then 0 else 1)
  | .z p s d x, .f _ _ _ _ b =>
      some (if nodeModeOne Φ α (.tr p s d x) then (if b = 0 then 1 else 2) else 0)
  | .f _ _ _ _ _, .nd (.tr p s d y) 0 => some (if nodeModeOne Φ α (.tr p s d y) then 0 else 2)
  | .nd (.tr p s d t) 0, .u _ _ _ _ => some (if nodeModeOne Φ α (.tr p s d t) then 0 else 1)
  | .u _ _ _ i, .nd (.wh p s t i') 0 =>
      if i = i' then some (if nodeModeOne Φ α (.wh p s t i') then 0 else 2) else none
  | .nd (.wh p s t i) 0, .u _ _ _ i' =>
      if i + 1 = i' then some (if nodeModeOne Φ α (.wh p s t i) then 0 else 1) else none
  | .nd (.wh p s t i) 0, .port _ _ => some (if nodeModeOne Φ α (.wh p s t i) then 0 else 1)
  | .nd (.tr p s d t) 0, .ta _ _ _ => some (if nodeModeOne Φ α (.tr p s d t) then 0 else 1)
  | .ta p s t, .tb _ _ _ => some (if nodeModeOne Φ α (.tr p s (depth Φ) t) then 1 else 0)
  | _, _ => none

theorem vaColDir_disjoint (Φ : CNF3) (α : ℕ → Bool) (a b : VA)
    (h : vaColDir Φ α a b ≠ none) : vaColDir Φ α b a = none := by
  cases a with
  | q j => cases b <;> simp [vaColDir] at h ⊢
  | port j r => cases b <;> simp [vaColDir] at h ⊢
  | f0 p =>
    cases b with
    | nd n o =>
      rcases n with ⟨p', s', d', x'⟩ | ⟨p', s', t', i'⟩
      · cases s' <;> cases d' <;> cases x' <;> cases o <;> simp [vaColDir] at h ⊢
      · cases o <;> simp [vaColDir] at h ⊢
    | _ => simp [vaColDir] at h ⊢
  | z p s d x => cases b <;> simp [vaColDir] at h ⊢
  | f p s d x b' =>
    cases b with
    | nd n o =>
      rcases n with ⟨p', s', d', x'⟩ | ⟨p', s', t', i'⟩
      · cases o <;> simp [vaColDir] at h ⊢
      · cases o <;> simp [vaColDir] at h ⊢
    | _ => simp [vaColDir] at h ⊢
  | u p s t i =>
    cases b with
    | nd n o =>
      rcases n with ⟨p', s', d', x'⟩ | ⟨p', s', t', i'⟩
      · cases o <;> simp [vaColDir] at h ⊢
      · cases o with
        | zero =>
          simp only [vaColDir] at h ⊢
          by_cases h1 : i' + 1 = i
          · rw [if_neg (by omega : ¬i = i')] at h; exact absurd rfl h
          · rw [if_neg h1]
        | succ _ => simp [vaColDir] at h ⊢
    | _ => simp [vaColDir] at h ⊢
  | ta p s t => cases b <;> simp [vaColDir] at h ⊢
  | tb p s t => cases b <;> simp [vaColDir] at h ⊢
  | nd n o =>
    cases b with
    | f0 p' =>
      rcases n with ⟨p, s, d, x⟩ | ⟨p, s, t, i⟩
      · cases s <;> cases d <;> cases x <;> cases o <;> simp [vaColDir] at h ⊢
      · cases o <;> simp [vaColDir] at h ⊢
    | z _ _ _ _ =>
      rcases n with ⟨p, s, d, x⟩ | ⟨p, s, t, i⟩ <;> cases o <;> simp [vaColDir] at h ⊢
    | u _ _ _ i' =>
      rcases n with ⟨p, s, d, x⟩ | ⟨p, s, t, i⟩
      · cases o <;> simp [vaColDir] at h ⊢
      · cases o with
        | zero =>
          simp only [vaColDir] at h ⊢
          by_cases h1 : i' = i
          · rw [if_neg (by omega : ¬i + 1 = i')] at h; exact absurd rfl h
          · rw [if_neg h1]
        | succ _ => simp [vaColDir] at h ⊢
    | port _ _ =>
      rcases n with ⟨p, s, d, x⟩ | ⟨p, s, t, i⟩ <;> cases o <;> simp [vaColDir] at h ⊢
    | ta _ _ _ =>
      rcases n with ⟨p, s, d, x⟩ | ⟨p, s, t, i⟩ <;> cases o <;> simp [vaColDir] at h ⊢
    | nd n' o' =>
      simp only [vaColDir] at h ⊢
      by_cases h1 : n' = n ∧ o' < o
      · have h2 : ¬(n = n' ∧ o < o') := fun h2 => absurd h1.2 (by have := h2.2; omega)
        rw [if_neg h2] at h; exact absurd rfl h
      · rw [if_neg h1]
    | _ =>
      rcases n with ⟨p, s, d, x⟩ | ⟨p, s, t, i⟩ <;> cases o <;> simp [vaColDir] at h ⊢

/-- Symmetric edge colouring on `VA`. -/
def vaCol (Φ : CNF3) (α : ℕ → Bool) (a b : VA) : Fin 3 :=
  (vaColDir Φ α a b).getD ((vaColDir Φ α b a).getD 0)

theorem vaCol_comm (Φ : CNF3) (α : ℕ → Bool) (a b : VA) :
    vaCol Φ α a b = vaCol Φ α b a := by
  unfold vaCol
  cases h1 : vaColDir Φ α a b with
  | none =>
    cases h2 : vaColDir Φ α b a with
    | none => rfl
    | some c => rfl
  | some c =>
    have h2 : vaColDir Φ α b a = none := vaColDir_disjoint Φ α a b (by simp [h1])
    rw [h2]; rfl

theorem vaCol_of_dir {Φ : CNF3} {α : ℕ → Bool} {a b : VA} {c : Fin 3}
    (h : vaColDir Φ α a b = some c) : vaCol Φ α a b = c := by
  simp [vaCol, h]

/-- Edge colouring of `GG Φ k` induced by `α`. -/
def gcol (Φ : CNF3) (k : ℕ) (α : ℕ → Bool) : Sym2 (Fin (gadgetCode Φ k).1) → Fin 3 :=
  Sym2.lift ⟨fun x y => vaCol Φ α (dec Φ k x.1) (dec Φ k y.1),
    fun x y => vaCol_comm Φ α (dec Φ k x.1) (dec Φ k y.1)⟩

/-- Colour-`i` adjacency on valid addresses. -/
def colAdj (Φ : CNF3) (k : ℕ) (α : ℕ → Bool) (i : Fin 3) (a b : VA) : Prop :=
  (AE Φ k a b ∨ AE Φ k b a) ∧ vaCol Φ α a b = i

theorem colAdj_symm {Φ : CNF3} {k : ℕ} {α : ℕ → Bool} {i : Fin 3} {a b : VA}
    (h : colAdj Φ k α i a b) : colAdj Φ k α i b a :=
  ⟨h.1.symm, (vaCol_comm Φ α b a).trans h.2⟩

theorem colourClass_gcol_adj (Φ : CNF3) (k : ℕ) (α : ℕ → Bool) (i : Fin 3)
    (x y : Fin (gadgetCode Φ k).1) :
    (colourClass (GG Φ k) (gcol Φ k α) i).Adj x y ↔
      colAdj Φ k α i (dec Φ k x.1) (dec Φ k y.1) := by
  simp only [colourClass, SimpleGraph.fromEdgeSet_adj, Set.mem_ofPred_eq, SimpleGraph.mem_edgeSet,
    gcol, Sym2.lift_mk, colAdj, gg_adj_iff]
  constructor
  · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h1, h2⟩
  · rintro ⟨h1, h2⟩
    refine ⟨⟨h1, h2⟩, fun hxy => ?_⟩
    rcases h1 with h | h <;> exact AE_ne h (by rw [hxy])

/-! ### Helper identities for `vaCol` on `AE` edges and truth values -/

theorem sat_clause {Φ : CNF3} {α : ℕ → Bool}
    (hα : ∀ C ∈ Φ, ∃ l ∈ C.lits, α l.1 = l.2) {j : ℕ} (hj : j < Φ.length) :
    clLitTrue Φ α j 0 = true ∨ clLitTrue Φ α j 1 = true ∨ clLitTrue Φ α j 2 = true := by
  obtain ⟨l, hl, hval⟩ := hα Φ[j] (List.getElem_mem hj)
  have hget : Φ.getD j default = Φ[j] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  simp only [Clause.lits, List.mem_cons, List.not_mem_nil, or_false] at hl
  rcases hl with rfl | rfl | rfl
  · left; simp only [clLitTrue, litAt]; rw [hget]; simp [Clause.lits, hval]
  · right; left; simp only [clLitTrue, litAt]; rw [hget]; simp [Clause.lits, hval]
  · right; right; simp only [clLitTrue, litAt]; rw [hget]; simp [Clause.lits, hval]

theorem clEdgeCol_zero_iff (Φ : CNF3) (α : ℕ → Bool) (j r : ℕ) :
    clEdgeCol Φ α j r = 0 ↔ clLitTrue Φ α j r = true := by
  unfold clEdgeCol
  split_ifs with h1 h2 <;> simp [h1]

theorem clEdgeCol_one_uniq {Φ : CNF3} {α : ℕ → Bool} {j r₁ r₂ : ℕ}
    (hr₁ : r₁ < 3) (hr₂ : r₂ < 3)
    (h1 : clEdgeCol Φ α j r₁ = 1) (h2 : clEdgeCol Φ α j r₂ = 1) : r₁ = r₂ := by
  unfold clEdgeCol at h1 h2
  have hcases : ∀ r < 3,
      (if clLitTrue Φ α j r = true then (0 : Fin 3)
       else if r = 0 ∨ r = 1 ∧ clLitTrue Φ α j 0 = true ∨
         r = 2 ∧ clLitTrue Φ α j 0 = true ∧ clLitTrue Φ α j 1 = true then 1 else 2) = 1 →
      (r = 0 ∧ clLitTrue Φ α j 0 = false) ∨
      (r = 1 ∧ clLitTrue Φ α j 0 = true ∧ clLitTrue Φ α j 1 = false) ∨
      (r = 2 ∧ clLitTrue Φ α j 0 = true ∧ clLitTrue Φ α j 1 = true ∧ clLitTrue Φ α j 2 = false) := by
    intro r hr h
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · cases hb0 : clLitTrue Φ α j 0 <;> simp [hb0] at h ⊢
    · cases hb0 : clLitTrue Φ α j 0 <;> cases hb1 : clLitTrue Φ α j 1 <;> simp [hb0, hb1] at h ⊢
    · cases hb0 : clLitTrue Φ α j 0 <;> cases hb1 : clLitTrue Φ α j 1 <;>
        cases hb2 : clLitTrue Φ α j 2 <;> simp [hb0, hb1, hb2] at h ⊢
  rcases hcases r₁ hr₁ h1 with ⟨rfl, a0⟩ | ⟨rfl, a0, a1⟩ | ⟨rfl, a0, a1, a2⟩ <;>
  rcases hcases r₂ hr₂ h2 with ⟨rfl, b0⟩ | ⟨rfl, b0, b1⟩ | ⟨rfl, b0, b1, b2⟩ <;> simp_all

theorem clEdgeCol_two_uniq {Φ : CNF3} {α : ℕ → Bool}
    (hα : ∀ C ∈ Φ, ∃ l ∈ C.lits, α l.1 = l.2) {j r₁ r₂ : ℕ}
    (hj : j < Φ.length) (hr₁ : r₁ < 3) (hr₂ : r₂ < 3)
    (h1 : clEdgeCol Φ α j r₁ = 2) (h2 : clEdgeCol Φ α j r₂ = 2) : r₁ = r₂ := by
  have hsat := sat_clause hα hj
  unfold clEdgeCol at h1 h2
  have hcases : ∀ r < 3,
      (if clLitTrue Φ α j r = true then (0 : Fin 3)
       else if r = 0 ∨ r = 1 ∧ clLitTrue Φ α j 0 = true ∨
         r = 2 ∧ clLitTrue Φ α j 0 = true ∧ clLitTrue Φ α j 1 = true then 1 else 2) = 2 →
      (r = 1 ∧ clLitTrue Φ α j 0 = false ∧ clLitTrue Φ α j 1 = false) ∨
      (r = 2 ∧ (clLitTrue Φ α j 0 = false ∨ clLitTrue Φ α j 1 = false) ∧
        clLitTrue Φ α j 2 = false) := by
    intro r hr h
    have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
    rcases this with rfl | rfl | rfl
    · cases hb0 : clLitTrue Φ α j 0 <;> simp [hb0] at h
    · cases hb0 : clLitTrue Φ α j 0 <;> cases hb1 : clLitTrue Φ α j 1 <;> simp [hb0, hb1] at h ⊢
    · cases hb0 : clLitTrue Φ α j 0 <;> cases hb1 : clLitTrue Φ α j 1 <;>
        cases hb2 : clLitTrue Φ α j 2 <;> simp [hb0, hb1, hb2] at h ⊢
  rcases hcases r₁ hr₁ h1 with ⟨rfl, a0, a1⟩ | ⟨rfl, a01, a2⟩ <;>
  rcases hcases r₂ hr₂ h2 with ⟨rfl, b0, b1⟩ | ⟨rfl, b01, b2⟩ <;> simp_all

theorem clLitTrue_of_PL {Φ : CNF3} {α : ℕ → Bool} {p : ℕ} {s : Bool} {t j r : ℕ}
    (hr : r < 3) (hP : (PL Φ p s)[t]? = some (4 * j + 1 + r)) :
    clLitTrue Φ α j r = litTrue Φ α p s := by
  have hlit := (PL_port_eq Φ p s t j r hr hP).2
  simp [clLitTrue, litTrue, hlit]

theorem nodeModeOne_tr_indep (Φ : CNF3) (α : ℕ → Bool) (p : ℕ) (s : Bool) (d₁ x₁ d₂ x₂ : ℕ) :
    nodeModeOne Φ α (.tr p s d₁ x₁) = nodeModeOne Φ α (.tr p s d₂ x₂) := rfl

theorem nodeModeOne_hub_opp (Φ : CNF3) (α : ℕ → Bool) (p : ℕ) :
    nodeModeOne Φ α (.tr p true 0 0) = !nodeModeOne Φ α (.tr p false 0 0) := by
  simp only [nodeModeOne, litTrue]
  cases α (vr Φ p) <;> rfl

theorem nodeModeOne_wh_zero (Φ : CNF3) (α : ℕ → Bool) (p : ℕ) (s : Bool) (d t : ℕ) :
    nodeModeOne Φ α (.wh p s t 0) = !nodeModeOne Φ α (.tr p s d t) := by
  simp [nodeModeOne]

theorem nodeModeOne_wh_succ (Φ : CNF3) (α : ℕ → Bool) (p : ℕ) (s : Bool) (t i : ℕ) :
    nodeModeOne Φ α (.wh p s t (i + 1)) = !nodeModeOne Φ α (.wh p s t i) := by
  simp only [nodeModeOne]
  by_cases h : i % 2 = 0
  · have h' : (i + 1) % 2 ≠ 0 := by omega
    simp [h, h']
  · have h' : (i + 1) % 2 = 0 := by omega
    simp [h, h']

theorem nodeModeOne_wh_last (Φ : CNF3) (α : ℕ → Bool) (k p : ℕ) (s : Bool) (t i : ℕ)
    (hi : i + 1 = 2 * k) :
    nodeModeOne Φ α (.wh p s t i) = !litTrue Φ α p s := by
  have hodd : i % 2 ≠ 0 := by omega
  simp [nodeModeOne, hodd]

theorem bnot_false_of {a b : Bool} (h : a = !b) (ha : a = true) : b = false := by
  subst ha; cases b <;> first | rfl | cases h

theorem bnot_true_of {a b : Bool} (h : a = !b) (ha : a = false) : b = true := by
  subst ha; cases b <;> first | rfl | cases h

/-! ### Exact `vaCol` evaluation on `AE` -/

theorem vaCol_cl (Φ : CNF3) (α : ℕ → Bool) (j r : ℕ) :
    vaCol Φ α (.q j) (.port j r) = clEdgeCol Φ α j r :=
  vaCol_of_dir rfl

theorem vaCol_hubT (Φ : CNF3) (α : ℕ → Bool) (p : ℕ) :
    vaCol Φ α (.nd (.tr p true 0 0) 0) (.f0 p) =
      if nodeModeOne Φ α (.tr p true 0 0) then 0 else 2 :=
  vaCol_of_dir rfl

theorem vaCol_hubF (Φ : CNF3) (α : ℕ → Bool) (p : ℕ) :
    vaCol Φ α (.f0 p) (.nd (.tr p false 0 0) 0) =
      if nodeModeOne Φ α (.tr p false 0 0) then 0 else 2 :=
  vaCol_of_dir rfl

theorem vaCol_node (Φ : CNF3) (α : ℕ → Bool) (n : NA) (a b : ℕ) (hab : (a, b) ∈ g53E) :
    vaCol Φ α (.nd n a) (.nd n b) = g53Col (nodeModeOne Φ α n) a b := by
  have hlt := (g53E_valid _ hab).2.2
  exact vaCol_of_dir (by simp [vaColDir, hlt])

theorem vaCol_jr (Φ : CNF3) (α : ℕ → Bool) (p : ℕ) (s : Bool) (d x : ℕ) :
    vaCol Φ α (.nd (.tr p s d x) 0) (.z p s d x) =
      if nodeModeOne Φ α (.tr p s d x) then 0 else 1 :=
  vaCol_of_dir (by cases s <;> rcases d with _ | d <;> rcases x with _ | x <;> rfl)

theorem vaCol_jz (Φ : CNF3) (α : ℕ → Bool) (p : ℕ) (s : Bool) (d x b : ℕ) :
    vaCol Φ α (.z p s d x) (.f p s d x b) =
      if nodeModeOne Φ α (.tr p s d x) then (if b = 0 then 1 else 2) else 0 :=
  vaCol_of_dir rfl

theorem vaCol_jf (Φ : CNF3) (α : ℕ → Bool) (p : ℕ) (s : Bool) (d x b y : ℕ) :
    vaCol Φ α (.f p s d x b) (.nd (.tr p s (d + 1) y) 0) =
      if nodeModeOne Φ α (.tr p s (d + 1) y) then 0 else 2 :=
  vaCol_of_dir rfl

theorem vaCol_wl (Φ : CNF3) (α : ℕ → Bool) (p : ℕ) (s : Bool) (d t : ℕ) :
    vaCol Φ α (.nd (.tr p s d t) 0) (.u p s t 0) =
      if nodeModeOne Φ α (.tr p s d t) then 0 else 1 :=
  vaCol_of_dir (by cases s <;> rcases d with _ | d <;> rcases t with _ | t <;> rfl)

theorem vaCol_wu (Φ : CNF3) (α : ℕ → Bool) (p : ℕ) (s : Bool) (t i : ℕ) :
    vaCol Φ α (.u p s t i) (.nd (.wh p s t i) 0) =
      if nodeModeOne Φ α (.wh p s t i) then 0 else 2 :=
  vaCol_of_dir (by simp [vaColDir])

theorem vaCol_wh (Φ : CNF3) (α : ℕ → Bool) (p : ℕ) (s : Bool) (t i : ℕ) :
    vaCol Φ α (.nd (.wh p s t i) 0) (.u p s t (i + 1)) =
      if nodeModeOne Φ α (.wh p s t i) then 0 else 1 :=
  vaCol_of_dir (by simp [vaColDir])

theorem vaCol_we (Φ : CNF3) (α : ℕ → Bool) (p : ℕ) (s : Bool) (t i j r : ℕ) :
    vaCol Φ α (.nd (.wh p s t i) 0) (.port j r) =
      if nodeModeOne Φ α (.wh p s t i) then 0 else 1 :=
  vaCol_of_dir rfl

theorem vaCol_ta (Φ : CNF3) (α : ℕ → Bool) (p : ℕ) (s : Bool) (d t : ℕ) :
    vaCol Φ α (.nd (.tr p s d t) 0) (.ta p s t) =
      if nodeModeOne Φ α (.tr p s d t) then 0 else 1 :=
  vaCol_of_dir (by cases s <;> rcases d with _ | d <;> rcases t with _ | t <;> rfl)

theorem vaCol_tb (Φ : CNF3) (α : ℕ → Bool) (p : ℕ) (s : Bool) (t : ℕ) :
    vaCol Φ α (.ta p s t) (.tb p s t) =
      if nodeModeOne Φ α (.tr p s (depth Φ) t) then 1 else 0 :=
  vaCol_of_dir rfl

/-! ### Local colour-class properties at `G₅₃` roots and non-`G₅₃` vertices -/

private theorem dec_inj (Φ : CNF3) (k : ℕ) {a b : Fin (gadgetCode Φ k).1}
    (h : dec Φ k a.1 = dec Φ k b.1) : a = b :=
  Fin.ext ((dec_spec Φ k a.1 a.2).2.symm.trans ((congrArg (pos Φ k) h).trans (dec_spec Φ k b.1 b.2).2))

/-- Any `colAdj` neighbour of an internal `G₅₃` vertex `.nd n o` (`o ≠ 0`) is internal to `n`. -/
theorem colAdj_nd_pos {Φ : CNF3} {k : ℕ} {α : ℕ → Bool} {i : Fin 3} {n : NA} {o : ℕ} {c : VA}
    (ho : o ≠ 0) (hc : colAdj Φ k α i (.nd n o) c) :
    ∃ o', c = .nd n o' ∧ o' ∈ g53ColNb (nodeModeOne Φ α n) i o := by
  obtain ⟨he, hcol⟩ := hc
  rcases he with h | h
  · cases h with
    | node _ _ b _ hab =>
      rw [vaCol_node Φ α n o b hab] at hcol
      exact ⟨b, rfl, (mem_g53ColNb _ _ _ _).2 ⟨Or.inl hab, hcol⟩⟩
    | _ => exact absurd rfl ho
  · cases h with
    | node _ a _ _ hab =>
      rw [vaCol_comm, vaCol_node Φ α n a o hab, g53Col_comm] at hcol
      exact ⟨a, rfl, (mem_g53ColNb _ _ _ _).2 ⟨Or.inr hab, hcol⟩⟩
    | _ => exact absurd rfl ho

/-- A mode-0 `G₅₃` root `.nd n 0` has NO outside `E₁`-neighbour (only `.nd n 1`). -/
theorem colAdj_modeZero_root_e1 {Φ : CNF3} {k : ℕ} (hk : 0 < k) {α : ℕ → Bool} {n : NA}
    (hm : nodeModeOne Φ α n = false) {c : VA} (hc : colAdj Φ k α 0 (.nd n 0) c) :
    c = .nd n 1 := by
  obtain ⟨he, hcol⟩ := hc
  rcases he with h | h
  · cases h with
    | hubT _ _ => rw [vaCol_hubT, hm] at hcol; simp at hcol
    | node _ _ b _ hab => rw [(g53E_zero_left b).1 hab]
    | jr _ _ _ _ _ _ _ => rw [vaCol_jr, hm] at hcol; simp at hcol
    | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
    | wl _ _ _ _ _ _ _ _ => rw [vaCol_wl, hm] at hcol; simp at hcol
    | wh _ _ _ _ _ _ _ => rw [vaCol_wh, hm] at hcol; simp at hcol
    | we _ _ _ _ _ _ _ _ _ _ => rw [vaCol_we, hm] at hcol; simp at hcol
    | ta _ _ _ _ _ _ _ _ => rw [vaCol_ta, hm] at hcol; simp at hcol
  · cases h with
    | hubF _ _ => rw [vaCol_comm, vaCol_hubF, hm] at hcol; simp at hcol
    | node _ a _ _ hab => exact absurd hab (g53E_zero_right a)
    | jf _ _ _ _ _ _ _ _ _ _ _ => rw [vaCol_comm, vaCol_jf, hm] at hcol; simp at hcol
    | wu _ _ _ _ _ _ _ => rw [vaCol_comm, vaCol_wu, hm] at hcol; simp at hcol

/-- A mode-1 `G₅₃` root `.nd n 0` has NO `E₂`-neighbour at all. -/
theorem colAdj_modeOne_root_no_e2 {Φ : CNF3} {k : ℕ} (hk : 0 < k) {α : ℕ → Bool} {n : NA}
    (hm : nodeModeOne Φ α n = true) {c : VA} (hc : colAdj Φ k α 1 (.nd n 0) c) : False := by
  obtain ⟨he, hcol⟩ := hc
  rcases he with h | h
  · cases h with
    | hubT _ _ => rw [vaCol_hubT, hm] at hcol; simp at hcol
    | node _ _ b _ hab =>
      rw [vaCol_node Φ α n 0 b hab, hm] at hcol
      exact (g53Col_e2_leaf true (0, b) hab hcol).1 rfl
    | jr _ _ _ _ _ _ _ => rw [vaCol_jr, hm] at hcol; simp at hcol
    | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
    | wl _ _ _ _ _ _ _ _ => rw [vaCol_wl, hm] at hcol; simp at hcol
    | wh _ _ _ _ _ _ _ => rw [vaCol_wh, hm] at hcol; simp at hcol
    | we _ _ _ _ _ _ _ _ _ _ => rw [vaCol_we, hm] at hcol; simp at hcol
    | ta _ _ _ _ _ _ _ _ => rw [vaCol_ta, hm] at hcol; simp at hcol
  · cases h with
    | hubF _ _ => rw [vaCol_comm, vaCol_hubF, hm] at hcol; simp at hcol
    | node _ a _ _ hab => exact absurd hab (g53E_zero_right a)
    | jf _ _ _ _ _ _ _ _ _ _ _ => rw [vaCol_comm, vaCol_jf, hm] at hcol; simp at hcol
    | wu _ _ _ _ _ _ _ => rw [vaCol_comm, vaCol_wu, hm] at hcol; simp at hcol

/-- A mode-1 `G₅₃` root `.nd n 0` has ONLY `.nd n 1` as `E₃`-neighbour. -/
theorem colAdj_modeOne_root_e3 {Φ : CNF3} {k : ℕ} (hk : 0 < k) {α : ℕ → Bool} {n : NA}
    (hm : nodeModeOne Φ α n = true) {c : VA} (hc : colAdj Φ k α 2 (.nd n 0) c) :
    c = .nd n 1 := by
  obtain ⟨he, hcol⟩ := hc
  rcases he with h | h
  · cases h with
    | hubT _ _ => rw [vaCol_hubT, hm] at hcol; simp at hcol
    | node _ _ b _ hab => rw [(g53E_zero_left b).1 hab]
    | jr _ _ _ _ _ _ _ => rw [vaCol_jr, hm] at hcol; simp at hcol
    | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
    | wl _ _ _ _ _ _ _ _ => rw [vaCol_wl, hm] at hcol; simp at hcol
    | wh _ _ _ _ _ _ _ => rw [vaCol_wh, hm] at hcol; simp at hcol
    | we _ _ _ _ _ _ _ _ _ _ => rw [vaCol_we, hm] at hcol; simp at hcol
    | ta _ _ _ _ _ _ _ _ => rw [vaCol_ta, hm] at hcol; simp at hcol
  · cases h with
    | hubF _ _ => rw [vaCol_comm, vaCol_hubF, hm] at hcol; simp at hcol
    | node _ a _ _ hab => exact absurd hab (g53E_zero_right a)
    | jf _ _ _ _ _ _ _ _ _ _ _ => rw [vaCol_comm, vaCol_jf, hm] at hcol; simp at hcol
    | wu _ _ _ _ _ _ _ => rw [vaCol_comm, vaCol_wu, hm] at hcol; simp at hcol

/-- A mode-0 `G₅₃` root `.nd n 0` has at most one `E₂`-neighbour (its outgoing neighbour). -/
theorem colAdj_modeZero_root_e2_uniq {Φ : CNF3} {k : ℕ} (hk : 0 < k) {α : ℕ → Bool} {n : NA}
    {c₁ c₂ : VA} (h1V : Valid Φ k c₁) (h2V : Valid Φ k c₂)
    (h1 : colAdj Φ k α 1 (.nd n 0) c₁) (h2 : colAdj Φ k α 1 (.nd n 0) c₂) : c₁ = c₂ := by
  have step : ∀ {c}, colAdj Φ k α 1 (.nd n 0) c →
      (∃ p s d x, n = .tr p s d x ∧ d < depth Φ ∧ c = .z p s d x) ∨
      (∃ p s d t, n = .tr p s d t ∧ d = depth Φ ∧ t < np Φ p s ∧ c = .u p s t 0) ∨
      (∃ p s d t, n = .tr p s d t ∧ d = depth Φ ∧ np Φ p s ≤ t ∧ c = .ta p s t) ∨
      (∃ p s t i, n = .wh p s t i ∧ i + 1 < 2 * k ∧ c = .u p s t (i + 1)) ∨
      (∃ p s t i j r, n = .wh p s t i ∧ i + 1 = 2 * k ∧ (PL Φ p s)[t]? = some (4 * j + 1 + r) ∧
        c = .port j r) := by
    intro c ⟨he, hcol⟩
    rcases he with h | h
    · cases h with
      | hubT _ _ => rw [vaCol_hubT] at hcol; split_ifs at hcol <;> simp at hcol
      | node _ _ b _ hab =>
        rw [vaCol_node Φ α n 0 b hab] at hcol
        exact absurd rfl (g53Col_e2_leaf _ (0, b) hab hcol).1
      | jr p s d x _ hd _ => exact Or.inl ⟨p, s, d, x, rfl, hd, rfl⟩
      | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
      | wl p s d t _ _ hd ht => exact Or.inr (Or.inl ⟨p, s, d, t, rfl, hd, ht, rfl⟩)
      | wh p s t i _ _ hi => exact Or.inr (Or.inr (Or.inr (Or.inl ⟨p, s, t, i, rfl, hi, rfl⟩)))
      | we p s t i j r _ _ hi hP =>
        exact Or.inr (Or.inr (Or.inr (Or.inr ⟨p, s, t, i, j, r, rfl, hi, hP, rfl⟩)))
      | ta p s d t _ hd ht _ => exact Or.inr (Or.inr (Or.inl ⟨p, s, d, t, rfl, hd, ht, rfl⟩))
    · cases h with
      | hubF _ _ => rw [vaCol_comm, vaCol_hubF] at hcol; split_ifs at hcol <;> simp at hcol
      | node _ a _ _ hab => exact absurd hab (g53E_zero_right a)
      | jf _ _ _ _ _ _ _ _ _ _ _ =>
        rw [vaCol_comm, vaCol_jf] at hcol; split_ifs at hcol <;> simp at hcol
      | wu _ _ _ _ _ _ _ =>
        rw [vaCol_comm, vaCol_wu] at hcol; split_ifs at hcol <;> simp at hcol
  rcases step h1 with
    ⟨p, s, d, x, rfl, hd, rfl⟩ | ⟨p, s, d, t, rfl, hd, ht, rfl⟩ |
    ⟨p, s, d, t, rfl, hd, ht, rfl⟩ | ⟨p, s, t, i, rfl, hi, rfl⟩ |
    ⟨p, s, t, i, j, r, rfl, hi, hP, rfl⟩ <;>
  rcases step h2 with
    ⟨_, _, _, _, h', hd', rfl⟩ | ⟨_, _, _, _, h', hd', ht', rfl⟩ |
    ⟨_, _, _, _, h', hd', ht', rfl⟩ | ⟨_, _, _, _, h', hi', rfl⟩ |
    ⟨_, _, _, _, j', r', h', hi', hP', rfl⟩ <;> cases h'
  · rfl
  · omega
  · omega
  · omega
  · rfl
  · omega
  · omega
  · omega
  · rfl
  · rfl
  · omega
  · omega
  · obtain ⟨rfl, rfl⟩ := PL_inj Φ p s t j r j' r' h1V.2 h2V.2 hP hP'
    rfl

/-- A mode-0 `G₅₃` root `.nd n 0` has at most one `E₃`-neighbour (its incoming neighbour). -/
theorem colAdj_modeZero_root_e3_uniq {Φ : CNF3} {k : ℕ} (hk : 0 < k) {α : ℕ → Bool} {n : NA}
    (hm : nodeModeOne Φ α n = false) {c₁ c₂ : VA}
    (h1 : colAdj Φ k α 2 (.nd n 0) c₁) (h2 : colAdj Φ k α 2 (.nd n 0) c₂) : c₁ = c₂ := by
  have step : ∀ {c}, colAdj Φ k α 2 (.nd n 0) c →
      (∃ p s, n = .tr p s 0 0 ∧ c = .f0 p) ∨
      (∃ p s d x b y, n = .tr p s (d + 1) y ∧ b ≤ 1 ∧ y = 2 * x + b ∧ c = .f p s d x b) ∨
      (∃ p s t i, n = .wh p s t i ∧ c = .u p s t i) := by
    intro c ⟨he, hcol⟩
    rcases he with h | h
    · cases h with
      | hubT p _ => exact Or.inl ⟨p, true, rfl, rfl⟩
      | node _ _ b _ hab =>
        rw [vaCol_node Φ α n 0 b hab, hm] at hcol
        exact absurd rfl (g53Col_e3_modeZero_ne_zero (0, b) hab hcol).1
      | jr _ _ _ _ _ _ _ => rw [vaCol_jr] at hcol; split_ifs at hcol <;> simp at hcol
      | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
      | wl _ _ _ _ _ _ _ _ => rw [vaCol_wl] at hcol; split_ifs at hcol <;> simp at hcol
      | wh _ _ _ _ _ _ _ => rw [vaCol_wh] at hcol; split_ifs at hcol <;> simp at hcol
      | we _ _ _ _ _ _ _ _ _ _ => rw [vaCol_we] at hcol; split_ifs at hcol <;> simp at hcol
      | ta _ _ _ _ _ _ _ _ => rw [vaCol_ta] at hcol; split_ifs at hcol <;> simp at hcol
    · cases h with
      | hubF p _ => exact Or.inl ⟨p, false, rfl, rfl⟩
      | node _ a _ _ hab => exact absurd hab (g53E_zero_right a)
      | jf p s d x b y _ _ _ hb hy => exact Or.inr (Or.inl ⟨p, s, d, x, b, y, rfl, hb, hy, rfl⟩)
      | wu p s t i _ _ _ => exact Or.inr (Or.inr ⟨p, s, t, i, rfl, rfl⟩)
  rcases step h1 with ⟨p, s, rfl, rfl⟩ | ⟨p, s, d, x, b, y, rfl, hb, hy, rfl⟩ | ⟨p, s, t, i, rfl, rfl⟩ <;>
  rcases step h2 with ⟨_, _, h', rfl⟩ | ⟨_, _, _, x', b', _, h', hb', hy', rfl⟩ | ⟨_, _, _, _, h', rfl⟩ <;>
  cases h'
  · rfl
  · have e1 : x = x' := by omega
    have e2 : b = b' := by omega
    subst e1 e2; rfl
  · rfl

/-! ### Condition (1): `E₁` is a star forest -/

theorem colAdj_e1_leaf_dir {Φ : CNF3} {k : ℕ} (hk : 0 < k) {α : ℕ → Bool} {a b : VA}
    (haV : Valid Φ k a) (hbV : Valid Φ k b) (h : AE Φ k a b) (hcol : vaCol Φ α a b = 0) :
    (∀ c, Valid Φ k c → colAdj Φ k α 0 a c → c = b) ∨
    (∀ c, Valid Φ k c → colAdj Φ k α 0 b c → c = a) := by
  cases h with
  | cl j r hj hr =>
    -- `clEdgeCol = 0` means literal is TRUE, so `we` edge at `.port j r` has colour `1`!
    rw [vaCol_cl, clEdgeCol_zero_iff] at hcol
    right; intro c _ ⟨he, hce⟩
    rcases he with h' | h'
    · cases h'
    · cases h' with
      | cl _ _ _ _ => rfl
      | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
      | we p s t i _ _ _ _ hi hP =>
        rw [vaCol_comm, vaCol_we, nodeModeOne_wh_last Φ α k p s t i hi,
          ← clLitTrue_of_PL (α := α) hr hP, hcol] at hce
        simp at hce
  | hubT p hp =>
    rw [vaCol_hubT] at hcol
    have hm : nodeModeOne Φ α (.tr p true 0 0) = true := by
      cases h1 : nodeModeOne Φ α (.tr p true 0 0) <;> simp [h1] at hcol ⊢
    right; intro c _ ⟨he, hce⟩
    rcases he with h' | h'
    · cases h' with
      | hubF _ _ =>
        rw [vaCol_hubF] at hce
        have hmF : nodeModeOne Φ α (.tr p false 0 0) = false :=
          bnot_false_of (nodeModeOne_hub_opp Φ α p) hm
        simp [hmF] at hce
    · cases h' with
      | hubT _ _ => rfl
  | hubF p hp =>
    rw [vaCol_hubF] at hcol
    have hm : nodeModeOne Φ α (.tr p false 0 0) = true := by
      cases h1 : nodeModeOne Φ α (.tr p false 0 0) <;> simp [h1] at hcol ⊢
    left; intro c _ ⟨he, hce⟩
    rcases he with h' | h'
    · cases h' with
      | hubF _ _ => rfl
    · cases h' with
      | hubT _ _ =>
        rw [vaCol_comm, vaCol_hubT] at hce
        have hmT : nodeModeOne Φ α (.tr p true 0 0) = false := by
          rw [nodeModeOne_hub_opp, hm]; rfl
        simp [hmT] at hce
  | node n x y hn hab =>
    rw [vaCol_node Φ α n x y hab] at hcol
    rcases g53Col_e1_leaf (nodeModeOne Φ α n) (x, y) hab hcol with hx | hy
    · left; intro c _ hc
      by_cases hx0 : x = 0
      · subst hx0
        have hm : nodeModeOne Φ α n = false := by
          cases h1 : nodeModeOne Φ α n
          · rfl
          · rw [h1] at hcol; exact absurd rfl (g53Col_e1_modeOne_ne_zero (0, y) hab hcol).1
        have heq := colAdj_modeZero_root_e1 hk hm hc
        rw [(g53E_zero_left y).1 hab]
        exact heq
      · obtain ⟨o', rfl, hm'⟩ := colAdj_nd_pos hx0 hc
        rw [hx, List.mem_singleton] at hm'
        rw [hm']
    · right; intro c _ hc
      have hy0 : y ≠ 0 := by have := (g53E_valid _ hab).2.2; omega
      obtain ⟨o', rfl, hm'⟩ := colAdj_nd_pos hy0 hc
      rw [hy, List.mem_singleton] at hm'
      rw [hm']
  | jr p s d x hp hd hx =>
    rw [vaCol_jr] at hcol
    have hm : nodeModeOne Φ α (.tr p s d x) = true := by
      cases h1 : nodeModeOne Φ α (.tr p s d x) <;> simp [h1] at hcol ⊢
    right; intro c _ ⟨he, hce⟩
    rcases he with h' | h'
    · cases h' with
      | jz _ _ _ _ b _ _ _ _ =>
        rw [vaCol_jz, hm] at hce
        by_cases hb0 : b = 0 <;> simp [hb0] at hce
    · cases h' with
      | jr _ _ _ _ _ _ _ => rfl
  | jz p s d x b hp hd hx hb =>
    rw [vaCol_jz] at hcol
    have hm : nodeModeOne Φ α (.tr p s d x) = false := by
      cases h1 : nodeModeOne Φ α (.tr p s d x) <;> simp [h1] at hcol ⊢; split_ifs at hcol <;> simp at hcol
    right; intro c _ ⟨he, hce⟩
    rcases he with h' | h'
    · cases h' with
      | jf _ _ _ _ _ y _ _ _ _ _ =>
        rw [vaCol_jf, nodeModeOne_tr_indep Φ α p s (d + 1) y d x, hm] at hce; simp at hce
    · cases h' with
      | jz _ _ _ _ _ _ _ _ _ => rfl
  | jf p s d x b y hp hd hx hb hy =>
    rw [vaCol_jf] at hcol
    have hm : nodeModeOne Φ α (.tr p s (d + 1) y) = true := by
      cases h1 : nodeModeOne Φ α (.tr p s (d + 1) y) <;> simp [h1] at hcol ⊢
    left; intro c _ ⟨he, hce⟩
    rcases he with h' | h'
    · cases h' with
      | jf _ _ _ _ _ y' _ _ _ _ hy' => rw [hy, hy']
    · cases h' with
      | jz _ _ _ _ _ _ _ _ _ =>
        rw [vaCol_comm, vaCol_jz, nodeModeOne_tr_indep Φ α p s d x (d + 1) y, hm] at hce
        by_cases hb0 : b = 0 <;> simp [hb0] at hce
  | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
  | wl p s d t hp _ hd ht =>
    rw [vaCol_wl] at hcol
    have hm : nodeModeOne Φ α (.tr p s d t) = true := by
      cases h1 : nodeModeOne Φ α (.tr p s d t) <;> simp [h1] at hcol ⊢
    right; intro c _ ⟨he, hce⟩
    rcases he with h' | h'
    · cases h' with
      | wu _ _ _ _ _ _ _ =>
        rw [vaCol_wu, nodeModeOne_wh_zero Φ α p s d t, hm] at hce; simp at hce
    · cases h' with
      | wl _ _ d' _ _ _ hd' _ => rw [hd, hd']
  | wu p s t i hp ht hi =>
    rw [vaCol_wu] at hcol
    have hm : nodeModeOne Φ α (.wh p s t i) = true := by
      cases h1 : nodeModeOne Φ α (.wh p s t i) <;> simp [h1] at hcol ⊢
    left; intro c _ ⟨he, hce⟩
    rcases he with h' | h'
    · cases h' with
      | wu _ _ _ _ _ _ _ => rfl
    · cases h' with
      | wl _ _ d _ _ _ _ _ =>
        rw [vaCol_comm, vaCol_wl] at hce
        have hm' : nodeModeOne Φ α (.tr p s d t) = false :=
          bnot_false_of (nodeModeOne_wh_zero Φ α p s d t) hm
        simp [hm'] at hce
      | wh _ _ _ i' _ _ _ =>
        rw [vaCol_comm, vaCol_wh] at hce
        have hm' : nodeModeOne Φ α (.wh p s t i') = false :=
          bnot_false_of (nodeModeOne_wh_succ Φ α p s t i') hm
        simp [hm'] at hce
  | wh p s t i hp ht hi =>
    rw [vaCol_wh] at hcol
    have hm : nodeModeOne Φ α (.wh p s t i) = true := by
      cases h1 : nodeModeOne Φ α (.wh p s t i) <;> simp [h1] at hcol ⊢
    right; intro c _ ⟨he, hce⟩
    rcases he with h' | h'
    · cases h' with
      | wu _ _ _ _ _ _ _ =>
        rw [vaCol_wu, nodeModeOne_wh_succ Φ α p s t i, hm] at hce; simp at hce
    · cases h' with
      | wh _ _ _ _ _ _ _ => rfl
  | we p s t i j r hp ht hi hP =>
    rw [vaCol_we] at hcol
    have hm : nodeModeOne Φ α (.wh p s t i) = true := by
      cases h1 : nodeModeOne Φ α (.wh p s t i) <;> simp [h1] at hcol ⊢
    right; intro c _ ⟨he, hce⟩
    rcases he with h' | h'
    · cases h'
    · cases h' with
      | cl _ _ _ _ =>
        rw [vaCol_comm, vaCol_cl, clEdgeCol_zero_iff] at hce
        rw [nodeModeOne_wh_last Φ α k p s t i hi, ← clLitTrue_of_PL (α := α) hbV.2 hP, hce] at hm
        simp at hm
      | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
      | we p' s' t' i' _ _ hp' ht' hi' hP' =>
        obtain ⟨rfl, rfl, rfl⟩ := port_unique Φ j r hbV.2 hp ht hP hp' ht' hP'
        have : i' = i := by omega
        subst this; rfl
  | ta p s d t hp hd ht ht' =>
    rw [vaCol_ta] at hcol
    have hm : nodeModeOne Φ α (.tr p s d t) = true := by
      cases h1 : nodeModeOne Φ α (.tr p s d t) <;> simp [h1] at hcol ⊢
    right; intro c _ ⟨he, hce⟩
    rcases he with h' | h'
    · cases h' with
      | tb _ _ _ _ _ _ =>
        rw [vaCol_tb, nodeModeOne_tr_indep Φ α p s (depth Φ) t d t, hm] at hce; simp at hce
    · cases h' with
      | ta _ _ d' _ _ hd' _ _ => rw [hd, hd']
  | tb p s t hp ht ht' =>
    right; intro c _ ⟨he, _⟩
    rcases he with h' | h'
    · cases h'
    · cases h'; rfl

theorem colAdj_e1_leaf {Φ : CNF3} {k : ℕ} (hk : 0 < k) {α : ℕ → Bool} {a b : VA}
    (haV : Valid Φ k a) (hbV : Valid Φ k b) (hab : colAdj Φ k α 0 a b) :
    (∀ c, Valid Φ k c → colAdj Φ k α 0 a c → c = b) ∨
    (∀ c, Valid Φ k c → colAdj Φ k α 0 b c → c = a) := by
  rcases hab.1 with h | h
  · exact colAdj_e1_leaf_dir hk haV hbV h hab.2
  · exact (colAdj_e1_leaf_dir hk hbV haV h ((vaCol_comm Φ α b a).trans hab.2)).symm

/-! ### Condition (2): `E₂` is a star forest + leaf rule -/

/-- Every `E₂`-edge is either strictly internal to a `G₅₃` copy, or an isolated 1-edge `E₂`-star. -/
theorem colAdj_e2_dichotomy_dir {Φ : CNF3} {k : ℕ} (hk : 0 < k) {α : ℕ → Bool} {a b : VA}
    (haV : Valid Φ k a) (hbV : Valid Φ k b) (h : AE Φ k a b) (hcol : vaCol Φ α a b = 1) :
    (∃ n x y, a = .nd n x ∧ b = .nd n y ∧ x ≠ 0 ∧ y ≠ 0 ∧ (x, y) ∈ g53E) ∨
    ((∀ c, Valid Φ k c → colAdj Φ k α 1 a c → c = b) ∧
     (∀ c, Valid Φ k c → colAdj Φ k α 1 b c → c = a)) := by
  cases h with
  | cl j r hj hr =>
    rw [vaCol_cl] at hcol
    have hlt : clLitTrue Φ α j r = false := by
      cases h1 : clLitTrue Φ α j r
      · rfl
      · have := (clEdgeCol_zero_iff Φ α j r).2 h1; rw [this] at hcol; simp at hcol
    right; refine ⟨fun c _ ⟨he, hce⟩ => ?_, fun c _ ⟨he, hce⟩ => ?_⟩
    · rcases he with h' | h'
      · cases h' with
        | cl _ r' _ hr' =>
          rw [vaCol_cl] at hce
          rw [clEdgeCol_one_uniq hr' hr hce hcol]
      · cases h'
    · rcases he with h' | h'
      · cases h'
      · cases h' with
        | cl _ _ _ _ => rfl
        | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
        | we p s t i _ _ _ _ hi hP =>
          rw [vaCol_comm, vaCol_we, nodeModeOne_wh_last Φ α k p s t i hi,
            ← clLitTrue_of_PL (α := α) hr hP, hlt] at hce
          simp at hce
  | hubT _ _ => rw [vaCol_hubT] at hcol; split_ifs at hcol <;> simp at hcol
  | hubF _ _ => rw [vaCol_hubF] at hcol; split_ifs at hcol <;> simp at hcol
  | node n x y hn hab =>
    rw [vaCol_node Φ α n x y hab] at hcol
    obtain ⟨hx0, hy0, _⟩ := g53Col_e2_leaf (nodeModeOne Φ α n) (x, y) hab hcol
    exact Or.inl ⟨n, x, y, rfl, rfl, hx0, hy0, hab⟩
  | jr p s d x hp hd hx =>
    rw [vaCol_jr] at hcol
    have hm : nodeModeOne Φ α (.tr p s d x) = false := by
      cases h1 : nodeModeOne Φ α (.tr p s d x) <;> simp [h1] at hcol ⊢
    right; refine ⟨fun c hc hce => colAdj_modeZero_root_e2_uniq hk hc hbV hce
        ⟨Or.inl (.jr p s d x hp hd hx), by rw [vaCol_jr, hm]; rfl⟩,
      fun c _ ⟨he, hce⟩ => ?_⟩
    rcases he with h' | h'
    · cases h' with
      | jz _ _ _ _ _ _ _ _ _ => rw [vaCol_jz, hm] at hce; simp at hce
    · cases h' with
      | jr _ _ _ _ _ _ _ => rfl
  | jz p s d x b hp hd hx hb =>
    rw [vaCol_jz] at hcol
    have hm : nodeModeOne Φ α (.tr p s d x) = true := by
      cases h1 : nodeModeOne Φ α (.tr p s d x) <;> simp [h1] at hcol ⊢
    have hb0 : b = 0 := by
      rw [hm] at hcol; by_contra h0; simp [h0] at hcol
    subst hb0
    right; refine ⟨fun c _ ⟨he, hce⟩ => ?_, fun c _ ⟨he, hce⟩ => ?_⟩
    · rcases he with h' | h'
      · cases h' with
        | jz _ _ _ _ b' _ _ _ _ =>
          rw [vaCol_jz, hm] at hce
          by_cases h0 : b' = 0
          · rw [h0]
          · simp [h0] at hce
      · cases h' with
        | jr _ _ _ _ _ _ _ => rw [vaCol_comm, vaCol_jr, hm] at hce; simp at hce
    · rcases he with h' | h'
      · cases h' with
        | jf _ _ _ _ _ _ _ _ _ _ _ =>
          rw [vaCol_jf] at hce; split_ifs at hce <;> simp at hce
      · cases h' with
        | jz _ _ _ _ _ _ _ _ _ => rfl
  | jf _ _ _ _ _ _ _ _ _ _ _ => rw [vaCol_jf] at hcol; split_ifs at hcol <;> simp at hcol
  | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
  | wl p s d t hp _ hd ht =>
    rw [vaCol_wl] at hcol
    have hm : nodeModeOne Φ α (.tr p s d t) = false := by
      cases h1 : nodeModeOne Φ α (.tr p s d t) <;> simp [h1] at hcol ⊢
    right; refine ⟨fun c hc hce => colAdj_modeZero_root_e2_uniq hk hc hbV hce
        ⟨Or.inl (.wl p s d t hp hk hd ht), by rw [vaCol_wl, hm]; rfl⟩,
      fun c _ ⟨he, hce⟩ => ?_⟩
    rcases he with h' | h'
    · cases h' with
      | wu _ _ _ _ _ _ _ => rw [vaCol_wu] at hce; split_ifs at hce <;> simp at hce
    · cases h' with
      | wl _ _ d' _ _ _ hd' _ => rw [hd, hd']
  | wu _ _ _ _ _ _ _ => rw [vaCol_wu] at hcol; split_ifs at hcol <;> simp at hcol
  | wh p s t i hp ht hi =>
    rw [vaCol_wh] at hcol
    have hm : nodeModeOne Φ α (.wh p s t i) = false := by
      cases h1 : nodeModeOne Φ α (.wh p s t i) <;> simp [h1] at hcol ⊢
    right; refine ⟨fun c hc hce => colAdj_modeZero_root_e2_uniq hk hc hbV hce
        ⟨Or.inl (.wh p s t i hp ht hi), by rw [vaCol_wh, hm]; rfl⟩,
      fun c _ ⟨he, hce⟩ => ?_⟩
    rcases he with h' | h'
    · cases h' with
      | wu _ _ _ _ _ _ _ => rw [vaCol_wu] at hce; split_ifs at hce <;> simp at hce
    · cases h' with
      | wh _ _ _ _ _ _ _ => rfl
  | we p s t i j r hp ht hi hP =>
    rw [vaCol_we] at hcol
    have hm : nodeModeOne Φ α (.wh p s t i) = false := by
      cases h1 : nodeModeOne Φ α (.wh p s t i) <;> simp [h1] at hcol ⊢
    right; refine ⟨fun c hc hce => colAdj_modeZero_root_e2_uniq hk hc hbV hce
        ⟨Or.inl (.we p s t i j r hp ht hi hP), by rw [vaCol_we, hm]; rfl⟩,
      fun c _ ⟨he, hce⟩ => ?_⟩
    rcases he with h' | h'
    · cases h'
    · cases h' with
      | cl _ _ _ _ =>
        rw [vaCol_comm, vaCol_cl] at hce
        have htrue : clLitTrue Φ α j r = true := by
          rw [clLitTrue_of_PL (α := α) hbV.2 hP]
          exact bnot_true_of (nodeModeOne_wh_last Φ α k p s t i hi) hm
        have := (clEdgeCol_zero_iff Φ α j r).2 htrue
        rw [this] at hce; simp at hce
      | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
      | we p' s' t' i' _ _ hp' ht' hi' hP' =>
        obtain ⟨rfl, rfl, rfl⟩ := port_unique Φ j r hbV.2 hp ht hP hp' ht' hP'
        have : i' = i := by omega
        subst this; rfl
  | ta p s d t hp hd ht ht' =>
    rw [vaCol_ta] at hcol
    have hm : nodeModeOne Φ α (.tr p s d t) = false := by
      cases h1 : nodeModeOne Φ α (.tr p s d t) <;> simp [h1] at hcol ⊢
    right; refine ⟨fun c hc hce => colAdj_modeZero_root_e2_uniq hk hc hbV hce
        ⟨Or.inl (.ta p s d t hp hd ht ht'), by rw [vaCol_ta, hm]; rfl⟩,
      fun c _ ⟨he, hce⟩ => ?_⟩
    rcases he with h' | h'
    · cases h' with
      | tb _ _ _ _ _ _ =>
        rw [vaCol_tb, nodeModeOne_tr_indep Φ α p s (depth Φ) t d t, hm] at hce; simp at hce
    · cases h' with
      | ta _ _ d' _ _ hd' _ _ => rw [hd, hd']
  | tb p s t hp ht ht' =>
    rw [vaCol_tb] at hcol
    have hm : nodeModeOne Φ α (.tr p s (depth Φ) t) = true := by
      cases h1 : nodeModeOne Φ α (.tr p s (depth Φ) t) <;> simp [h1] at hcol ⊢
    right; refine ⟨fun c _ ⟨he, hce⟩ => ?_, fun c _ ⟨he, _⟩ => ?_⟩
    · rcases he with h' | h'
      · cases h' with
        | tb _ _ _ _ _ _ => rfl
      · cases h' with
        | ta _ _ d _ _ hd _ _ =>
          subst hd; rw [vaCol_comm, vaCol_ta, hm] at hce; simp at hce
    · rcases he with h' | h'
      · cases h'
      · cases h'; rfl

theorem colAdj_e2_dichotomy {Φ : CNF3} {k : ℕ} (hk : 0 < k) {α : ℕ → Bool} {a b : VA}
    (haV : Valid Φ k a) (hbV : Valid Φ k b) (hab : colAdj Φ k α 1 a b) :
    (∃ n x y, a = .nd n x ∧ b = .nd n y ∧ x ≠ 0 ∧ y ≠ 0 ∧ ((x, y) ∈ g53E ∨ (y, x) ∈ g53E)) ∨
    ((∀ c, Valid Φ k c → colAdj Φ k α 1 a c → c = b) ∧
     (∀ c, Valid Φ k c → colAdj Φ k α 1 b c → c = a)) := by
  rcases hab.1 with h | h
  · rcases colAdj_e2_dichotomy_dir hk haV hbV h hab.2 with ⟨n, x, y, rfl, rfl, hx, hy, he⟩ | h2
    · exact Or.inl ⟨n, x, y, rfl, rfl, hx, hy, Or.inl he⟩
    · exact Or.inr h2
  · rcases colAdj_e2_dichotomy_dir hk hbV haV h ((vaCol_comm Φ α b a).trans hab.2) with
      ⟨n, x, y, rfl, rfl, hx, hy, he⟩ | h2
    · exact Or.inl ⟨n, y, x, rfl, rfl, hy, hx, Or.inr he⟩
    · exact Or.inr ⟨h2.2, h2.1⟩

theorem colAdj_e2_leaf {Φ : CNF3} {k : ℕ} (hk : 0 < k) {α : ℕ → Bool} {a b : VA}
    (haV : Valid Φ k a) (hbV : Valid Φ k b) (hab : colAdj Φ k α 1 a b) :
    (∀ c, Valid Φ k c → colAdj Φ k α 1 a c → c = b) ∨
    (∀ c, Valid Φ k c → colAdj Φ k α 1 b c → c = a) := by
  rcases colAdj_e2_dichotomy hk haV hbV hab with ⟨n, x, y, rfl, rfl, hx0, hy0, he⟩ | ⟨h1, _⟩
  · have hstep : ∀ u v, (u, v) ∈ g53E → g53Col (nodeModeOne Φ α n) u v = 1 →
        (∀ c, Valid Φ k c → colAdj Φ k α 1 (.nd n u) c → c = .nd n v) ∨
        (∀ c, Valid Φ k c → colAdj Φ k α 1 (.nd n v) c → c = .nd n u) := by
      intro u v huv hc
      obtain ⟨hu0, hv0, hl | hl⟩ := g53Col_e2_leaf (nodeModeOne Φ α n) (u, v) huv hc
      · left; intro c _ hcu
        obtain ⟨o', rfl, hm⟩ := colAdj_nd_pos hu0 hcu
        rw [hl, List.mem_singleton] at hm; rw [hm]
      · right; intro c _ hcv
        obtain ⟨o', rfl, hm⟩ := colAdj_nd_pos hv0 hcv
        rw [hl, List.mem_singleton] at hm; rw [hm]
    rcases he with h | h
    · have hc := hab.2; rw [vaCol_node Φ α n x y h] at hc
      exact hstep x y h hc
    · have hc := (vaCol_comm Φ α (.nd n y) (.nd n x)).trans hab.2
      rw [vaCol_node Φ α n y x h] at hc
      exact (hstep y x h hc).symm
  · exact Or.inl h1

/-! ### Conditions (3) and (4): `E₃` is a matching and `min(deg_{E₂}) = 0` -/

theorem colAdj_e3_props_dir {Φ : CNF3} {k : ℕ} (hk : 0 < k) {α : ℕ → Bool}
    (hα : ∀ C ∈ Φ, ∃ l ∈ C.lits, α l.1 = l.2) {a b : VA}
    (haV : Valid Φ k a) (hbV : Valid Φ k b) (h : AE Φ k a b) (hcol : vaCol Φ α a b = 2) :
    ((∀ c, Valid Φ k c → colAdj Φ k α 2 a c → c = b) ∧
     (∀ c, Valid Φ k c → colAdj Φ k α 2 b c → c = a)) ∧
    ((∀ c, Valid Φ k c → ¬colAdj Φ k α 1 a c) ∨
     (∀ c, Valid Φ k c → ¬colAdj Φ k α 1 b c)) := by
  cases h with
  | cl j r hj hr =>
    rw [vaCol_cl] at hcol
    have hlt : clLitTrue Φ α j r = false := by
      cases h1 : clLitTrue Φ α j r
      · rfl
      · have := (clEdgeCol_zero_iff Φ α j r).2 h1; rw [this] at hcol; simp at hcol
    refine ⟨⟨fun c _ ⟨he, hce⟩ => ?_, fun c _ ⟨he, hce⟩ => ?_⟩, Or.inr fun c _ ⟨he, hce⟩ => ?_⟩
    · rcases he with h' | h'
      · cases h' with
        | cl _ r' _ hr' =>
          rw [vaCol_cl] at hce
          rw [clEdgeCol_two_uniq hα hj hr' hr hce hcol]
      · cases h'
    · rcases he with h' | h'
      · cases h'
      · cases h' with
        | cl _ _ _ _ => rfl
        | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
        | we _ _ _ _ _ _ _ _ _ _ =>
          rw [vaCol_comm, vaCol_we] at hce; split_ifs at hce <;> simp at hce
    · rcases he with h' | h'
      · cases h'
      · cases h' with
        | cl _ _ _ _ => rw [vaCol_comm, vaCol_cl, hcol] at hce; simp at hce
        | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
        | we p s t i _ _ _ _ hi hP =>
          rw [vaCol_comm, vaCol_we, nodeModeOne_wh_last Φ α k p s t i hi,
            ← clLitTrue_of_PL (α := α) hr hP, hlt] at hce
          simp at hce
  | hubT p hp =>
    rw [vaCol_hubT] at hcol
    have hm : nodeModeOne Φ α (.tr p true 0 0) = false := by
      cases h1 : nodeModeOne Φ α (.tr p true 0 0) <;> simp [h1] at hcol ⊢
    refine ⟨⟨fun c _ hce => colAdj_modeZero_root_e3_uniq hk hm hce
        ⟨Or.inl (.hubT p hp), by rw [vaCol_hubT, hm]; rfl⟩,
      fun c _ ⟨he, hce⟩ => ?_⟩, Or.inr fun c _ ⟨he, hce⟩ => ?_⟩
    · rcases he with h' | h'
      · cases h' with
        | hubF _ _ =>
          rw [vaCol_hubF] at hce
          have hmF : nodeModeOne Φ α (.tr p false 0 0) = true :=
            bnot_true_of (nodeModeOne_hub_opp Φ α p) hm
          simp [hmF] at hce
      · cases h' with
        | hubT _ _ => rfl
    · rcases he with h' | h'
      · cases h' with
        | hubF _ _ => rw [vaCol_hubF] at hce; split_ifs at hce <;> simp at hce
      · cases h' with
        | hubT _ _ => rw [vaCol_comm, vaCol_hubT] at hce; split_ifs at hce <;> simp at hce
  | hubF p hp =>
    rw [vaCol_hubF] at hcol
    have hm : nodeModeOne Φ α (.tr p false 0 0) = false := by
      cases h1 : nodeModeOne Φ α (.tr p false 0 0) <;> simp [h1] at hcol ⊢
    refine ⟨⟨fun c _ ⟨he, hce⟩ => ?_, fun c _ hce => colAdj_modeZero_root_e3_uniq hk hm hce
        ⟨Or.inr (.hubF p hp), by rw [vaCol_comm, vaCol_hubF, hm]; rfl⟩⟩,
      Or.inl fun c _ ⟨he, hce⟩ => ?_⟩
    · rcases he with h' | h'
      · cases h' with
        | hubF _ _ => rfl
      · cases h' with
        | hubT _ _ =>
          rw [vaCol_comm, vaCol_hubT, nodeModeOne_hub_opp, hm] at hce; simp at hce
    · rcases he with h' | h'
      · cases h' with
        | hubF _ _ => rw [vaCol_hubF] at hce; split_ifs at hce <;> simp at hce
      · cases h' with
        | hubT _ _ => rw [vaCol_comm, vaCol_hubT] at hce; split_ifs at hce <;> simp at hce
  | node n x y hn hab =>
    rw [vaCol_node Φ α n x y hab] at hcol
    have hy0 : y ≠ 0 := by have := (g53E_valid _ hab).2.2; omega
    have hx_le : x ≤ 20 := (g53E_valid _ hab).1
    have hy_le : y ≤ 20 := (g53E_valid _ hab).2.1
    refine ⟨⟨fun c _ hc => ?_, fun c _ hc => ?_⟩, ?_⟩
    · by_cases hx0 : x = 0
      · subst hx0
        have hm : nodeModeOne Φ α n = true := by
          cases h1 : nodeModeOne Φ α n
          · rw [h1] at hcol; exact absurd rfl (g53Col_e3_modeZero_ne_zero (0, y) hab hcol).1
          · rfl
        rw [(g53E_zero_left y).1 hab]
        exact colAdj_modeOne_root_e3 hk hm hc
      · obtain ⟨o', rfl, hm'⟩ := colAdj_nd_pos hx0 hc
        have hmy : y ∈ g53ColNb (nodeModeOne Φ α n) 2 x :=
          (mem_g53ColNb _ _ _ _).2 ⟨Or.inl hab, hcol⟩
        rw [g53Col_e3_matching _ x (List.mem_range.2 (by omega)) o' hm' y hmy]
    · obtain ⟨o', rfl, hm'⟩ := colAdj_nd_pos hy0 hc
      have hmx : x ∈ g53ColNb (nodeModeOne Φ α n) 2 y :=
        (mem_g53ColNb _ _ _ _).2 ⟨Or.inr hab, (g53Col_comm _ y x).trans hcol⟩
      rw [g53Col_e3_matching _ y (List.mem_range.2 (by omega)) o' hm' x hmx]
    · by_cases hx0 : x = 0
      · subst hx0
        have hm : nodeModeOne Φ α n = true := by
          cases h1 : nodeModeOne Φ α n
          · rw [h1] at hcol; exact absurd rfl (g53Col_e3_modeZero_ne_zero (0, y) hab hcol).1
          · rfl
        exact Or.inl fun c _ hc => colAdj_modeOne_root_no_e2 hk hm hc
      · rcases g53Col_e3_cond4 (nodeModeOne Φ α n) (x, y) hab hcol with hnx | hny
        · left; intro c _ hc
          obtain ⟨o', -, hm'⟩ := colAdj_nd_pos hx0 hc
          rw [hnx] at hm'; exact List.not_mem_nil hm'
        · right; intro c _ hc
          obtain ⟨o', -, hm'⟩ := colAdj_nd_pos hy0 hc
          rw [hny] at hm'; exact List.not_mem_nil hm'
  | jr _ _ _ _ _ _ _ => rw [vaCol_jr] at hcol; split_ifs at hcol <;> simp at hcol
  | jz p s d x b hp hd hx hb =>
    rw [vaCol_jz] at hcol
    have hm : nodeModeOne Φ α (.tr p s d x) = true := by
      cases h1 : nodeModeOne Φ α (.tr p s d x) <;> simp [h1] at hcol ⊢
    have hb1 : b = 1 := by
      rw [hm] at hcol
      by_cases h0 : b = 0
      · simp [h0] at hcol
      · omega
    subst hb1
    refine ⟨⟨fun c _ ⟨he, hce⟩ => ?_, fun c _ ⟨he, hce⟩ => ?_⟩, Or.inr fun c _ ⟨he, hce⟩ => ?_⟩
    · rcases he with h' | h'
      · cases h' with
        | jz _ _ _ _ b' _ _ _ hb' =>
          rw [vaCol_jz, hm] at hce
          by_cases h0 : b' = 0
          · simp [h0] at hce
          · have : b' = 1 := by omega
            subst this; rfl
      · cases h' with
        | jr _ _ _ _ _ _ _ => rw [vaCol_comm, vaCol_jr, hm] at hce; simp at hce
    · rcases he with h' | h'
      · cases h' with
        | jf _ _ _ _ _ y _ _ _ _ _ =>
          rw [vaCol_jf, nodeModeOne_tr_indep Φ α p s (d + 1) y d x, hm] at hce; simp at hce
      · cases h' with
        | jz _ _ _ _ _ _ _ _ _ => rfl
    · rcases he with h' | h'
      · cases h' with
        | jf _ _ _ _ _ _ _ _ _ _ _ => rw [vaCol_jf] at hce; split_ifs at hce <;> simp at hce
      · cases h' with
        | jz _ _ _ _ _ _ _ _ _ => rw [vaCol_comm, vaCol_jz, hm] at hce; simp at hce
  | jf p s d x b y hp hd hx hb hy =>
    rw [vaCol_jf] at hcol
    have hm : nodeModeOne Φ α (.tr p s (d + 1) y) = false := by
      cases h1 : nodeModeOne Φ α (.tr p s (d + 1) y) <;> simp [h1] at hcol ⊢
    refine ⟨⟨fun c _ ⟨he, hce⟩ => ?_, fun c _ hce => colAdj_modeZero_root_e3_uniq hk hm hce
        ⟨Or.inr (.jf p s d x b y hp hd hx hb hy), by rw [vaCol_comm, vaCol_jf, hm]; rfl⟩⟩,
      Or.inl fun c _ ⟨he, hce⟩ => ?_⟩
    · rcases he with h' | h'
      · cases h' with
        | jf _ _ _ _ _ y' _ _ _ _ hy' => rw [hy, hy']
      · cases h' with
        | jz _ _ _ _ _ _ _ _ _ =>
          rw [vaCol_comm, vaCol_jz, nodeModeOne_tr_indep Φ α p s d x (d + 1) y, hm] at hce
          simp at hce
    · rcases he with h' | h'
      · cases h' with
        | jf _ _ _ _ _ _ _ _ _ _ _ => rw [vaCol_jf] at hce; split_ifs at hce <;> simp at hce
      · cases h' with
        | jz _ _ _ _ _ _ _ _ _ =>
          rw [vaCol_comm, vaCol_jz, nodeModeOne_tr_indep Φ α p s d x (d + 1) y, hm] at hce
          simp at hce
  | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
  | wl _ _ _ _ _ _ _ _ => rw [vaCol_wl] at hcol; split_ifs at hcol <;> simp at hcol
  | wu p s t i hp ht hi =>
    rw [vaCol_wu] at hcol
    have hm : nodeModeOne Φ α (.wh p s t i) = false := by
      cases h1 : nodeModeOne Φ α (.wh p s t i) <;> simp [h1] at hcol ⊢
    refine ⟨⟨fun c _ ⟨he, hce⟩ => ?_, fun c _ hce => colAdj_modeZero_root_e3_uniq hk hm hce
        ⟨Or.inr (.wu p s t i hp ht hi), by rw [vaCol_comm, vaCol_wu, hm]; rfl⟩⟩,
      Or.inl fun c _ ⟨he, hce⟩ => ?_⟩
    · rcases he with h' | h'
      · cases h' with
        | wu _ _ _ _ _ _ _ => rfl
      · cases h' with
        | wl _ _ _ _ _ _ _ _ => rw [vaCol_comm, vaCol_wl] at hce; split_ifs at hce <;> simp at hce
        | wh _ _ _ _ _ _ _ => rw [vaCol_comm, vaCol_wh] at hce; split_ifs at hce <;> simp at hce
    · rcases he with h' | h'
      · cases h' with
        | wu _ _ _ _ _ _ _ => rw [vaCol_wu] at hce; split_ifs at hce <;> simp at hce
      · cases h' with
        | wl _ _ d _ _ _ _ _ =>
          rw [vaCol_comm, vaCol_wl] at hce
          have hm' : nodeModeOne Φ α (.tr p s d t) = true :=
            bnot_true_of (nodeModeOne_wh_zero Φ α p s d t) hm
          simp [hm'] at hce
        | wh _ _ _ i' _ _ _ =>
          rw [vaCol_comm, vaCol_wh] at hce
          have hm' : nodeModeOne Φ α (.wh p s t i') = true :=
            bnot_true_of (nodeModeOne_wh_succ Φ α p s t i') hm
          simp [hm'] at hce
  | wh _ _ _ _ _ _ _ => rw [vaCol_wh] at hcol; split_ifs at hcol <;> simp at hcol
  | we _ _ _ _ _ _ _ _ _ _ => rw [vaCol_we] at hcol; split_ifs at hcol <;> simp at hcol
  | ta _ _ _ _ _ _ _ _ => rw [vaCol_ta] at hcol; split_ifs at hcol <;> simp at hcol
  | tb _ _ _ _ _ _ => rw [vaCol_tb] at hcol; split_ifs at hcol <;> simp at hcol

theorem colAdj_e3_props {Φ : CNF3} {k : ℕ} (hk : 0 < k) {α : ℕ → Bool}
    (hα : ∀ C ∈ Φ, ∃ l ∈ C.lits, α l.1 = l.2) {a b : VA}
    (haV : Valid Φ k a) (hbV : Valid Φ k b) (hab : colAdj Φ k α 2 a b) :
    ((∀ c, Valid Φ k c → colAdj Φ k α 2 a c → c = b) ∧
     (∀ c, Valid Φ k c → colAdj Φ k α 2 b c → c = a)) ∧
    ((∀ c, Valid Φ k c → ¬colAdj Φ k α 1 a c) ∨
     (∀ c, Valid Φ k c → ¬colAdj Φ k α 1 b c)) := by
  rcases hab.1 with h | h
  · exact colAdj_e3_props_dir hk hα haV hbV h hab.2
  · obtain ⟨⟨h1, h2⟩, h3⟩ := colAdj_e3_props_dir hk hα hbV haV h ((vaCol_comm Φ α b a).trans hab.2)
    exact ⟨⟨h2, h1⟩, h3.symm⟩

/-! ### Main completeness theorem: `Sat Φ → ∃ c, IsGoodPartition (GG Φ k) c` -/

theorem GG_goodPartition_of_sat (Φ : CNF3) (k : ℕ) (hk : 0 < k) (hSat : Sat Φ) :
    ∃ c, IsGoodPartition (GG Φ k) c := by
  obtain ⟨α, hα⟩ := hSat
  refine ⟨gcol Φ k α, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · -- Condition (1): `E₁` is a star forest
    refine isStarForest_of_noP4 (noP4_of_edge_leaf fun a b hab => ?_)
    rw [colourClass_gcol_adj] at hab
    rcases colAdj_e1_leaf hk (dec_spec Φ k a.1 a.2).1 (dec_spec Φ k b.1 b.2).1 hab with ha | hb
    · left; intro c hc
      rw [colourClass_gcol_adj] at hc
      exact dec_inj Φ k (ha _ (dec_spec Φ k c.1 c.2).1 hc)
    · right; intro c hc
      rw [colourClass_gcol_adj] at hc
      exact dec_inj Φ k (hb _ (dec_spec Φ k c.1 c.2).1 hc)
  · -- Condition (2a): `E₂` is a star forest
    refine isStarForest_of_noP4 (noP4_of_edge_leaf fun a b hab => ?_)
    rw [colourClass_gcol_adj] at hab
    rcases colAdj_e2_leaf hk (dec_spec Φ k a.1 a.2).1 (dec_spec Φ k b.1 b.2).1 hab with ha | hb
    · left; intro c hc
      rw [colourClass_gcol_adj] at hc
      exact dec_inj Φ k (ha _ (dec_spec Φ k c.1 c.2).1 hc)
    · right; intro c hc
      rw [colourClass_gcol_adj] at hc
      exact dec_inj Φ k (hb _ (dec_spec Φ k c.1 c.2).1 hc)
  · -- Condition (2b): `E₂` leaf rule
    intro x y hxy h2
    obtain ⟨u, v, hu, hv, huv⟩ := Set.one_lt_encard_iff.1 (lt_of_lt_of_le (by norm_num) h2)
    rw [SimpleGraph.mem_neighborSet, colourClass_gcol_adj] at hu hv
    rw [colourClass_gcol_adj] at hxy
    have hxV := (dec_spec Φ k x.1 x.2).1
    have hyV := (dec_spec Φ k y.1 y.2).1
    rcases colAdj_e2_dichotomy hk hxV hyV hxy with ⟨n, ox, oy, hxEq, hyEq, hox0, hoy0, he⟩ | ⟨_, hy1⟩
    · -- Both `x` and `y` are strictly internal to `G₅₃` node `n`!
      rw [hxEq] at hxV
      rw [hyEq] at hyV
      rw [hyEq] at hu hv
      obtain ⟨ou, huEq, hmu⟩ := colAdj_nd_pos hoy0 hu
      obtain ⟨ov, hvEq, hmv⟩ := colAdj_nd_pos hoy0 hv
      have houv : ou ≠ ov := fun h => huv (dec_inj Φ k (by rw [huEq, hvEq, h]))
      have hlen2 : 2 ≤ (g53ColNb (nodeModeOne Φ α n) 1 oy).length := by
        rcases hL : g53ColNb (nodeModeOne Φ α n) 1 oy with _ | ⟨a, _ | ⟨b, _⟩⟩
        · rw [hL] at hmu; simp at hmu
        · rw [hL] at hmu hmv; simp only [List.mem_singleton] at hmu hmv
          exact absurd (hmu.trans hmv.symm) houv
        · simp
      have hxyNb : oy ∈ g53ColNb (nodeModeOne Φ α n) 1 ox := by
        rw [hxEq, hyEq] at hxy
        exact (mem_g53ColNb _ _ _ _).2 ⟨he, by
          rcases he with h | h
          · rw [← vaCol_node Φ α n ox oy h]; exact hxy.2
          · rw [g53Col_comm, ← vaCol_node Φ α n oy ox h, vaCol_comm]; exact hxy.2⟩
      have hox0_e1 := g53Col_e2_rule (nodeModeOne Φ α n) ox
        (List.mem_range.2 (by have := hxV.2; omega))
        oy hxyNb hlen2
      refine Set.eq_empty_iff_forall_notMem.2 fun w hw => ?_
      rw [SimpleGraph.mem_neighborSet, colourClass_gcol_adj, hxEq] at hw
      obtain ⟨ow, -, hmw⟩ := colAdj_nd_pos hox0 hw
      rw [hox0_e1] at hmw
      exact List.not_mem_nil hmw
    · -- `y` has at most one `E₂`-neighbour, contradicting `u ≠ v`!
      have e1 := hy1 _ (dec_spec Φ k u.1 u.2).1 hu
      have e2 := hy1 _ (dec_spec Φ k v.1 v.2).1 hv
      exact absurd (dec_inj Φ k (e1.trans e2.symm)) huv
  · -- Condition (3): `E₃` is a matching
    intro x a ha b hb
    rw [SimpleGraph.mem_neighborSet, colourClass_gcol_adj] at ha hb
    have h1 := (colAdj_e3_props hk hα (dec_spec Φ k x.1 x.2).1 (dec_spec Φ k a.1 a.2).1 ha).1.1
    exact dec_inj Φ k (h1 _ (dec_spec Φ k b.1 b.2).1 hb).symm
  · -- Condition (4): every `E₃`-edge has an endpoint with `deg_{E₂} = 0`
    intro u v huv
    rw [colourClass_gcol_adj] at huv
    rcases (colAdj_e3_props hk hα (dec_spec Φ k u.1 u.2).1 (dec_spec Φ k v.1 v.2).1 huv).2 with
      hu | hv
    · left
      refine Set.eq_empty_iff_forall_notMem.2 fun w hw => ?_
      rw [SimpleGraph.mem_neighborSet, colourClass_gcol_adj] at hw
      exact hu _ (dec_spec Φ k w.1 w.2).1 hw
    · right
      refine Set.eq_empty_iff_forall_notMem.2 fun w hw => ?_
      rw [SimpleGraph.mem_neighborSet, colourClass_gcol_adj] at hw
      exact hv _ (dec_spec Φ k w.1 w.2).1 hw

end ReadabilityThreeBipartiteNpComplete.Red
