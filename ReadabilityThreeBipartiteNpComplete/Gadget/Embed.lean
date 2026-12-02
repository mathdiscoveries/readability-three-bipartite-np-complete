/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Gadget.Graph

set_option autoImplicit false

/-! Gadget embeddings in `G(Φ)` for `k ≥ 1`: every `G₅₃` node is an `IsG53Node`, every fan-out
junction is an `IsFanout`, and every hub, wire and clause vertex has its exact `neighborSet`. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete.Red

open ReadabilityThreeBipartiteNpComplete SimpleGraph

theorem valid_nd {Φ : CNF3} {k : ℕ} {n : NA} {o : ℕ} (hn : NValid Φ k n) (ho : o ≤ 20) :
    Valid Φ k (.nd n o) := ⟨hn, ho⟩

theorem valid_q {Φ : CNF3} {k j : ℕ} (hj : j < Φ.length) :
    Valid Φ k (.q j) := hj

theorem valid_port {Φ : CNF3} {k j r : ℕ} (hj : j < Φ.length) (hr : r < 3) :
    Valid Φ k (.port j r) := ⟨hj, hr⟩

theorem valid_f0 {Φ : CNF3} {k p : ℕ} (hp : p < nvar Φ) :
    Valid Φ k (.f0 p) := hp

theorem valid_z {Φ : CNF3} {k p : ℕ} {s : Bool} {d x : ℕ}
    (hp : p < nvar Φ) (hd : d < depth Φ) (hx : x < 2 ^ d) :
    Valid Φ k (.z p s d x) := ⟨hp, hd, hx⟩

theorem valid_f {Φ : CNF3} {k p : ℕ} {s : Bool} {d x b : ℕ}
    (hp : p < nvar Φ) (hd : d < depth Φ) (hx : x < 2 ^ d) (hb : b ≤ 1) :
    Valid Φ k (.f p s d x b) := ⟨hp, hd, hx, hb⟩

theorem valid_u {Φ : CNF3} {k p : ℕ} {s : Bool} {t i : ℕ}
    (hp : p < nvar Φ) (ht : t < np Φ p s) (hi : i < 2 * k) :
    Valid Φ k (.u p s t i) := ⟨hp, ht, hi⟩

theorem nvalid_tr {Φ : CNF3} {k p : ℕ} {s : Bool} {d x : ℕ}
    (hp : p < nvar Φ) (hd : d ≤ depth Φ) (hx : x < 2 ^ d) :
    NValid Φ k (.tr p s d x) := ⟨hp, hd, hx⟩

theorem nvalid_wh {Φ : CNF3} {k p : ℕ} {s : Bool} {t i : ℕ}
    (hp : p < nvar Φ) (ht : t < np Φ p s) (hi : i < 2 * k) :
    NValid Φ k (.wh p s t i) := ⟨hp, ht, hi⟩

/-! ### `G₅₃` embeddings -/

/-- Every index of `Fin (G53.n + 1)` is at most `20`. -/
theorem g53Emb_le (o : Fin (G53.n + 1)) : o.1 ≤ 20 := by
  have h := o.2
  simp only [G53_n] at h
  omega

/-- Embed the 21-vertex tree `G₅₃` onto node `n` of `GG Φ k`. -/
def g53Emb (Φ : CNF3) (k : ℕ) (n : NA) (hn : NValid Φ k n) :
    Fin (G53.n + 1) → Fin (gadgetCode Φ k).1 :=
  fun o => vfin Φ k (.nd n o.1) (valid_nd hn (g53Emb_le o))

theorem g53Emb_zero (Φ : CNF3) (k : ℕ) (n : NA) (hn : NValid Φ k n) :
    g53Emb Φ k n hn 0 = vfin Φ k (.nd n 0) (valid_nd hn (by omega)) := rfl

theorem mem_range_g53Emb (Φ : CNF3) (k : ℕ) (n : NA) (hn : NValid Φ k n)
    (w : Fin (gadgetCode Φ k).1) :
    w ∈ Set.range (g53Emb Φ k n hn) ↔ ∃ o ≤ 20, dec Φ k w.1 = .nd n o := by
  constructor
  · rintro ⟨i, rfl⟩
    refine ⟨i.1, g53Emb_le i, dec_vfin ..⟩
  · rintro ⟨o, ho, hdec⟩
    refine ⟨⟨o, by rw [G53_n]; omega⟩, ?_⟩
    rw [g53Emb, ← vfin_dec Φ k w]
    exact (vfin_inj Φ k _ _).2 hdec.symm

theorem g53Emb_attached (Φ : CNF3) (k : ℕ) (n : NA) (hn : NValid Φ k n) :
    IsAttached (GG Φ k) G53 (g53Emb Φ k n hn) where
  injective a b h := by
    have := (vfin_inj Φ k _ _).1 h
    injection this with _ ho
    exact Fin.ext ho
  adj_iff a b := by
    rw [g53Emb, g53Emb, gg_adj_vfin, RTree.graph, edgeGraph, SimpleGraph.fromRel_adj, G53_edges]
    constructor
    · rintro ⟨-, h | h⟩
      · exact Or.inl (.node n a.1 b.1 hn h)
      · exact Or.inr (.node n b.1 a.1 hn h)
    · rintro (h | h)
      · generalize ha : a.1 = a' at h ⊢
        generalize hb : b.1 = b' at h ⊢
        cases h with
        | node _ _ _ _ hab =>
          have hlt := (g53E_valid _ hab).2.2
          exact ⟨fun heq => by have := congrArg Fin.val heq; omega, Or.inl hab⟩
      · generalize ha : a.1 = a' at h ⊢
        generalize hb : b.1 = b' at h ⊢
        cases h with
        | node _ _ _ _ hab =>
          have hlt := (g53E_valid _ hab).2.2
          exact ⟨fun heq => by have := congrArg Fin.val heq; omega, Or.inr hab⟩
  closed i hi w hw := by
    have hdec := (gg_adj_iff Φ k (g53Emb Φ k n hn i) w).1 hw
    rw [g53Emb, dec_vfin] at hdec
    have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
    rw [mem_range_g53Emb]
    generalize hβ : dec Φ k w.1 = β at hdec ⊢
    generalize ho : i.1 = o at hdec
    rcases hdec with h | h
    · cases h with
      | node _ _ b _ hab => exact ⟨b, (g53E_valid _ hab).2.1, rfl⟩
      | _ => exact absurd ho hi0
    · cases h with
      | node _ a _ _ hab => exact ⟨a, (g53E_valid _ hab).1, rfl⟩
      | _ => exact absurd ho hi0

/-! ### Symmetry helpers for `IsG53Node` and `ModeOne` -/

theorem isG53Node_symm {V : Type*} {G : SimpleGraph V} {φ : Fin (G53.n + 1) → V} {e₁ e₂ : V}
    (h : IsG53Node G φ e₁ e₂) : IsG53Node G φ e₂ e₁ :=
  ⟨h.1, h.2.1.symm, by rw [h.2.2, Set.pair_comm]⟩

theorem modeOne_symm {V : Type*} {G : SimpleGraph V} {c : Sym2 V → Fin 3} {g e₁ e₂ : V}
    (h : ModeOne G c g e₁ e₂) : ModeOne G c g e₂ e₁ :=
  ⟨h.2, h.1⟩

/-! ### Generic `neighborSet` and `IsG53Node` builders -/

theorem neighborSet_pair_vfin {Φ : CNF3} {k : ℕ} {α β₁ β₂ : VA}
    (hα : Valid Φ k α) (hβ₁ : Valid Φ k β₁) (hβ₂ : Valid Φ k β₂)
    (h : ∀ β, Valid Φ k β → ((AE Φ k α β ∨ AE Φ k β α) ↔ β = β₁ ∨ β = β₂)) :
    (GG Φ k).neighborSet (vfin Φ k α hα) = {vfin Φ k β₁ hβ₁, vfin Φ k β₂ hβ₂} := by
  ext w
  rw [SimpleGraph.mem_neighborSet, gg_adj_iff, dec_vfin, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hwV := (dec_spec Φ k w.1 w.2).1
  rw [h (dec Φ k w.1) hwV]
  constructor
  · rintro (heq | heq)
    · left; rw [← vfin_dec Φ k w]; exact (vfin_inj Φ k _ _).2 heq
    · right; rw [← vfin_dec Φ k w]; exact (vfin_inj Φ k _ _).2 heq
  · rintro (rfl | rfl)
    · left; exact dec_vfin ..
    · right; exact dec_vfin ..

theorem neighborSet_triple_vfin {Φ : CNF3} {k : ℕ} {α β₁ β₂ β₃ : VA}
    (hα : Valid Φ k α) (hβ₁ : Valid Φ k β₁) (hβ₂ : Valid Φ k β₂) (hβ₃ : Valid Φ k β₃)
    (h : ∀ β, Valid Φ k β → ((AE Φ k α β ∨ AE Φ k β α) ↔ β = β₁ ∨ β = β₂ ∨ β = β₃)) :
    (GG Φ k).neighborSet (vfin Φ k α hα) =
      {vfin Φ k β₁ hβ₁, vfin Φ k β₂ hβ₂, vfin Φ k β₃ hβ₃} := by
  ext w
  rw [SimpleGraph.mem_neighborSet, gg_adj_iff, dec_vfin, Set.mem_insert_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  have hwV := (dec_spec Φ k w.1 w.2).1
  rw [h (dec Φ k w.1) hwV]
  constructor
  · rintro (heq | heq | heq)
    · left; rw [← vfin_dec Φ k w]; exact (vfin_inj Φ k _ _).2 heq
    · right; left; rw [← vfin_dec Φ k w]; exact (vfin_inj Φ k _ _).2 heq
    · right; right; rw [← vfin_dec Φ k w]; exact (vfin_inj Φ k _ _).2 heq
  · rintro (rfl | rfl | rfl)
    · left; exact dec_vfin ..
    · right; left; exact dec_vfin ..
    · right; right; exact dec_vfin ..

theorem isG53Node_of_out {Φ : CNF3} {k : ℕ} {n : NA} (hn : NValid Φ k n)
    {β₁ β₂ : VA} (hβ₁ : Valid Φ k β₁) (hβ₂ : Valid Φ k β₂) (hne : β₁ ≠ β₂)
    (h : ∀ β, Valid Φ k β →
      (((AE Φ k (.nd n 0) β ∨ AE Φ k β (.nd n 0)) ∧ ¬∃ o ≤ 20, β = .nd n o) ↔
        β = β₁ ∨ β = β₂)) :
    IsG53Node (GG Φ k) (g53Emb Φ k n hn) (vfin Φ k β₁ hβ₁) (vfin Φ k β₂ hβ₂) := by
  refine ⟨g53Emb_attached Φ k n hn, fun heq => hne ((vfin_inj Φ k hβ₁ hβ₂).1 heq), ?_⟩
  ext w
  rw [Set.mem_sdiff, SimpleGraph.mem_neighborSet, gg_adj_iff, g53Emb_zero, dec_vfin,
    mem_range_g53Emb, Set.mem_insert_iff, Set.mem_singleton_iff]
  have hwV := (dec_spec Φ k w.1 w.2).1
  rw [h (dec Φ k w.1) hwV]
  constructor
  · rintro (heq | heq)
    · left; rw [← vfin_dec Φ k w]; exact (vfin_inj Φ k _ _).2 heq
    · right; rw [← vfin_dec Φ k w]; exact (vfin_inj Φ k _ _).2 heq
  · rintro (rfl | rfl)
    · left; exact dec_vfin ..
    · right; exact dec_vfin ..

/-! ### Exact `neighborSet` equations for non-`G₅₃` vertices -/

theorem neighborSet_q (Φ : CNF3) (k j : ℕ) (hj : j < Φ.length) :
    (GG Φ k).neighborSet (vfin Φ k (.q j) (valid_q hj)) =
      {vfin Φ k (.port j 0) (valid_port hj (by omega)),
       vfin Φ k (.port j 1) (valid_port hj (by omega)),
       vfin Φ k (.port j 2) (valid_port hj (by omega))} := by
  refine neighborSet_triple_vfin _ _ _ _ fun β _ => ?_
  constructor
  · rintro (h | h)
    · cases h with
      | cl _ r _ hr =>
        have : r = 0 ∨ r = 1 ∨ r = 2 := by omega
        rcases this with rfl | rfl | rfl <;> simp
    · cases h
  · rintro (rfl | rfl | rfl)
    · exact Or.inl (.cl j 0 hj (by omega))
    · exact Or.inl (.cl j 1 hj (by omega))
    · exact Or.inl (.cl j 2 hj (by omega))

theorem neighborSet_port (Φ : CNF3) (k : ℕ) (hk : 0 < k) (j r p : ℕ) (s : Bool) (t : ℕ)
    (hj : j < Φ.length) (hr : r < 3) (hp : p < nvar Φ) (ht : t < np Φ p s)
    (hP : (PL Φ p s)[t]? = some (4 * j + 1 + r)) :
    (GG Φ k).neighborSet (vfin Φ k (.port j r) (valid_port hj hr)) =
      {vfin Φ k (.q j) (valid_q hj),
       g53Emb Φ k (.wh p s t (2 * k - 1)) (nvalid_wh hp ht (by omega)) 0} := by
  rw [g53Emb_zero]
  refine neighborSet_pair_vfin _ _ _ fun β _ => ?_
  constructor
  · rintro (h | h)
    · cases h
    · cases h with
      | cl _ _ _ _ => exact Or.inl rfl
      | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
      | we p' s' t' i' _ _ hp' ht' hi' hP' =>
        obtain ⟨rfl, rfl, rfl⟩ := port_unique Φ j r hr hp ht hP hp' ht' hP'
        have hi : i' = 2 * k - 1 := by omega
        subst hi; exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact Or.inr (.cl j r hj hr)
    · exact Or.inr (.we p s t (2 * k - 1) j r hp ht (by omega) hP)

theorem neighborSet_f0 (Φ : CNF3) (k p : ℕ) (hp : p < nvar Φ) :
    (GG Φ k).neighborSet (vfin Φ k (.f0 p) (valid_f0 hp)) =
      {g53Emb Φ k (.tr p true 0 0) (nvalid_tr hp (Nat.zero_le _) (by simp)) 0,
       g53Emb Φ k (.tr p false 0 0) (nvalid_tr hp (Nat.zero_le _) (by simp)) 0} := by
  rw [g53Emb_zero, g53Emb_zero]
  refine neighborSet_pair_vfin _ _ _ fun β _ => ?_
  constructor
  · rintro (h | h) <;> cases h <;> simp
  · rintro (rfl | rfl)
    · exact Or.inr (.hubT p hp)
    · exact Or.inl (.hubF p hp)

theorem neighborSet_z (Φ : CNF3) (k p : ℕ) (s : Bool) (d x : ℕ)
    (hp : p < nvar Φ) (hd : d < depth Φ) (hx : x < 2 ^ d) :
    (GG Φ k).neighborSet (vfin Φ k (.z p s d x) (valid_z hp hd hx)) =
      {g53Emb Φ k (.tr p s d x) (nvalid_tr hp hd.le hx) 0,
       vfin Φ k (.f p s d x 0) (valid_f hp hd hx (by omega)),
       vfin Φ k (.f p s d x 1) (valid_f hp hd hx le_rfl)} := by
  rw [g53Emb_zero]
  refine neighborSet_triple_vfin _ _ _ _ fun β _ => ?_
  constructor
  · rintro (h | h)
    · cases h with
      | jz _ _ _ _ b _ _ _ hb =>
        have : b = 0 ∨ b = 1 := by omega
        rcases this with rfl | rfl <;> simp
    · cases h; exact Or.inl rfl
  · rintro (rfl | rfl | rfl)
    · exact Or.inr (.jr p s d x hp hd hx)
    · exact Or.inl (.jz p s d x 0 hp hd hx (by omega))
    · exact Or.inl (.jz p s d x 1 hp hd hx le_rfl)

theorem neighborSet_f (Φ : CNF3) (k p : ℕ) (s : Bool) (d x b : ℕ)
    (hp : p < nvar Φ) (hd : d < depth Φ) (hx : x < 2 ^ d) (hb : b ≤ 1) :
    (GG Φ k).neighborSet (vfin Φ k (.f p s d x b) (valid_f hp hd hx hb)) =
      {vfin Φ k (.z p s d x) (valid_z hp hd hx),
       g53Emb Φ k (.tr p s (d + 1) (2 * x + b)) (nvalid_tr hp hd (by rw [pow_succ_two]; omega)) 0} := by
  rw [g53Emb_zero]
  refine neighborSet_pair_vfin _ _ _ fun β _ => ?_
  constructor
  · rintro (h | h)
    · cases h with
      | jf _ _ _ _ _ y _ _ _ _ hy => subst hy; exact Or.inr rfl
    · cases h; exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact Or.inr (.jz p s d x b hp hd hx hb)
    · exact Or.inl (.jf p s d x b (2 * x + b) hp hd hx hb rfl)

theorem neighborSet_u0 (Φ : CNF3) (k : ℕ) (hk : 0 < k) (p : ℕ) (s : Bool) (t : ℕ)
    (hp : p < nvar Φ) (ht : t < np Φ p s) :
    (GG Φ k).neighborSet (vfin Φ k (.u p s t 0) (valid_u hp ht (by omega))) =
      {g53Emb Φ k (.tr p s (depth Φ) t) (nvalid_tr hp le_rfl (lt_of_lt_of_le ht (np_le Φ p s))) 0,
       g53Emb Φ k (.wh p s t 0) (nvalid_wh hp ht (by omega)) 0} := by
  rw [g53Emb_zero, g53Emb_zero]
  refine neighborSet_pair_vfin _ _ _ fun β _ => ?_
  constructor
  · rintro (h | h)
    · cases h; exact Or.inr rfl
    · cases h with
      | wl _ _ d _ _ _ hd _ => subst hd; exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact Or.inr (.wl p s (depth Φ) t hp hk rfl ht)
    · exact Or.inl (.wu p s t 0 hp ht (by omega))

theorem neighborSet_uS (Φ : CNF3) (k p : ℕ) (s : Bool) (t i : ℕ)
    (hp : p < nvar Φ) (ht : t < np Φ p s) (hi : i + 1 < 2 * k) :
    (GG Φ k).neighborSet (vfin Φ k (.u p s t (i + 1)) (valid_u hp ht hi)) =
      {g53Emb Φ k (.wh p s t i) (nvalid_wh hp ht (by omega)) 0,
       g53Emb Φ k (.wh p s t (i + 1)) (nvalid_wh hp ht hi) 0} := by
  rw [g53Emb_zero, g53Emb_zero]
  refine neighborSet_pair_vfin _ _ _ fun β _ => ?_
  constructor
  · rintro (h | h) <;> cases h <;> simp
  · rintro (rfl | rfl)
    · exact Or.inr (.wh p s t i hp ht hi)
    · exact Or.inl (.wu p s t (i + 1) hp ht hi)

/-! ### Uniform outside neighbours of tree nodes and `IsG53Node` / `IsFanout` -/

/-- The parent-side outside neighbour of tree node `(d, x)` (`f0 p` at root, `f` otherwise). -/
def trIn (p : ℕ) (s : Bool) : ℕ → ℕ → VA
  | 0, _ => .f0 p
  | d + 1, x => .f p s d (x / 2) (x % 2)

/-- The child-side outside neighbour of tree node `(d, x)` (`z` if internal, `u` if wired leaf,
`ta` if tail leaf). -/
def trOut (Φ : CNF3) (p : ℕ) (s : Bool) (d x : ℕ) : VA :=
  if d < depth Φ then .z p s d x
  else if x < np Φ p s then .u p s x 0
  else .ta p s x

theorem trIn_valid (Φ : CNF3) (k p : ℕ) (s : Bool) (d x : ℕ)
    (hp : p < nvar Φ) (hd : d ≤ depth Φ) (hx : x < 2 ^ d) :
    Valid Φ k (trIn p s d x) := by
  cases d with
  | zero => exact hp
  | succ d => exact ⟨hp, by omega, by rw [pow_succ_two] at hx; omega, by omega⟩

theorem trOut_valid (Φ : CNF3) (k : ℕ) (hk : 0 < k) (p : ℕ) (s : Bool) (d x : ℕ)
    (hp : p < nvar Φ) (hd : d ≤ depth Φ) (hx : x < 2 ^ d) :
    Valid Φ k (trOut Φ p s d x) := by
  unfold trOut
  split_ifs with h1 h2
  · exact ⟨hp, h1, hx⟩
  · exact ⟨hp, h2, by omega⟩
  · have hdEq : d = depth Φ := by omega
    subst hdEq
    exact ⟨hp, by omega, hx⟩

theorem trIn_ne_trOut (Φ : CNF3) (p : ℕ) (s : Bool) (d x : ℕ) :
    trIn p s d x ≠ trOut Φ p s d x := by
  cases d <;> unfold trOut <;> split_ifs <;> simp [trIn]

/-- Every fan-out tree node `(d, x)` is a `G₅₃`-node with outside neighbours `trIn` and `trOut`. -/
theorem node_tr (Φ : CNF3) (k : ℕ) (hk : 0 < k) (p : ℕ) (s : Bool) (d x : ℕ)
    (hp : p < nvar Φ) (hd : d ≤ depth Φ) (hx : x < 2 ^ d) :
    IsG53Node (GG Φ k) (g53Emb Φ k (.tr p s d x) (nvalid_tr hp hd hx))
      (vfin Φ k (trIn p s d x) (trIn_valid Φ k p s d x hp hd hx))
      (vfin Φ k (trOut Φ p s d x) (trOut_valid Φ k hk p s d x hp hd hx)) := by
  refine isG53Node_of_out _ _ _ (trIn_ne_trOut Φ p s d x) fun β _ => ?_
  constructor
  · rintro ⟨he, hout⟩
    rcases d with _ | d
    · have hx0 : x = 0 := by simpa using hx
      subst hx0
      have hD := one_le_depth Φ
      rcases he with h | h
      · cases h with
        | hubT _ _ => exact Or.inl rfl
        | node _ _ b _ hab => exact absurd ⟨b, (g53E_valid _ hab).2.1, rfl⟩ hout
        | jr _ _ _ _ _ _ _ => exact Or.inr (by simp [trOut, show 0 < depth Φ by omega])
        | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
        | wl _ _ _ _ _ _ hd' _ => omega
        | ta _ _ _ _ _ hd' _ _ => omega
      · cases h with
        | hubF _ _ => exact Or.inl rfl
        | node _ a _ _ hab => exact absurd hab (g53E_zero_right a)
    · rcases he with h | h
      · cases h with
        | node _ _ b _ hab => exact absurd ⟨b, (g53E_valid _ hab).2.1, rfl⟩ hout
        | jr _ _ _ _ _ hd' _ => exact Or.inr (by simp [trOut, hd'])
        | w0 _ _ _ _ _ _ _ hk0 _ _ _ => omega
        | wl _ _ _ _ _ _ hd' ht =>
          right
          simp [trOut, hd', ht]
        | ta _ _ _ _ _ hd' ht _ =>
          right
          simp [trOut, hd', Nat.not_lt.2 ht]
      · cases h with
        | node _ a _ _ hab => exact absurd hab (g53E_zero_right a)
        | jf _ _ _ x' b' _ _ _ _ hb' hy =>
          left
          simp only [trIn]
          have e1 : x' = x / 2 := by omega
          have e2 : b' = x % 2 := by omega
          subst e1 e2; rfl
  · rintro (rfl | rfl)
    · refine ⟨?_, by cases d <;> rintro ⟨_, _, h⟩ <;> cases h⟩
      rcases d with _ | d
      · have hx0 : x = 0 := by simpa using hx
        subst hx0
        cases s
        · exact Or.inr (.hubF p hp)
        · exact Or.inl (.hubT p hp)
      · exact Or.inr (.jf p s d (x / 2) (x % 2) x hp (by omega)
          (by rw [pow_succ_two] at hx; omega) (by omega) (by omega))
    · unfold trOut
      split_ifs with h1 h2
      · exact ⟨Or.inl (.jr p s d x hp h1 hx), by rintro ⟨_, _, h⟩; cases h⟩
      · have hdEq : d = depth Φ := by omega
        exact ⟨Or.inl (.wl p s d x hp hk hdEq h2), by rintro ⟨_, _, h⟩; cases h⟩
      · have hdEq : d = depth Φ := by omega
        exact ⟨Or.inl (.ta p s d x hp hdEq (by omega) (by rwa [← hdEq])),
          by rintro ⟨_, _, h⟩; cases h⟩

/-- Every fan-out junction `(d, x)` (`d < depth Φ`) satisfies `IsFanout`. -/
theorem isFanout_tr (Φ : CNF3) (k : ℕ) (hk : 0 < k) (p : ℕ) (s : Bool) (d x : ℕ)
    (hp : p < nvar Φ) (hd : d < depth Φ) (hx : x < 2 ^ d) :
    IsFanout (GG Φ k)
      (g53Emb Φ k (.tr p s d x) (nvalid_tr hp hd.le hx))
      (g53Emb Φ k (.tr p s (d + 1) (2 * x)) (nvalid_tr hp hd (by rw [pow_succ_two]; omega)))
      (g53Emb Φ k (.tr p s (d + 1) (2 * x + 1)) (nvalid_tr hp hd (by rw [pow_succ_two]; omega)))
      (vfin Φ k (.z p s d x) (valid_z hp hd hx))
      (vfin Φ k (.f p s d x 0) (valid_f hp hd hx (by omega)))
      (vfin Φ k (.f p s d x 1) (valid_f hp hd hx le_rfl))
      (vfin Φ k (trIn p s d x) (trIn_valid Φ k p s d x hp hd.le hx))
      (vfin Φ k (trOut Φ p s (d + 1) (2 * x))
        (trOut_valid Φ k hk p s (d + 1) (2 * x) hp hd (by rw [pow_succ_two]; omega)))
      (vfin Φ k (trOut Φ p s (d + 1) (2 * x + 1))
        (trOut_valid Φ k hk p s (d + 1) (2 * x + 1) hp hd (by rw [pow_succ_two]; omega))) := by
  have h0 := isG53Node_symm (node_tr Φ k hk p s d x hp hd.le hx)
  have hL := node_tr Φ k hk p s (d + 1) (2 * x) hp hd (by rw [pow_succ_two]; omega)
  have hR := node_tr Φ k hk p s (d + 1) (2 * x + 1) hp hd (by rw [pow_succ_two]; omega)
  have hout0 : trOut Φ p s d x = .z p s d x := by simp [trOut, hd]
  have hinL : trIn p s (d + 1) (2 * x) = .f p s d x 0 := by simp [trIn]
  have hinR : trIn p s (d + 1) (2 * x + 1) = .f p s d x 1 := by
    simp only [trIn, show (2 * x + 1) / 2 = x by omega, show (2 * x + 1) % 2 = 1 by omega]
  have h0' : IsG53Node (GG Φ k) (g53Emb Φ k (.tr p s d x) (nvalid_tr hp hd.le hx))
      (vfin Φ k (.z p s d x) (valid_z hp hd hx))
      (vfin Φ k (trIn p s d x) (trIn_valid Φ k p s d x hp hd.le hx)) := by
    have heq : vfin Φ k (trOut Φ p s d x) (trOut_valid Φ k hk p s d x hp hd.le hx) =
        vfin Φ k (.z p s d x) (valid_z hp hd hx) := (vfin_inj Φ k _ _).2 hout0
    rwa [heq] at h0
  have hL' : IsG53Node (GG Φ k)
      (g53Emb Φ k (.tr p s (d + 1) (2 * x)) (nvalid_tr hp hd (by rw [pow_succ_two]; omega)))
      (vfin Φ k (.f p s d x 0) (valid_f hp hd hx (by omega)))
      (vfin Φ k (trOut Φ p s (d + 1) (2 * x))
        (trOut_valid Φ k hk p s (d + 1) (2 * x) hp hd (by rw [pow_succ_two]; omega))) := by
    have heq : vfin Φ k (trIn p s (d + 1) (2 * x))
        (trIn_valid Φ k p s (d + 1) (2 * x) hp hd (by rw [pow_succ_two]; omega)) =
        vfin Φ k (.f p s d x 0) (valid_f hp hd hx (by omega)) := (vfin_inj Φ k _ _).2 hinL
    rwa [heq] at hL
  have hR' : IsG53Node (GG Φ k)
      (g53Emb Φ k (.tr p s (d + 1) (2 * x + 1)) (nvalid_tr hp hd (by rw [pow_succ_two]; omega)))
      (vfin Φ k (.f p s d x 1) (valid_f hp hd hx le_rfl))
      (vfin Φ k (trOut Φ p s (d + 1) (2 * x + 1))
        (trOut_valid Φ k hk p s (d + 1) (2 * x + 1) hp hd (by rw [pow_succ_two]; omega))) := by
    have heq : vfin Φ k (trIn p s (d + 1) (2 * x + 1))
        (trIn_valid Φ k p s (d + 1) (2 * x + 1) hp hd (by rw [pow_succ_two]; omega)) =
        vfin Φ k (.f p s d x 1) (valid_f hp hd hx le_rfl) := (vfin_inj Φ k _ _).2 hinR
    rwa [heq] at hR
  refine ⟨h0', hL', hR', neighborSet_z Φ k p s d x hp hd hx, ?_, ?_, ?_,
    neighborSet_f Φ k p s d x 0 hp hd hx (by omega), ?_,
    neighborSet_f Φ k p s d x 1 hp hd hx le_rfl, ?_⟩
  · intro h; rw [g53Emb_zero, vfin_inj] at h; cases h
  · intro h; rw [g53Emb_zero, vfin_inj] at h; cases h
  · intro h; rw [vfin_inj] at h; cases h
  · intro h; rw [g53Emb_zero, vfin_inj] at h; cases h
  · intro h; rw [g53Emb_zero, vfin_inj] at h; cases h

/-! ### Wire `G₅₃`-nodes -/

theorem node_wh_mid (Φ : CNF3) (k p : ℕ) (s : Bool) (t i : ℕ)
    (hp : p < nvar Φ) (ht : t < np Φ p s) (hi : i + 1 < 2 * k) :
    IsG53Node (GG Φ k) (g53Emb Φ k (.wh p s t i) (nvalid_wh hp ht (by omega)))
      (vfin Φ k (.u p s t i) (valid_u hp ht (by omega)))
      (vfin Φ k (.u p s t (i + 1)) (valid_u hp ht hi)) := by
  refine isG53Node_of_out _ _ _ (by simp) fun β _ => ?_
  constructor
  · rintro ⟨he, hout⟩
    rcases he with h | h
    · cases h with
      | node _ _ b _ hab => exact absurd ⟨b, (g53E_valid _ hab).2.1, rfl⟩ hout
      | wh _ _ _ _ _ _ _ => exact Or.inr rfl
      | we _ _ _ _ _ _ _ _ hi' _ => omega
    · cases h with
      | node _ a _ _ hab => exact absurd hab (g53E_zero_right a)
      | wu _ _ _ _ _ _ _ => exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (.wu p s t i hp ht (by omega)), by rintro ⟨_, _, h⟩; cases h⟩
    · exact ⟨Or.inl (.wh p s t i hp ht hi), by rintro ⟨_, _, h⟩; cases h⟩

theorem node_wh_last (Φ : CNF3) (k p : ℕ) (s : Bool) (t i j r : ℕ)
    (hp : p < nvar Φ) (ht : t < np Φ p s) (hi : i + 1 = 2 * k)
    (hj : j < Φ.length) (hr : r < 3) (hP : (PL Φ p s)[t]? = some (4 * j + 1 + r)) :
    IsG53Node (GG Φ k) (g53Emb Φ k (.wh p s t i) (nvalid_wh hp ht (by omega)))
      (vfin Φ k (.u p s t i) (valid_u hp ht (by omega)))
      (vfin Φ k (.port j r) (valid_port hj hr)) := by
  refine isG53Node_of_out _ _ _ (by simp) fun β hβ => ?_
  constructor
  · rintro ⟨he, hout⟩
    rcases he with h | h
    · cases h with
      | node _ _ b _ hab => exact absurd ⟨b, (g53E_valid _ hab).2.1, rfl⟩ hout
      | wh _ _ _ _ _ _ hi' => omega
      | we _ _ _ _ j' r' _ _ _ hP' =>
        obtain ⟨rfl, rfl⟩ := PL_inj Φ p s t j r j' r' hr hβ.2 hP hP'
        exact Or.inr rfl
    · cases h with
      | node _ a _ _ hab => exact absurd hab (g53E_zero_right a)
      | wu _ _ _ _ _ _ _ => exact Or.inl rfl
  · rintro (rfl | rfl)
    · exact ⟨Or.inr (.wu p s t i hp ht (by omega)), by rintro ⟨_, _, h⟩; cases h⟩
    · exact ⟨Or.inl (.we p s t i j r hp ht hi hP), by rintro ⟨_, _, h⟩; cases h⟩

end ReadabilityThreeBipartiteNpComplete.Red
