/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Gadget.Graph

set_option autoImplicit false

/-! `G(Φ)` is connected whenever the variable-clause incidence graph of `Φ` is connected
(`GPhi_connected_aux`). -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete.Red

open ReadabilityThreeBipartiteNpComplete SimpleGraph

theorem adj_of_AE (Φ : CNF3) (k : ℕ) {α β : VA} (h : AE Φ k α β)
    (hα : Valid Φ k α) (hβ : Valid Φ k β) :
    (GG Φ k).Adj (vfin Φ k α hα) (vfin Φ k β hβ) :=
  (gg_adj_vfin Φ k hα hβ).2 (Or.inl h)

theorem reach_node_root (Φ : CNF3) (k : ℕ) (n : NA) (hn : NValid Φ k n) (o : ℕ) (ho : o ≤ 20) :
    (GG Φ k).Reachable (vfin Φ k (.nd n o) ⟨hn, ho⟩) (vfin Φ k (.nd n 0) ⟨hn, by omega⟩) := by
  induction o using Nat.strongRecOn with
  | ind o ih =>
    rcases Nat.eq_zero_or_pos o with rfl | hpos
    · exact Reachable.refl _
    · obtain ⟨hlt, hmem⟩ := g53Parent_spec o (List.mem_range.2 (by omega)) hpos
      have hp_le : g53Parent o ≤ 20 := by omega
      have hadj := (adj_of_AE Φ k (.node n _ o hn hmem) ⟨hn, hp_le⟩ ⟨hn, ho⟩).symm
      exact hadj.reachable.trans (ih (g53Parent o) hlt hp_le)

theorem reach_tree_root (Φ : CNF3) (k p : ℕ) (hp : p < nvar Φ) (s : Bool) (d x : ℕ)
    (hd : d ≤ depth Φ) (hx : x < 2 ^ d) :
    (GG Φ k).Reachable (vfin Φ k (.nd (.tr p s d x) 0) ⟨⟨hp, hd, hx⟩, by omega⟩)
      (vfin Φ k (.nd (.tr p s 0 0) 0) ⟨⟨hp, Nat.zero_le _, by simp⟩, by omega⟩) := by
  induction d generalizing x with
  | zero =>
    have hx0 : x = 0 := by simpa using hx
    subst hx0
    exact Reachable.refl _
  | succ d ih =>
    have hd' : d < depth Φ := by omega
    have hx' : x / 2 < 2 ^ d := by rw [pow_succ_two] at hx; omega
    have hb : x % 2 ≤ 1 := by omega
    have hxy : x = 2 * (x / 2) + x % 2 := by omega
    have h1 := (adj_of_AE Φ k (.jf p s d (x / 2) (x % 2) x hp hd' hx' hb hxy)
      ⟨hp, hd', hx', hb⟩ ⟨⟨hp, hd, hx⟩, by omega⟩).symm
    have h2 := (adj_of_AE Φ k (.jz p s d (x / 2) (x % 2) hp hd' hx' hb)
      ⟨hp, hd', hx'⟩ ⟨hp, hd', hx', hb⟩).symm
    have h3 := (adj_of_AE Φ k (.jr p s d (x / 2) hp hd' hx')
      ⟨⟨hp, hd'.le, hx'⟩, by omega⟩ ⟨hp, hd', hx'⟩).symm
    exact h1.reachable.trans (h2.reachable.trans (h3.reachable.trans (ih (x / 2) hd'.le hx')))

theorem reach_hub (Φ : CNF3) (k p : ℕ) (hp : p < nvar Φ) (s : Bool) :
    (GG Φ k).Reachable (vfin Φ k (.nd (.tr p s 0 0) 0) ⟨⟨hp, Nat.zero_le _, by simp⟩, by omega⟩)
      (vfin Φ k (.f0 p) hp) := by
  cases s
  · exact (adj_of_AE Φ k (.hubF p hp) hp ⟨⟨hp, Nat.zero_le _, by simp⟩, by omega⟩).symm.reachable
  · exact (adj_of_AE Φ k (.hubT p hp) ⟨⟨hp, Nat.zero_le _, by simp⟩, by omega⟩ hp).reachable

theorem reach_wire_leaf (Φ : CNF3) (k p : ℕ) (hp : p < nvar Φ) (s : Bool) (t : ℕ)
    (ht : t < np Φ p s) (i : ℕ) (hi : i < 2 * k) :
    (GG Φ k).Reachable (vfin Φ k (.u p s t i) ⟨hp, ht, hi⟩)
      (vfin Φ k (.nd (.tr p s (depth Φ) t) 0)
        ⟨⟨hp, le_rfl, lt_of_lt_of_le ht (np_le Φ p s)⟩, by omega⟩) ∧
    (GG Φ k).Reachable (vfin Φ k (.nd (.wh p s t i) 0) ⟨⟨hp, ht, hi⟩, by omega⟩)
      (vfin Φ k (.nd (.tr p s (depth Φ) t) 0)
        ⟨⟨hp, le_rfl, lt_of_lt_of_le ht (np_le Φ p s)⟩, by omega⟩) := by
  induction i with
  | zero =>
    have hleaf : Valid Φ k (.nd (.tr p s (depth Φ) t) 0) :=
      ⟨⟨hp, le_rfl, lt_of_lt_of_le ht (np_le Φ p s)⟩, by omega⟩
    have hu := (adj_of_AE Φ k (.wl p s (depth Φ) t hp (by omega) rfl ht) hleaf ⟨hp, ht, hi⟩).symm.reachable
    have hw := (adj_of_AE Φ k (.wu p s t 0 hp ht hi) ⟨hp, ht, hi⟩ ⟨⟨hp, ht, hi⟩, by omega⟩).symm.reachable.trans hu
    exact ⟨hu, hw⟩
  | succ i ih =>
    obtain ⟨_, ihw⟩ := ih (by omega)
    have hu := (adj_of_AE Φ k (.wh p s t i hp ht hi) ⟨⟨hp, ht, by omega⟩, by omega⟩ ⟨hp, ht, hi⟩).symm.reachable.trans ihw
    have hw := (adj_of_AE Φ k (.wu p s t (i + 1) hp ht hi) ⟨hp, ht, hi⟩ ⟨⟨hp, ht, hi⟩, by omega⟩).symm.reachable.trans hu
    exact ⟨hu, hw⟩

/-- Map each vertex of the incidence graph to its anchor in `GG Φ k` (`.q j` or `.f0 p`). -/
def anchor (Φ : CNF3) (k : ℕ) :
    Fin Φ.length ⊕ Fin (vars Φ).length → Fin (gadgetCode Φ k).1
  | .inl j => vfin Φ k (.q j.1) j.2
  | .inr p => vfin Φ k (.f0 p.1) p.2

theorem reach_anchor_val (Φ : CNF3) (k : ℕ) (α : VA) (hα : Valid Φ k α) :
    ∃ a, (GG Φ k).Reachable (vfin Φ k α hα) (anchor Φ k a) := by
  rcases α with j | ⟨j, r⟩ | p | ⟨p, s, d, x⟩ | ⟨p, s, d, x, b⟩ | ⟨p, s, t, i⟩ | ⟨p, s, t⟩ |
    ⟨p, s, t⟩ | ⟨n, o⟩
  · exact ⟨.inl ⟨j, hα⟩, Reachable.refl _⟩
  · obtain ⟨hj, hr⟩ := hα
    exact ⟨.inl ⟨j, hj⟩, (adj_of_AE Φ k (.cl j r hj hr) hj ⟨hj, hr⟩).symm.reachable⟩
  · exact ⟨.inr ⟨p, hα⟩, Reachable.refl _⟩
  · obtain ⟨hp, hd, hx⟩ := hα
    have h1 := (adj_of_AE Φ k (.jr p s d x hp hd hx) ⟨⟨hp, hd.le, hx⟩, by omega⟩ ⟨hp, hd, hx⟩).symm.reachable
    exact ⟨.inr ⟨p, hp⟩, h1.trans ((reach_tree_root Φ k p hp s d x hd.le hx).trans
      (reach_hub Φ k p hp s))⟩
  · obtain ⟨hp, hd, hx, hb⟩ := hα
    have h1 := (adj_of_AE Φ k (.jz p s d x b hp hd hx hb) ⟨hp, hd, hx⟩ ⟨hp, hd, hx, hb⟩).symm.reachable
    have h2 := (adj_of_AE Φ k (.jr p s d x hp hd hx) ⟨⟨hp, hd.le, hx⟩, by omega⟩ ⟨hp, hd, hx⟩).symm.reachable
    exact ⟨.inr ⟨p, hp⟩, h1.trans (h2.trans ((reach_tree_root Φ k p hp s d x hd.le hx).trans
      (reach_hub Φ k p hp s)))⟩
  · obtain ⟨hp, ht, hi⟩ := hα
    have h1 := (reach_wire_leaf Φ k p hp s t ht i hi).1
    exact ⟨.inr ⟨p, hp⟩, h1.trans ((reach_tree_root Φ k p hp s (depth Φ) t le_rfl
      (lt_of_lt_of_le ht (np_le Φ p s))).trans (reach_hub Φ k p hp s))⟩
  · obtain ⟨hp, ht, ht'⟩ := hα
    have h1 := (adj_of_AE Φ k (.ta p s (depth Φ) t hp rfl ht ht')
      ⟨⟨hp, le_rfl, ht'⟩, by omega⟩ ⟨hp, ht, ht'⟩).symm.reachable
    exact ⟨.inr ⟨p, hp⟩, h1.trans ((reach_tree_root Φ k p hp s (depth Φ) t le_rfl ht').trans
      (reach_hub Φ k p hp s))⟩
  · obtain ⟨hp, ht, ht'⟩ := hα
    have h0 := (adj_of_AE Φ k (.tb p s t hp ht ht') ⟨hp, ht, ht'⟩ ⟨hp, ht, ht'⟩).symm.reachable
    have h1 := (adj_of_AE Φ k (.ta p s (depth Φ) t hp rfl ht ht')
      ⟨⟨hp, le_rfl, ht'⟩, by omega⟩ ⟨hp, ht, ht'⟩).symm.reachable
    exact ⟨.inr ⟨p, hp⟩, h0.trans (h1.trans ((reach_tree_root Φ k p hp s (depth Φ) t le_rfl ht').trans
      (reach_hub Φ k p hp s)))⟩
  · obtain ⟨hn, ho⟩ := hα
    have hroot := reach_node_root Φ k n hn o ho
    rcases n with ⟨p, s, d, x⟩ | ⟨p, s, t, i⟩
    · obtain ⟨hp, hd, hx⟩ := hn
      exact ⟨.inr ⟨p, hp⟩, hroot.trans ((reach_tree_root Φ k p hp s d x hd hx).trans
        (reach_hub Φ k p hp s))⟩
    · obtain ⟨hp, ht, hi⟩ := hn
      have h1 := (reach_wire_leaf Φ k p hp s t ht i hi).2
      exact ⟨.inr ⟨p, hp⟩, hroot.trans (h1.trans ((reach_tree_root Φ k p hp s (depth Φ) t le_rfl
        (lt_of_lt_of_le ht (np_le Φ p s))).trans (reach_hub Φ k p hp s)))⟩

theorem anchor_adj_cl_var (Φ : CNF3) (k : ℕ) (j : Fin Φ.length) (p : Fin (vars Φ).length)
    (hmem : (vars Φ)[p] ∈ Φ[j].lits.map Prod.fst) :
    (GG Φ k).Reachable (anchor Φ k (.inl j)) (anchor Φ k (.inr p)) := by
  have hlit : ∃ r < 3, (litAt Φ j.1 r).1 = (vars Φ)[p.1] := by
    have hget : Φ.getD j.1 default = Φ[j.1] := by
      simp [List.getD_eq_getElem?_getD, j.2]
    simp only [Fin.getElem_fin, Clause.lits, List.map_cons, List.map_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hmem
    rcases hmem with h | h | h
    · exact ⟨0, by omega, by rw [litAt, hget]; simp [Clause.lits, h]⟩
    · exact ⟨1, by omega, by rw [litAt, hget]; simp [Clause.lits, h]⟩
    · exact ⟨2, by omega, by rw [litAt, hget]; simp [Clause.lits, h]⟩
  obtain ⟨r, hr, hvr⟩ := hlit
  set s := (litAt Φ j.1 r).2
  have hmemP : 4 * j.1 + 1 + r ∈ PL Φ p.1 s := by
    refine (mem_portsOf Φ 0 _ _).2 ⟨j.1, j.2, r, hr, by omega, ?_⟩
    rw [vr_eq Φ p.1 p.2]
    exact Prod.ext hvr rfl
  obtain ⟨t, ht, htv⟩ := List.getElem_of_mem hmemP
  have hP : (PL Φ p.1 s)[t]? = some (4 * j.1 + 1 + r) := by
    rw [List.getElem?_eq_getElem ht, htv]
  have hcl := (adj_of_AE Φ k (.cl j.1 r j.2 hr) j.2 ⟨j.2, hr⟩).reachable
  have htr := (reach_tree_root Φ k p.1 p.2 s (depth Φ) t le_rfl
    (lt_of_lt_of_le ht (np_le Φ p.1 s))).trans (reach_hub Φ k p.1 p.2 s)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hw0 := (adj_of_AE Φ 0 (.w0 p.1 s (depth Φ) t j.1 r p.2 rfl rfl ht hP)
      ⟨⟨p.2, le_rfl, lt_of_lt_of_le ht (np_le Φ p.1 s)⟩, by omega⟩ ⟨j.2, hr⟩).symm.reachable
    exact hcl.trans (hw0.trans htr)
  · have hwe := (adj_of_AE Φ k (.we p.1 s t (2 * k - 1) j.1 r p.2 ht (by omega) hP)
      ⟨⟨p.2, ht, by omega⟩, by omega⟩ ⟨j.2, hr⟩).symm.reachable
    exact hcl.trans (hwe.trans ((reach_wire_leaf Φ k p.1 p.2 s t ht (2 * k - 1) (by omega)).2.trans htr))

theorem anchor_adj (Φ : CNF3) (k : ℕ) {a b : Fin Φ.length ⊕ Fin (vars Φ).length}
    (h : (incidenceGraph Φ).Adj a b) :
    (GG Φ k).Reachable (anchor Φ k a) (anchor Φ k b) := by
  rw [incidenceGraph, SimpleGraph.fromRel_adj] at h
  rcases a with j | p <;> rcases b with j' | p'
  · rcases h.2 with h1 | h1 <;> exact False.elim h1
  · rcases h.2 with h1 | h1
    · exact anchor_adj_cl_var Φ k j p' h1
    · exact False.elim h1
  · rcases h.2 with h1 | h1
    · exact False.elim h1
    · exact (anchor_adj_cl_var Φ k j' p h1).symm
  · rcases h.2 with h1 | h1 <;> exact False.elim h1

theorem anchor_reach (Φ : CNF3) (k : ℕ) {a b : Fin Φ.length ⊕ Fin (vars Φ).length}
    (h : (incidenceGraph Φ).Reachable a b) :
    (GG Φ k).Reachable (anchor Φ k a) (anchor Φ k b) := by
  rw [SimpleGraph.reachable_iff_reflTransGen] at h
  induction h with
  | refl => exact Reachable.refl _
  | tail _ hbc ih => exact ih.trans (anchor_adj Φ k hbc)

theorem GG_connected (Φ : CNF3) (k : ℕ) (hc : (incidenceGraph Φ).Connected) :
    (GG Φ k).Connected := by
  obtain ⟨hreach, ⟨a0⟩⟩ := (SimpleGraph.connected_iff _).1 hc
  refine (SimpleGraph.connected_iff _).2 ⟨?_, ⟨anchor Φ k a0⟩⟩
  intro x y
  obtain ⟨ax, hax⟩ := reach_anchor_val Φ k (dec Φ k x.1) (dec_spec Φ k x.1 x.2).1
  obtain ⟨ay, hay⟩ := reach_anchor_val Φ k (dec Φ k y.1) (dec_spec Φ k y.1 y.2).1
  rw [vfin_dec] at hax hay
  exact hax.trans ((anchor_reach Φ k (hreach ax ay)).trans hay.symm)

end ReadabilityThreeBipartiteNpComplete.Red

namespace ReadabilityThreeBipartiteNpComplete

open Red

theorem GPhi_connected_aux (Φ : CNF3) (g : ℕ) (hc : (incidenceGraph Φ).Connected) :
    (GPhi Φ g).Connected :=
  GG_connected Φ (padK g) hc

end ReadabilityThreeBipartiteNpComplete
