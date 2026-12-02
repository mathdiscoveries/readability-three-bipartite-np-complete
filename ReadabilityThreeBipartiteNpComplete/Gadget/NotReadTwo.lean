/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Gadget.Structure

set_option autoImplicit false

/-! `r(G(Φ)) ≥ 3` whenever `Φ ≠ []` and `g ≥ 8` (`GPhi_not_readLe_two_aux`): in any twin-free
bipartite graph of girth at least 8, a vertex with three distinct neighbours each of degree at
least 3 forbids an overlap labeling of length at most 2, and vertex `5` of any `G₅₃` copy has
the three degree-≥3 neighbours `1`, `7`, `11`. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete.Red

open ReadabilityThreeBipartiteNpComplete SimpleGraph

/-! ### String-reversal symmetry and length-≤-2 overlap anatomy -/

theorem overlaps_reverse {x y : List ℕ} : Overlaps x y ↔ Overlaps y.reverse x.reverse := by
  constructor <;> rintro ⟨z, hz, hs, hp⟩
  · exact ⟨z.reverse, by simpa using hz, List.reverse_suffix.2 hp, List.reverse_prefix.2 hs⟩
  · refine ⟨z.reverse, by simpa using hz, ?_, ?_⟩
    · rw [← List.reverse_reverse x]; exact List.reverse_suffix.2 hp
    · rw [← List.reverse_reverse y]; exact List.reverse_prefix.2 hs

theorem readLe_flip {V : Type*} {G : SimpleGraph V} {side : V → Bool} {k : ℕ}
    (h : ReadLe G side k) : ReadLe G (fun v => !side v) k := by
  obtain ⟨ℓ, hlab, hlen⟩ := h
  refine ⟨fun v => (ℓ v).reverse, fun u v hu hv => ?_, fun x => by simpa using hlen x⟩
  have hu' : side u = true := by cases h1 : side u <;> simp_all
  have hv' : side v = false := by cases h1 : side v <;> simp_all
  rw [G.adj_comm, hlab v u hv' hu', overlaps_reverse]

theorem twinFree_flip {V : Type*} {G : SimpleGraph V} {side : V → Bool}
    (ht : TwinFree G side) : TwinFree G (fun v => !side v) :=
  fun x y hxy hn => ht x y (by cases hx : side x <;> cases hy : side y <;> simp_all) hn

theorem isBip_flip {V : Type*} {G : SimpleGraph V} {side : V → Bool}
    (hb : IsBip G side) : IsBip G (fun v => !side v) := by
  refine ⟨?_, ?_⟩
  · rw [Set.disjoint_left]
    intro v h1 h2
    simp only [Set.mem_ofPred_eq] at h1 h2
    rw [h1] at h2; exact Bool.false_ne_true h2
  · intro u v huv
    have h := hb.mem_of_adj huv
    simp only [Set.mem_ofPred_eq] at h ⊢
    cases hu : side u <;> cases hv : side v <;> simp_all

theorem eq_of_label_eq {V : Type*} {G : SimpleGraph V} {side : V → Bool} {ℓ : V → List ℕ}
    (hb : IsBip G side) (ht : TwinFree G side) (hlab : IsLabeling G side ℓ)
    {x y : V} (hs : side x = side y) (hl : ℓ x = ℓ y) : x = y := by
  refine ht x y hs (Set.ext fun w => ?_)
  simp only [SimpleGraph.mem_neighborSet]
  cases hx : side x
  · have hy : side y = false := hs.symm.trans hx
    cases hw : side w
    · have h1 : ¬G.Adj x w := fun h => by
        have := hb.mem_of_adj h; simp [hx, hw] at this
      have h2 : ¬G.Adj y w := fun h => by
        have := hb.mem_of_adj h; simp [hy, hw] at this
      tauto
    · rw [hlab x w hx hw, hlab y w hy hw, hl]
  · have hy : side y = true := hs.symm.trans hx
    cases hw : side w
    · rw [G.adj_comm, G.adj_comm (u := y), hlab w x hw hx, hlab w y hw hy, hl]
    · have h1 : ¬G.Adj x w := fun h => by
        have := hb.mem_of_adj h; simp [hx, hw] at this
      have h2 : ¬G.Adj y w := fun h => by
        have := hb.mem_of_adj h; simp [hy, hw] at this
      tauto

theorem overlaps_single_left {a : ℕ} {y : List ℕ} : Overlaps [a] y ↔ y.head? = some a := by
  constructor
  · rintro ⟨z, hz, hs, hp⟩
    rcases z with _ | ⟨c, z⟩
    · exact absurd rfl hz
    · obtain ⟨t, ht⟩ := hs
      have hz' : z = [] ∧ c = a := by
        cases t with
        | nil => simp at ht; exact ⟨ht.2, ht.1⟩
        | cons _ t' =>
          have := congrArg List.length ht; simp at this
      obtain ⟨rfl, rfl⟩ := hz'
      obtain ⟨r, rfl⟩ := hp
      rfl
  · intro h
    cases y with
    | nil => simp at h
    | cons b ys =>
      simp only [List.head?_cons, Option.some.injEq] at h
      subst h
      exact ⟨[b], by simp, List.suffix_refl _, ⟨ys, rfl⟩⟩

theorem overlaps_pair_left {a b : ℕ} {y : List ℕ} (hy : y.length ≤ 2) :
    Overlaps [a, b] y ↔ y.head? = some b ∨ y = [a, b] := by
  constructor
  · rintro ⟨z, hz, hs, hp⟩
    rcases z with _ | ⟨c, _ | ⟨d, z⟩⟩
    · exact absurd rfl hz
    · obtain ⟨t, ht⟩ := hs
      have hc : c = b := by
        cases t with
        | nil => have := congrArg List.length ht; simp at this
        | cons _ t' =>
          cases t' with
          | nil => simp at ht; exact ht.2
          | cons _ _ => have := congrArg List.length ht; simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
      subst hc
      obtain ⟨r, rfl⟩ := hp
      left; rfl
    · obtain ⟨t, ht⟩ := hs
      have hcd : c = a ∧ d = b ∧ z = [] := by
        cases t with
        | nil => simp at ht; exact ⟨ht.1, ht.2.1, ht.2.2⟩
        | cons _ _ => have := congrArg List.length ht; simp only [List.length_append, List.length_cons, List.length_nil] at this; omega
      obtain ⟨rfl, rfl, rfl⟩ := hcd
      obtain ⟨r, rfl⟩ := hp
      cases r with
      | nil => right; rfl
      | cons _ _ => simp at hy
  · rintro (h | rfl)
    · cases y with
      | nil => simp at h
      | cons c ys =>
        simp only [List.head?_cons, Option.some.injEq] at h
        subst h
        exact ⟨[c], by simp, ⟨[a], rfl⟩, ⟨ys, rfl⟩⟩
    · exact ⟨[a, b], by simp, List.suffix_refl _, List.prefix_refl _⟩

theorem overlaps_of_last_head {x y : List ℕ} {b : ℕ}
    (hx : x.getLast? = some b) (hy : y.head? = some b) : Overlaps x y := by
  have hx' : [b] <:+ x := by
    cases x using List.reverseRecOn with
    | nil => simp at hx
    | append_singleton xs c =>
      simp only [List.getLast?_concat, Option.some.injEq] at hx
      subst hx; exact ⟨xs, rfl⟩
  have hy' : [b] <+: y := by
    cases y with
    | nil => simp at hy
    | cons c ys =>
      simp only [List.head?_cons, Option.some.injEq] at hy
      subst hy; exact ⟨ys, rfl⟩
  exact ⟨[b], by simp, hx', hy'⟩

theorem overlaps_head_of_len_le_two {x y : List ℕ} {b : ℕ}
    (hx : x.length ≤ 2) (hy : y.length ≤ 2) (hyh : y.head? = some b) (hov : Overlaps x y) :
    x.getLast? = some b ∨ x = y := by
  obtain ⟨z, hz, hs, hp⟩ := hov
  rcases z with _ | ⟨c, _ | ⟨d, z⟩⟩
  · exact absurd rfl hz
  · obtain ⟨r, rfl⟩ := hp
    simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hyh
    subst hyh
    obtain ⟨t, rfl⟩ := hs
    left; simp
  · obtain ⟨r, rfl⟩ := hp
    obtain ⟨t, rfl⟩ := hs
    cases r with
    | cons _ _ => simp at hy
    | nil =>
      cases z with
      | cons _ _ => simp at hy
      | nil =>
        cases t with
        | cons _ _ => simp at hx
        | nil => right; simp

/-! ### General obstruction to `ReadLe G side 2` -/

theorem not_readLe_two_aux {V : Type*} {G : SimpleGraph V} {side : V → Bool}
    (hb : IsBip G side) (ht : TwinFree G side) (h8 : (8 : ℕ∞) ≤ G.egirth)
    {c v₁ v₂ v₃ : V} (hc : side c = false)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (ha₁ : G.Adj c v₁) (ha₂ : G.Adj c v₂) (ha₃ : G.Adj c v₃)
    (hd : ∀ v ∈ ({v₁, v₂, v₃} : Set V),
      ∃ u₁ u₂, u₁ ≠ c ∧ u₂ ≠ c ∧ u₁ ≠ u₂ ∧ G.Adj u₁ v ∧ G.Adj u₂ v) :
    ¬ReadLe G side 2 := by
  rintro ⟨ℓ, hlab, hlen⟩
  have hside : ∀ {u w}, G.Adj u w → side u ≠ side w := fun {u w} h => by
    have := hb.mem_of_adj h
    simp only [Set.mem_ofPred_eq] at this
    cases hu : side u <;> cases hw : side w <;> simp_all
  have hsv : ∀ {v}, G.Adj c v → side v = true := fun {v} h => by
    have := hside h; rw [hc] at this; cases hv : side v <;> simp_all
  -- Helper: if two distinct neighbours `v, v'` of `c` both start with `b`, and `v` has two
  -- other neighbours `u₁ ≠ u₂`, we get a contradiction!
  have kill_two : ∀ {v v' : V} {b : ℕ}, v ≠ v' → G.Adj c v → G.Adj c v' →
      (ℓ v).head? = some b → (ℓ v').head? = some b →
      (∃ u₁ u₂, u₁ ≠ c ∧ u₂ ≠ c ∧ u₁ ≠ u₂ ∧ G.Adj u₁ v ∧ G.Adj u₂ v) → False := by
    intro v v' b hvv' hcv hcv' hvh hv'h ⟨u₁, u₂, hu1c, hu2c, hu12, hu1v, hu2v⟩
    have hv_s : side v = true := hsv hcv
    have hv'_s : side v' = true := hsv hcv'
    have hu1_s : side u₁ = false := by
      have := hside hu1v; rw [hv_s] at this; cases h1 : side u₁ <;> simp_all
    have hu2_s : side u₂ = false := by
      have := hside hu2v; rw [hv_s] at this; cases h1 : side u₂ <;> simp_all
    have no_last : ∀ u, side u = false → u ≠ c → (ℓ u).getLast? ≠ some b := by
      intro u hus huc hlast
      have huv : G.Adj u v := (hlab u v hus hv_s).2 (overlaps_of_last_head hlast hvh)
      have huv' : G.Adj u v' := (hlab u v' hus hv'_s).2 (overlaps_of_last_head hlast hv'h)
      exact no_square h8 huc.symm hvv' hcv huv.symm huv' hcv'.symm
    have h1 := overlaps_head_of_len_le_two (hlen u₁) (hlen v) hvh ((hlab u₁ v hu1_s hv_s).1 hu1v)
    have h2 := overlaps_head_of_len_le_two (hlen u₂) (hlen v) hvh ((hlab u₂ v hu2_s hv_s).1 hu2v)
    have e1 : ℓ u₁ = ℓ v := h1.resolve_left (no_last u₁ hu1_s hu1c)
    have e2 : ℓ u₂ = ℓ v := h2.resolve_left (no_last u₂ hu2_s hu2c)
    exact hu12 (eq_of_label_eq hb ht hlab (hu1_s.trans hu2_s.symm) (e1.trans e2.symm))
  have hclen := hlen c
  rcases hlc : ℓ c with _ | ⟨a, _ | ⟨b, _ | _⟩⟩
  · -- `ℓ c = []`: impossible since `c` has a neighbour `v₁`
    obtain ⟨z, hz, hs, _⟩ := (hlab c v₁ hc (hsv ha₁)).1 ha₁
    rw [hlc] at hs
    exact hz (List.suffix_nil.1 hs)
  · -- `ℓ c = [a]`: `v₁` and `v₂` both start with `a`
    have hv1 : (ℓ v₁).head? = some a := overlaps_single_left.1 (by rw [← hlc]; exact (hlab c v₁ hc (hsv ha₁)).1 ha₁)
    have hv2 : (ℓ v₂).head? = some a := overlaps_single_left.1 (by rw [← hlc]; exact (hlab c v₂ hc (hsv ha₂)).1 ha₂)
    exact kill_two h12 ha₁ ha₂ hv1 hv2 (hd v₁ (by simp))
  · -- `ℓ c = [a, b]`: at least two of `v₁, v₂, v₃` start with `b`
    have hov1 := (overlaps_pair_left (hlen v₁)).1 (by rw [← hlc]; exact (hlab c v₁ hc (hsv ha₁)).1 ha₁)
    have hov2 := (overlaps_pair_left (hlen v₂)).1 (by rw [← hlc]; exact (hlab c v₂ hc (hsv ha₂)).1 ha₂)
    have hov3 := (overlaps_pair_left (hlen v₃)).1 (by rw [← hlc]; exact (hlab c v₃ hc (hsv ha₃)).1 ha₃)
    rcases hov1 with h1 | h1 <;> rcases hov2 with h2 | h2
    · exact kill_two h12 ha₁ ha₂ h1 h2 (hd v₁ (by simp))
    · rcases hov3 with h3 | h3
      · exact kill_two h13 ha₁ ha₃ h1 h3 (hd v₁ (by simp))
      · exact h23 (eq_of_label_eq hb ht hlab ((hsv ha₂).trans (hsv ha₃).symm) (h2.trans h3.symm))
    · rcases hov3 with h3 | h3
      · exact kill_two h23 ha₂ ha₃ h2 h3 (hd v₂ (by simp))
      · exact h13 (eq_of_label_eq hb ht hlab ((hsv ha₁).trans (hsv ha₃).symm) (h1.trans h3.symm))
    · exact h12 (eq_of_label_eq hb ht hlab ((hsv ha₁).trans (hsv ha₂).symm) (h1.trans h2.symm))
  · rw [hlc] at hclen; simp at hclen

theorem not_readLe_two_of_hub {V : Type*} {G : SimpleGraph V} {side : V → Bool}
    (hb : IsBip G side) (ht : TwinFree G side) (h8 : (8 : ℕ∞) ≤ G.egirth)
    {c v₁ v₂ v₃ : V} (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (ha₁ : G.Adj c v₁) (ha₂ : G.Adj c v₂) (ha₃ : G.Adj c v₃)
    (hd : ∀ v ∈ ({v₁, v₂, v₃} : Set V),
      ∃ u₁ u₂, u₁ ≠ c ∧ u₂ ≠ c ∧ u₁ ≠ u₂ ∧ G.Adj u₁ v ∧ G.Adj u₂ v) :
    ¬ReadLe G side 2 := by
  cases hc : side c
  · exact not_readLe_two_aux hb ht h8 hc h12 h13 h23 ha₁ ha₂ ha₃ hd
  · intro hr
    exact not_readLe_two_aux (isBip_flip hb) (twinFree_flip ht) h8 (by simp [hc])
      h12 h13 h23 ha₁ ha₂ ha₃ hd (readLe_flip hr)

end ReadabilityThreeBipartiteNpComplete.Red

namespace ReadabilityThreeBipartiteNpComplete

open Red

theorem g53E_hub_edges :
    (0, 1) ∈ g53E ∧ (1, 2) ∈ g53E ∧ (1, 5) ∈ g53E ∧ (5, 7) ∈ g53E ∧ (5, 11) ∈ g53E ∧
    (7, 8) ∈ g53E ∧ (7, 9) ∈ g53E ∧ (11, 12) ∈ g53E ∧ (11, 13) ∈ g53E := by decide

theorem GG_not_readLe_two (Φ : CNF3) (hΦ : Φ ≠ []) (k : ℕ) (hk : 0 < k)
    (side : Fin (gadgetCode Φ k).1 → Bool) (hb : IsBip (GG Φ k) side) :
    ¬ReadLe (GG Φ k) side 2 := by
  have hlen : 0 < Φ.length := List.length_pos_of_ne_nil hΦ
  have hnv : 0 < nvar Φ := by
    have hmem : (litAt Φ 0 0).1 ∈ vars Φ := (mem_vars Φ _).2 ⟨0, hlen, 0, by omega, rfl⟩
    exact List.length_pos_of_mem hmem
  have ht : TwinFree (GG Φ k) side := GG_twinFree Φ k hk side
  have h8 : (8 : ℕ∞) ≤ (GG Φ k).egirth :=
    le_trans (by exact_mod_cast (show 8 ≤ 8 * k + 4 by omega)) (GG_egirth Φ k hk)
  have ⟨e01, e12, e15, e57, e511, e78, e79, e1112, e1113⟩ := g53E_hub_edges
  have hn : NValid Φ k (.tr 0 true 0 0) := ⟨hnv, Nat.zero_le _, by simp⟩
  have hV : ∀ o : Fin 21, Valid Φ k (.nd (.tr 0 true 0 0) o.1) := fun o => ⟨hn, by omega⟩
  have hadj : ∀ a b : Fin 21, (a.1, b.1) ∈ g53E →
      (GG Φ k).Adj (vfin Φ k (.nd (.tr 0 true 0 0) a.1) (hV a))
        (vfin Φ k (.nd (.tr 0 true 0 0) b.1) (hV b)) :=
    fun a b hab => (gg_adj_vfin Φ k (hV a) (hV b)).2 (Or.inl (.node _ a.1 b.1 hn hab))
  have hne : ∀ a b : Fin 21, a ≠ b →
      vfin Φ k (.nd (.tr 0 true 0 0) a.1) (hV a) ≠
        vfin Φ k (.nd (.tr 0 true 0 0) b.1) (hV b) :=
    fun a b h heq => h (Fin.ext (by
      have := (vfin_inj Φ k (hV a) (hV b)).1 heq
      injection this))
  refine not_readLe_two_of_hub hb ht h8
    (c := vfin Φ k (.nd (.tr 0 true 0 0) 5) (hV 5))
    (v₁ := vfin Φ k (.nd (.tr 0 true 0 0) 1) (hV 1))
    (v₂ := vfin Φ k (.nd (.tr 0 true 0 0) 7) (hV 7))
    (v₃ := vfin Φ k (.nd (.tr 0 true 0 0) 11) (hV 11))
    (hne 1 7 (by decide)) (hne 1 11 (by decide)) (hne 7 11 (by decide))
    (hadj 1 5 e15).symm (hadj 5 7 e57) (hadj 5 11 e511) ?_
  intro v hv
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hv
  rcases hv with hv | hv | hv
  · rw [hv]
    exact ⟨vfin Φ k (.nd (.tr 0 true 0 0) 0) (hV 0),
      vfin Φ k (.nd (.tr 0 true 0 0) 2) (hV 2),
      hne 0 5 (by decide), hne 2 5 (by decide), hne 0 2 (by decide),
      hadj 0 1 e01, (hadj 1 2 e12).symm⟩
  · rw [hv]
    exact ⟨vfin Φ k (.nd (.tr 0 true 0 0) 8) (hV 8),
      vfin Φ k (.nd (.tr 0 true 0 0) 9) (hV 9),
      hne 8 5 (by decide), hne 9 5 (by decide), hne 8 9 (by decide),
      (hadj 7 8 e78).symm, (hadj 7 9 e79).symm⟩
  · rw [hv]
    exact ⟨vfin Φ k (.nd (.tr 0 true 0 0) 12) (hV 12),
      vfin Φ k (.nd (.tr 0 true 0 0) 13) (hV 13),
      hne 12 5 (by decide), hne 13 5 (by decide), hne 12 13 (by decide),
      (hadj 11 12 e1112).symm, (hadj 11 13 e1113).symm⟩

theorem GPhi_not_readLe_two_aux (Φ : CNF3) (hΦ : Φ ≠ []) (g : ℕ) (hg : 8 ≤ g)
    (side : Fin (gadgetCode Φ (padK g)).1 → Bool) (hb : IsBip (GPhi Φ g) side) :
    ¬ReadLe (GPhi Φ g) side 2 :=
  GG_not_readLe_two Φ hΦ (padK g) (by unfold padK; omega) side hb

end ReadabilityThreeBipartiteNpComplete
