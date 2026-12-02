/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import ReadabilityThreeBipartiteNpComplete.Defs

set_option autoImplicit false

/-! `connectify` keeps satisfiability, and with at least one clause its incidence graph is
connected: every variable `i` shares the clause `(xᵢ ∨ ¬xᵢ ∨ w)` with the fresh variable `w`. -/

@[expose] public section

namespace ReadabilityThreeBipartiteNpComplete.Red

open ReadabilityThreeBipartiteNpComplete

/-- The fresh variable of `connectify`. -/
def wv (Φ : CNF3) : ℕ := (vars Φ).foldr max 0 + 1

/-- The clause `(xᵢ ∨ ¬xᵢ ∨ w)` added by `connectify`. -/
def cc (Φ : CNF3) (i : ℕ) : Clause := ((i, true), (i, false), (wv Φ, true))

theorem connectify_eq (Φ : CNF3) : connectify Φ = Φ ++ (vars Φ).map (cc Φ) := rfl

theorem cc_vars (Φ : CNF3) (i : ℕ) : (cc Φ i).lits.map Prod.fst = [i, i, wv Φ] := rfl

theorem mem_vars_iff (Φ : CNF3) (v : ℕ) :
    v ∈ vars Φ ↔ ∃ C ∈ Φ, v ∈ C.lits.map Prod.fst := by
  simp only [vars, List.mem_dedup, List.mem_map, List.mem_flatMap]
  constructor
  · rintro ⟨l, ⟨C, hC, hl⟩, rfl⟩
    exact ⟨C, hC, l, hl, rfl⟩
  · rintro ⟨C, hC, l, hl, rfl⟩
    exact ⟨l, ⟨C, hC, hl⟩, rfl⟩

theorem vars_ne_nil (Φ : CNF3) (hΦ : Φ ≠ []) : ∃ i, i ∈ vars Φ := by
  obtain ⟨C, Ψ, rfl⟩ := List.exists_cons_of_ne_nil hΦ
  exact ⟨C.1.1, (mem_vars_iff _ _).2 ⟨C, List.mem_cons_self .., by simp [Clause.lits]⟩⟩

theorem mem_vars_connectify (Φ : CNF3) (hΦ : Φ ≠ []) (v : ℕ) :
    v ∈ vars (connectify Φ) ↔ v ∈ vars Φ ∨ v = wv Φ := by
  rw [mem_vars_iff, connectify_eq]
  constructor
  · rintro ⟨C, hC, hv⟩
    rcases List.mem_append.1 hC with hC | hC
    · exact Or.inl ((mem_vars_iff _ _).2 ⟨C, hC, hv⟩)
    · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hC
      rw [cc_vars] at hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl
      · exact Or.inl hi
      · exact Or.inl hi
      · exact Or.inr rfl
  · rintro (hv | rfl)
    · obtain ⟨C, hC, hv⟩ := (mem_vars_iff _ _).1 hv
      exact ⟨C, List.mem_append_left _ hC, hv⟩
    · obtain ⟨i, hi⟩ := vars_ne_nil Φ hΦ
      exact ⟨cc Φ i, List.mem_append_right _ (List.mem_map_of_mem hi), by simp [cc_vars]⟩

theorem length_connectify (Φ : CNF3) :
    (connectify Φ).length = Φ.length + (vars Φ).length := by
  simp [connectify_eq]

theorem getElem_connectify_left (Φ : CNF3) (c : ℕ) (hc : c < Φ.length)
    (h : c < (connectify Φ).length) : (connectify Φ)[c] = Φ[c] := by
  simp only [connectify_eq]
  exact List.getElem_append_left hc

theorem getElem_connectify_right (Φ : CNF3) (p : ℕ) (hp : p < (vars Φ).length)
    (h : Φ.length + p < (connectify Φ).length) :
    (connectify Φ)[Φ.length + p] = cc Φ (vars Φ)[p] := by
  simp only [connectify_eq]
  rw [List.getElem_append_right (by omega)]
  simp

theorem incidence_adj (Φ : CNF3) (c : Fin Φ.length) (j : Fin (vars Φ).length) :
    (incidenceGraph Φ).Adj (.inl c) (.inr j) ↔ (vars Φ)[j] ∈ Φ[c].lits.map Prod.fst := by
  simp [incidenceGraph, SimpleGraph.fromRel_adj]

end ReadabilityThreeBipartiteNpComplete.Red

namespace ReadabilityThreeBipartiteNpComplete

open Red

theorem connectify_sat_aux (Φ : CNF3) : Sat (connectify Φ) ↔ Sat Φ := by
  constructor
  · rintro ⟨α, h⟩
    exact ⟨α, fun C hC => h C (by rw [connectify_eq]; exact List.mem_append_left _ hC)⟩
  · rintro ⟨α, h⟩
    refine ⟨α, fun C hC => ?_⟩
    rw [connectify_eq] at hC
    rcases List.mem_append.1 hC with hC | hC
    · exact h C hC
    · obtain ⟨i, -, rfl⟩ := List.mem_map.1 hC
      cases hα : α i
      · exact ⟨(i, false), by simp [cc, Clause.lits], hα⟩
      · exact ⟨(i, true), by simp [cc, Clause.lits], hα⟩

theorem connectify_connected_aux (Φ : CNF3) (hΦ : Φ ≠ []) :
    (incidenceGraph (connectify Φ)).Connected := by
  have hlen := length_connectify Φ
  obtain ⟨y, hy, hyw⟩ :=
    List.getElem_of_mem ((mem_vars_connectify Φ hΦ (wv Φ)).2 (Or.inr rfl))
  let Y : Fin (vars (connectify Φ)).length := ⟨y, hy⟩
  -- The clause `cc Φ (vars Φ)[p]` sits at `m + p` and meets `w` and `(vars Φ)[p]`.
  have hcc : ∀ p (hp : p < (vars Φ).length),
      (incidenceGraph (connectify Φ)).Adj (.inl ⟨Φ.length + p, by omega⟩) (.inr Y) ∧
      ∀ j : Fin (vars (connectify Φ)).length, (vars (connectify Φ))[j.1] = (vars Φ)[p] →
        (incidenceGraph (connectify Φ)).Adj (.inl ⟨Φ.length + p, by omega⟩) (.inr j) := by
    intro p hp
    have hg := getElem_connectify_right Φ p hp (by omega)
    refine ⟨?_, fun j hj => ?_⟩
    · rw [incidence_adj]
      simp only [Fin.getElem_fin, hg, cc_vars]
      simp [Y, hyw]
    · rw [incidence_adj]
      simp only [Fin.getElem_fin, hg, cc_vars]
      simp [hj]
  have hvar : ∀ j : Fin (vars (connectify Φ)).length,
      (incidenceGraph (connectify Φ)).Reachable (.inr j) (.inr Y) := by
    intro j
    rcases (mem_vars_connectify Φ hΦ _).1 (List.getElem_mem j.2) with hv | hv
    · obtain ⟨p, hp, hpv⟩ := List.getElem_of_mem hv
      obtain ⟨h1, h2⟩ := hcc p hp
      exact (h2 j hpv.symm).symm.reachable.trans h1.reachable
    · have : j = Y := by
        apply Fin.ext
        exact (List.Nodup.getElem_inj_iff (List.nodup_dedup _)).1 (hv.trans hyw.symm)
      rw [this]
  have hcl : ∀ c : Fin (connectify Φ).length,
      (incidenceGraph (connectify Φ)).Reachable (.inl c) (.inr Y) := by
    intro c
    by_cases hc : c.1 < Φ.length
    · have hv : Φ[c.1].1.1 ∈ vars (connectify Φ) :=
        (mem_vars_connectify Φ hΦ _).2 (Or.inl ((mem_vars_iff _ _).2
          ⟨Φ[c.1], List.getElem_mem hc, by simp [Clause.lits]⟩))
      obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem hv
      have hadj : (incidenceGraph (connectify Φ)).Adj (.inl c) (.inr ⟨j, hj⟩) := by
        rw [incidence_adj]
        simp only [Fin.getElem_fin, hjv, getElem_connectify_left Φ c.1 hc]
        simp [Clause.lits]
      exact hadj.reachable.trans (hvar _)
    · obtain ⟨p, hp⟩ : ∃ p, c.1 = Φ.length + p := ⟨c.1 - Φ.length, by omega⟩
      have hp' : p < (vars Φ).length := by have := c.2; omega
      have : c = ⟨Φ.length + p, by omega⟩ := Fin.ext hp
      rw [this]
      exact (hcc p hp').1.reachable
  have hr : ∀ a, (incidenceGraph (connectify Φ)).Reachable a (.inr Y) := by
    rintro (c | j)
    · exact hcl c
    · exact hvar j
  exact (SimpleGraph.connected_iff _).2 ⟨fun a b => (hr a).trans (hr b).symm, ⟨.inr Y⟩⟩

end ReadabilityThreeBipartiteNpComplete
