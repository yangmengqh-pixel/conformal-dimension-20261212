module

public import AttainmentCarpet.TerminalCirculation
public import AttainmentCarpet.CycleRotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Terminal paths have the total source mass

The cycle decomposition preserves signs on the spokes. A simple cycle
that visits the pole uses exactly one outgoing spoke. The weights of
these cycles sum to the source mass.
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet.FaceGraph

variable {E V : Type*} (D : FaceGraph E V)

private theorem sum_map_sub {α : Type*} (L : List α) (f g : α → ℝ) :
    (L.map (fun x ↦ f x - g x)).sum = (L.map f).sum - (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, ih]; ring

theorem cycle_current_nonneg_of_decomposition {J : E → ℝ} {e : E}
    {L : List (ℝ × D.CycleOnEdges)} (hpos : ∀ w ∈ L, 0 < w.1)
    (hs : (L.map (fun w ↦ w.1 * w.2.current e)).sum = J e)
    (ha : (L.map (fun w ↦ w.1 * |w.2.current e|)).sum = |J e|)
    (hJ : 0 ≤ J e) {w : ℝ × D.CycleOnEdges} (hw : w ∈ L) :
    0 ≤ w.2.current e := by
  let F (z : ℝ × D.CycleOnEdges) := z.1 * (|z.2.current e| - z.2.current e)
  have hnon (z : ℝ × D.CycleOnEdges) (hz : z ∈ L) : 0 ≤ F z :=
    mul_nonneg (hpos z hz).le (sub_nonneg.mpr (le_abs_self _))
  have hsum : (L.map F).sum = 0 := by
    simp only [F, mul_sub, sum_map_sub, hs, ha, abs_of_nonneg hJ, sub_self]
  have hf := List.all_zero_of_le_zero_le_of_sum_eq_zero (fun r hr ↦ by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
    exact hnon z hz) hsum (List.mem_map.mpr ⟨w, hw, rfl⟩)
  exact abs_eq_self.mp (sub_eq_zero.mp ((mul_eq_zero.mp hf).resolve_left (hpos w hw).ne'))

theorem CycleOnEdges.source_edge_index_of_nonzero [Fintype V]
    {A : D.terminalAugmentedGraph.CycleOnEdges} {v : V}
    (hpos : 0 < A.current (Sum.inr (Sum.inl v))) :
    ∃ i : Fin A.length, A.edge i = Sum.inr (Sum.inl v) ∧ A.vertex i = none ∧ A.sign i = 1 := by
  have hmem : Sum.inr (Sum.inl v) ∈ range A.edge := by
    by_contra h
    exact hpos.ne' (A.current_eq_zero_of_not_mem_range h)
  obtain ⟨i, hi⟩ := hmem
  have hsign : 0 < A.sign i := by
    rwa [← hi, A.current_on_edge] at hpos
  rcases A.orientation i with ⟨hs, ht, _⟩ | ⟨hs, _, _⟩
  · rw [hi] at ht
    exact ⟨i, hi, ht.symm, hs⟩
  · rw [hs] at hsign
    exact (by linarith : False).elim

theorem CycleOnEdges.source_edge_of_pole [Fintype V]
    {A : D.terminalAugmentedGraph.CycleOnEdges}
    (hμ : ∀ v, 0 ≤ A.current (Sum.inr (Sum.inl v)))
    (hν : ∀ v, 0 ≤ A.current (Sum.inr (Sum.inr v)))
    {i : Fin A.length} (hi : A.vertex i = none) :
    ∃ v, A.edge i = Sum.inr (Sum.inl v) ∧ A.sign i = 1 := by
  rcases A.orientation i with ⟨hs, ht, _⟩ | ⟨hs, ht, _⟩
  · rw [hi] at ht
    rcases he : A.edge i with e | (v | v)
    · rw [he] at ht
      contradiction
    · exact ⟨v, rfl, hs⟩
    · rw [he] at ht
      contradiction
  · rw [hi] at ht
    rcases he : A.edge i with e | (v | v)
    · rw [he] at ht
      contradiction
    · have h := hμ v
      rw [← he, A.current_on_edge, hs] at h
      linarith
    · have h := hν v
      rw [← he, A.current_on_edge, hs] at h
      linarith

theorem CycleOnEdges.source_mass_eq_pole_indicator [Fintype V]
    (A : D.terminalAugmentedGraph.CycleOnEdges)
    (hμ : ∀ v, 0 ≤ A.current (Sum.inr (Sum.inl v)))
    (hν : ∀ v, 0 ≤ A.current (Sum.inr (Sum.inr v))) :
    (∑ v, |A.current (Sum.inr (Sum.inl v))|) =
      (by classical exact if ∃ i : Fin A.length, A.vertex i = none then (1 : ℝ) else 0) := by
  classical
  by_cases h : ∃ i : Fin A.length, A.vertex i = none
  · rw [ite_eq_left h]
    obtain ⟨i, hi⟩ := h
    obtain ⟨v, hv, hsign⟩ := A.source_edge_of_pole D hμ hν hi
    rw [Finset.sum_eq_single_of_mem v (Finset.mem_univ _)]
    · rw [← hv, A.current_on_edge, hsign, abs_one]
    · intro u _ hne
      apply abs_eq_zero.mpr
      by_contra hn
      obtain ⟨j, hj, hj', _⟩ := A.source_edge_index_of_nonzero D
        (lt_of_le_of_ne (hμ u) (fun hzero ↦ hn hzero.symm))
      have he := Fin.ext (A.distinct j.isLt i.isLt (hj'.trans hi.symm))
      rw [he, hv, Sum.inr.injEq, Sum.inl.injEq] at hj
      exact hne hj.symm
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro v _
    apply abs_eq_zero.mpr
    by_contra hn
    obtain ⟨i, _, hi, _⟩ := A.source_edge_index_of_nonzero D
      (lt_of_le_of_ne (hμ v) (fun hzero ↦ hn hzero.symm))
    exact h ⟨i, hi⟩

private theorem sum_list_map_comm {α β : Type*} (s : Finset α) (L : List β) (F : α → β → ℝ) :
    (∑ a ∈ s, (L.map (F a)).sum) = (L.map (fun b ↦ ∑ a ∈ s, F a b)).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem terminal_cycle_weight_eq_source_mass [Fintype V]
    {J : E → ℝ} {μ ν : V → ℝ}
    (hμ : ∀ v, 0 ≤ μ v) (hν : ∀ v, 0 ≤ ν v)
    {L : List (ℝ × D.terminalAugmentedGraph.CycleOnEdges)}
    (hpos : ∀ w ∈ L, 0 < w.1)
    (hL : ∀ e ∈ D.terminalAugmentedGraph.edges,
      (L.map (fun w ↦ w.1 * w.2.current e)).sum = terminalAugmentedCurrent J μ ν e ∧
      (L.map (fun w ↦ w.1 * |w.2.current e|)).sum = |terminalAugmentedCurrent J μ ν e|) :
    (by classical exact (L.map (fun w ↦
      if ∃ i : Fin w.2.length, w.2.vertex i = none then w.1 else 0)).sum) = ∑ v, μ v := by
  classical
  have hsource (v : V) : Sum.inr (Sum.inl v) ∈ D.terminalAugmentedGraph.edges :=
    Finset.mem_disjSum.mpr (Or.inr ⟨Sum.inl v, Finset.mem_univ _, rfl⟩)
  have hsink (v : V) : Sum.inr (Sum.inr v) ∈ D.terminalAugmentedGraph.edges :=
    Finset.mem_disjSum.mpr (Or.inr ⟨Sum.inr v, Finset.mem_univ _, rfl⟩)
  symm
  calc
    _ = ∑ v : V, (L.map (fun w ↦ w.1 * |w.2.current (Sum.inr (Sum.inl v))|)).sum := by
      apply Finset.sum_congr rfl
      intro v _
      exact ((hL _ (hsource v)).2.trans (abs_of_nonneg (hμ v))).symm
    _ = _ := by
      rw [sum_list_map_comm]
      apply congrArg List.sum
      apply List.map_congr_left
      intro w hw
      have hm (v : V) : 0 ≤ w.2.current (Sum.inr (Sum.inl v)) :=
        D.terminalAugmentedGraph.cycle_current_nonneg_of_decomposition hpos
          (hL _ (hsource v)).1 (hL _ (hsource v)).2 (hμ v) hw
      have hn (v : V) : 0 ≤ w.2.current (Sum.inr (Sum.inr v)) :=
        D.terminalAugmentedGraph.cycle_current_nonneg_of_decomposition hpos
          (hL _ (hsink v)).1 (hL _ (hsink v)).2 (hν v) hw
      rw [← Finset.mul_sum, w.2.source_mass_eq_pole_indicator D hm hn]
      split_ifs <;> simp

end AttainmentCarpet.FaceGraph
