module

public import AttainmentCarpet.TerminalCyclePaths
public import AttainmentCarpet.ClosedRingVoltage

/-!
# Weighted variation along the source-to-sink paths of a finite flow

Each pole cycle reads as an original path with no repeated edges. The
absolute-current decomposition pays for the variation along all such
paths with the total terminal weight.
-/

public section

open scoped BigOperators

namespace AttainmentCarpet

theorem abs_sub_terminalPath_vertices_le_weightedVariation {n : ℕ}
    {A : (primalFaceGraph n).terminalAugmentedGraph.CycleOnEdges}
    (P : (primalFaceGraph n).CycleTerminalPath A) (h : Vertex n → ℝ)
    {i j : ℕ} (hi : i ≤ P.length) (hj : j ≤ P.length) :
    |h (P.vertex j) - h (P.vertex i)| ≤
      ∑ e ∈ edges n, |h e.2 - h e.1| * |A.current (Sum.inl e)| := by
  let F (e : Vertex n × Vertex n) := |h e.2 - h e.1| * |A.current (Sum.inl e)|
  let T := Finset.univ.map P.edge
  have hT : T ⊆ edges n := fun e he ↦ by
    obtain ⟨k, _, rfl⟩ := Finset.mem_map.mp he
    exact P.edge_mem k
  have hsum : (∑ e ∈ T, F e) = ∑ k : Fin P.length,
      |h (P.vertex (k.val + 1)) - h (P.vertex k)| := by
    rw [Finset.sum_map]
    apply Finset.sum_congr rfl
    intro k _
    simp only [F, P.edge_current, mul_one]
    rcases P.orientation k with ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩
    · change (P.edge k).1 = P.vertex k at h₀
      change (P.edge k).2 = P.vertex (k.val + 1) at h₁
      rw [h₀, h₁]
    · change (P.edge k).2 = P.vertex k at h₀
      change (P.edge k).1 = P.vertex (k.val + 1) at h₁
      rw [h₀, h₁, abs_sub_comm]
  have hb : |h (P.vertex j) - h (P.vertex i)| ≤ ∑ e ∈ T, F e := by
    rw [hsum, Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ |h (P.vertex (k + 1)) - h (P.vertex k)|)]
    rcases le_total i j with hij | hij
    · exact abs_sub_le_sum_succ_of_le (h ∘ P.vertex) hij hj
    · rw [abs_sub_comm]
      exact abs_sub_le_sum_succ_of_le (h ∘ P.vertex) hij hi
  exact hb.trans (Finset.sum_le_sum_of_subset_of_nonneg hT fun _ _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))

private theorem nonzero_of_cycle_term {E V : Type*} [Fintype V] (D : FaceGraph E V)
    {J : E → ℝ} {μ ν : V → ℝ}
    {L : List (ℝ × D.terminalAugmentedGraph.CycleOnEdges)}
    (hpos : ∀ w ∈ L, 0 < w.1)
    (hL : ∀ e ∈ D.terminalAugmentedGraph.edges,
      (L.map (fun w ↦ w.1 * |w.2.current e|)).sum = |FaceGraph.terminalAugmentedCurrent J μ ν e|)
    {w : ℝ × D.terminalAugmentedGraph.CycleOnEdges} (hw : w ∈ L)
    {e : E ⊕ (V ⊕ V)} (he : e ∈ D.terminalAugmentedGraph.edges)
    (hc : w.2.current e ≠ 0) :
    FaceGraph.terminalAugmentedCurrent J μ ν e ≠ 0 := by
  intro hn
  have hs := hL e he
  rw [hn, abs_zero] at hs
  have h := List.all_zero_of_le_zero_le_of_sum_eq_zero (fun r hr ↦ by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
    exact mul_nonneg (hpos z hz).le (abs_nonneg _)) hs
    (List.mem_map.mpr ⟨w, hw, rfl⟩)
  exact hc (abs_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hpos w hw).ne'))

theorem voltage_sub_le_terminalCurrentVariation {n : ℕ}
    {J : Vertex n × Vertex n → ℝ} {μ ν : Vertex n → ℝ}
    (hJ : ∀ v, vertexCharge J v = ν v - μ v)
    (hμ : ∀ v, 0 ≤ μ v) (hν : ∀ v, 0 ≤ ν v)
    (hμ₁ : ∑ v, μ v = 1) (hν₁ : ∑ v, ν v = 1)
    (h : Vertex n → ℝ) {a b : Vertex n}
    (hpath : ∀ {A : (primalFaceGraph n).terminalAugmentedGraph.CycleOnEdges}
      (P : (primalFaceGraph n).CycleTerminalPath A), μ (P.vertex 0) ≠ 0 →
      ν (P.vertex P.length) ≠ 0 → (∀ i, J (P.edge i) ≠ 0) →
      ∃ i j : ℕ, i ≤ P.length ∧ j ≤ P.length ∧ h (P.vertex i) ≤ h a ∧ h b ≤ h (P.vertex j)) :
    h b - h a ≤ ∑ e ∈ edges n, |h e.2 - h e.1| * |J e| := by
  classical
  let D := primalFaceGraph n
  let T := D.terminalAugmentedGraph
  let A := FaceGraph.terminalAugmentedCurrent J μ ν
  obtain ⟨L, hpos, hL⟩ := D.exists_terminalAugmented_cycleDecomposition hJ (hν₁.trans hμ₁.symm)
  let W (w : ℝ × T.CycleOnEdges) := if ∃ i : Fin w.2.length, w.2.vertex i = none then w.1 else 0
  let F (e : Vertex n × Vertex n) := |h e.2 - h e.1|
  let V (C : T.CycleOnEdges) := ∑ e ∈ edges n, F e * |C.current (Sum.inl e)|
  have hW : (L.map W).sum = 1 := (D.terminal_cycle_weight_eq_source_mass hμ hν hpos hL).trans hμ₁
  have hsource (z : Vertex n) : Sum.inr (Sum.inl z) ∈ T.edges :=
    Finset.mem_disjSum.mpr (Or.inr ⟨Sum.inl z, Finset.mem_univ _, rfl⟩)
  have hsink (z : Vertex n) : Sum.inr (Sum.inr z) ∈ T.edges :=
    Finset.mem_disjSum.mpr (Or.inr ⟨Sum.inr z, Finset.mem_univ _, rfl⟩)
  have hedge (e : Vertex n × Vertex n) (he : e ∈ edges n) : Sum.inl e ∈ T.edges :=
    Finset.mem_disjSum.mpr (Or.inl ⟨e, he, rfl⟩)
  have hpoint (w : ℝ × T.CycleOnEdges) (hw : w ∈ L) :
      W w * (h b - h a) ≤ w.1 * V w.2 := by
    dsimp only [W]
    split_ifs with hPole
    · have hNon {e : (Vertex n × Vertex n) ⊕ (Vertex n ⊕ Vertex n)} (he : e ∈ T.edges)
          (hc : w.2.current e ≠ 0) : A e ≠ 0 :=
        nonzero_of_cycle_term D hpos (fun e he ↦ (hL e he).2) hw he hc
      have hμw (z : Vertex n) : 0 ≤ w.2.current (Sum.inr (Sum.inl z)) :=
        T.cycle_current_nonneg_of_decomposition hpos (hL _ (hsource z)).1
          (hL _ (hsource z)).2 (hμ z) hw
      have hνw (z : Vertex n) : 0 ≤ w.2.current (Sum.inr (Sum.inr z)) :=
        T.cycle_current_nonneg_of_decomposition hpos (hL _ (hsink z)).1
          (hL _ (hsink z)).2 (hν z) hw
      obtain ⟨i, hi⟩ := hPole
      obtain ⟨P⟩ := D.exists_cycleTerminalPath hμw hνw hi
      have hμP : μ (P.vertex 0) ≠ 0 := hNon (hsource _) (by rw [P.source_current]; exact one_ne_zero)
      have hνP : ν (P.vertex P.length) ≠ 0 := hNon (hsink _) (by rw [P.sink_current]; exact one_ne_zero)
      have hJP (i : Fin P.length) : J (P.edge i) ≠ 0 :=
        hNon (hedge _ (P.edge_mem i)) fun hz ↦ by have h := P.edge_current i; rw [hz, abs_zero] at h; norm_num at h
      obtain ⟨i, j, hi, hj, h₁, h₂⟩ := hpath P hμP hνP hJP
      have hle := (sub_le_sub h₂ h₁).trans ((le_abs_self _).trans
        (abs_sub_terminalPath_vertices_le_weightedVariation P h hi hj))
      exact mul_le_mul_of_nonneg_left hle (hpos w hw).le
    · rw [zero_mul]
      exact mul_nonneg (hpos w hw).le (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
  calc
    h b - h a = (L.map W).sum * (h b - h a) := by rw [hW, one_mul]
    _ = (L.map (fun w ↦ W w * (h b - h a))).sum := (List.sum_map_mul_right ..).symm
    _ ≤ (L.map (fun w ↦ w.1 * V w.2)).sum := sum_map_le_sum_map L hpoint
    _ = ∑ e ∈ edges n, F e * |J e| := by
      simp only [V, Finset.mul_sum]
      rw [← sum_list_map_comm]
      apply Finset.sum_congr rfl
      intro e he
      calc
        _ = (L.map (fun w ↦ F e * (w.1 * |w.2.current (Sum.inl e)|))).sum := by
          apply congrArg List.sum
          apply List.map_congr_left
          intro w _
          ring
        _ = _ := by rw [List.sum_map_mul_left, (hL _ (hedge e he)).2]; rfl

end AttainmentCarpet
