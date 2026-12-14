module

public import AttainmentCarpet.ConvergentModelTiling
public import AttainmentCarpet.FaceCellSupport

/-!
# Values at faces of endpoint tiles

Any midpoint of a marked model tile approaches the endpoint fibre.
Compactness and constancy on that fibre give a uniform estimate on
the face values of all such tiles.
-/

public section

open Set Filter
open scoped Topology

namespace AttainmentCarpet

theorem near_compact_fibre_value {X Y : Type*} [TopologicalSpace X] [T2Space X] [MetricSpace Y]
    {K : Set X} (hK : IsCompact K) {F : X → Y} {H : X → ℝ}
    (hF : ContinuousOn F K) (hH : ContinuousOn H K)
    {z : Y} {c : ℝ} (hfib : ∀ x ∈ K, F x = z → H x = c) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ K, dist (F x) z ≤ δ → |H x-c| < ε := by
  let B := K ∩ H ⁻¹' ({v : ℝ | ε ≤ |v-c|})
  have hclosed : IsClosed {v : ℝ | ε ≤ |v-c|} :=
    isClosed_le continuous_const (continuous_id.sub continuous_const).abs
  have hB : IsCompact B :=
    hK.of_isClosed_subset (hH.preimage_isClosed_of_isClosed hK.isClosed hclosed) inter_subset_left
  have hF' : IsClosed (F '' B) := (hB.image_of_continuousOn (hF.mono inter_subset_left)).isClosed
  have hz : z ∉ F '' B := by
    rintro ⟨x,⟨hx,hεx⟩,rfl⟩
    have h := hfib x hx rfl
    change ε ≤ |H x-c| at hεx
    rw [h,sub_self,abs_zero] at hεx
    exact hε.not_ge hεx
  obtain ⟨δ,hδ,hball⟩ := Metric.isOpen_iff.mp hF'.isOpen_compl z hz
  refine ⟨δ/2,half_pos hδ,fun x hx hdist ↦ ?_⟩
  by_contra! h
  exact (hball (Metric.mem_ball.mpr (hdist.trans_lt (half_lt_self hδ)))) ⟨x,⟨hx,h⟩,rfl⟩

theorem ConvergentModelTiling.eventually_endpoint_face_values
    {K K' : Set Carpet} {F : Carpet → ℝ × ℝ} (T : ConvergentModelTiling K F)
    (hK' : IsCompact K') (hK : K' ⊆ K) (hF : ContinuousOn F K)
    (H : Carpet → ℝ) (hH : ContinuousOn H K')
    (Hj : ∀ j, GridFace (T.m j) → ℝ)
    (hconv : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ x ∈ K', ∀ a : Vertex (T.m j),
      x ∈ gridCellInCarpet a → ∀ f, CellTouchesFace a f → |Hj j f-H x| < ε)
    {z : ℝ × ℝ} {c : ℝ} (hfib : ∀ x ∈ K', F x = z → H x = c) :
    ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ e : ↥(edges (T.m j)),
      edgeMidpointInCarpet e ∈ K' → z ∈ T.tile j (subcellEdge (T.cell j) e) →
      ∀ f ∈ ({leftFace e.val,rightFace e.val} : Set (GridFace (T.m j))), |Hj j f-c| < ε := by
  intro ε hε
  obtain ⟨δ,hδ,hnear⟩ := near_compact_fibre_value hK' (hF.mono hK) hH hfib (half_pos hε)
  filter_upwards [T.proximity δ hδ,hconv (ε/2) (half_pos hε)] with j hP hC
  intro e he hz f hf
  let x := edgeMidpointInCarpet e
  have hd : dist (F x) z ≤ δ := by
    rw [dist_comm]
    exact Metric.mem_closedBall.mp (hP e (hK he) hz)
  have hFnear := hnear x he hd
  have hf' : CellTouchesFace e.val.1 f := by
    rw [mem_insert_iff,mem_singleton_iff] at hf
    rcases hf with rfl | rfl
    · exact (cellTouchesFace_left_right e).1
    · exact (cellTouchesFace_left_right e).2.2.1
  have hHnear := hC x he e.val.1 (edgeMidpointInCarpet_mem_cells e).1 f hf'
  rw [show Hj j f-c = (Hj j f-H x)+(H x-c) by ring]
  exact (abs_add_le _ _).trans_lt (by linarith only [hHnear,hFnear])

end AttainmentCarpet
