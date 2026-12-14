module

public import AttainmentCarpet.MarkedTileLocalization

/-!
# A fixed normalized rectangle in the local image

Once marked tiles are localized, a point near the box center cannot
reach the boundary. Coverage and convergence fill the rectangle in
the image of the compact neighborhood.
-/

public section

open Set Filter
open scoped Topology

namespace AttainmentCarpet

private theorem closedBall_subset_box_of_no_boundary {l u z w : ℝ × ℝ} {r : ℝ}
    (hr : 0 < r) (hw : w ∈ Icc l.1 u.1 ×ˢ Icc l.2 u.2) (hwz : dist w z < r/4)
    (hB : ∀ b ∈ Icc l.1 u.1 ×ˢ Icc l.2 u.2,
      (b.1 = l.1 ∨ b.1 = u.1 ∨ b.2 = l.2 ∨ b.2 = u.2) → r < dist b z) :
    Metric.closedBall z r ⊆ Ioo l.1 u.1 ×ˢ Ioo l.2 u.2 := by
  have h₀ (s : ℝ) (hs : s ∈ Icc l.1 u.1) (hsb : s = l.1 ∨ s = u.1) : r < |s-z.1| := by
    have h := hB (s,w.2) ⟨hs,hw.2⟩ (hsb.imp id Or.inl)
    rw [Prod.dist_eq,lt_max_iff,Real.dist_eq,Real.dist_eq] at h
    have hv := (max_lt_iff.mp (show max (dist w.1 z.1) (dist w.2 z.2) < r/4 from hwz)).2
    rw [Real.dist_eq] at hv
    exact h.resolve_right (by linarith only [hv,hr])
  have h₁ (s : ℝ) (hs : s ∈ Icc l.2 u.2) (hsb : s = l.2 ∨ s = u.2) : r < |s-z.2| := by
    have h := hB (w.1,s) ⟨hw.1,hs⟩ (Or.inr (Or.inr hsb))
    rw [Prod.dist_eq,lt_max_iff,Real.dist_eq,Real.dist_eq] at h
    have hv := (max_lt_iff.mp (show max (dist w.1 z.1) (dist w.2 z.2) < r/4 from hwz)).1
    rw [Real.dist_eq] at hv
    exact h.resolve_left (by linarith only [hv,hr])
  have hBounds {a b s t : ℝ} (hw : s ∈ Icc a b) (hnear : |s-t| < r/4)
      (hla : r < |a-t|) (hub : r < |b-t|) : a < t-r ∧ t+r < b := by
    rw [← not_le,abs_le,not_and_or] at hla hub
    obtain ⟨hn₀,hn₁⟩ := abs_lt.mp hnear
    have ha := hw.1
    have hb := hw.2
    exact ⟨by rcases hla with h | h <;> linarith only [h,hn₁,ha,hr],
      by rcases hub with h | h <;> linarith only [h,hn₀,hb,hr]⟩
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq] at hwz
  have hb₀ := hBounds hw.1 hwz.1 (h₀ _ (left_mem_Icc.mpr (hw.1.1.trans hw.1.2)) (Or.inl rfl))
    (h₀ _ (right_mem_Icc.mpr (hw.1.1.trans hw.1.2)) (Or.inr rfl))
  have hb₁ := hBounds hw.2 hwz.2 (h₁ _ (left_mem_Icc.mpr (hw.2.1.trans hw.2.2)) (Or.inl rfl))
    (h₁ _ (right_mem_Icc.mpr (hw.2.1.trans hw.2.2)) (Or.inr rfl))
  intro v hv
  rw [Metric.mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq,abs_le,abs_le] at hv
  exact ⟨⟨by linarith only [hv.1.1,hb₀.1],by linarith only [hv.1.2,hb₀.2]⟩,
    ⟨by linarith only [hv.2.1,hb₁.1],by linarith only [hv.2.2,hb₁.2]⟩⟩

namespace ConvergentModelTiling

variable {K : Set Carpet} {F : Carpet → ℝ × ℝ}

theorem eventually_closedBall_in_open_box (T : ConvergentModelTiling K F)
    (hF : ContinuousOn F K) {k : ℕ} (A : Vertex k)
    (hAK : gridCellInterior A ⊆ K) {V : Set Carpet} (hVO : closure V ⊆ gridCellInterior A)
    {x : Carpet} (hx : x ∈ gridCellInterior A) {r : ℝ} (hr : 0 < r)
    (hlocal : ∀ᶠ j in atTop, ∀ e : ↥(edges (T.k j+T.m j)),
      (T.tile j e ∩ Metric.closedBall (F x) r).Nonempty → T.InModelNeighborhood V j e) :
    ∀ᶠ j in atTop, Metric.closedBall (F x) r ⊆
      Ioo (T.lo j).1 (T.hi j).1 ×ˢ Ioo (T.lo j).2 (T.hi j).2 := by
  obtain ⟨e,z,hz,_,hzlim⟩ := T.exists_tile_samples hF (isOpen_gridCellInterior A) hAK hx
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  have hb := eventually_buffered_vertices_on_compact A isClosed_closure.isCompact hVO
  filter_upwards [hlocal,T.depth.eventually hb,
    Metric.tendsto_nhds.mp hzlim (r/4) (by linarith only [hr])] with j hloc hdepth hnear
  apply closedBall_subset_box_of_no_boundary hr (T.tile_subset_box j _ (hz j)) hnear
  intro w hw hB
  by_contra! hnear'
  obtain ⟨g,hg,hgB⟩ := T.perimeter_tile j w hw hB
  obtain ⟨f,rfl,hfv⟩ := hloc g ⟨w,hg,hnear'⟩
  have h₁ := hdepth f.val.1 (edgeMidpointInCarpet f)
    (edgeMidpointInCarpet_mem_cells f).1 (subset_closure hfv)
  have h₂ := hdepth f.val.2 (edgeMidpointInCarpet f)
    (edgeMidpointInCarpet_mem_cells f).2 (subset_closure hfv)
  exact hgB.elim (not_onWholeGridBoundary_subcell_of_buffered (T.cell j) _ h₁)
    (not_onWholeGridBoundary_subcell_of_buffered (T.cell j) _ h₂)

theorem closedBall_subset_image_of_local_tiles (T : ConvergentModelTiling K F)
    (hF : ContinuousOn F K) {V : Set Carpet} (hVK : closure V ⊆ K) {z : ℝ × ℝ} {r : ℝ}
    (hlocal : ∀ᶠ j in atTop, ∀ e : ↥(edges (T.k j+T.m j)),
      (T.tile j e ∩ Metric.closedBall z r).Nonempty → T.InModelNeighborhood V j e)
    (hbox : ∀ᶠ j in atTop, Metric.closedBall z r ⊆ T.box j) :
    Metric.closedBall z r ⊆ F '' closure V := by
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  have hC : IsCompact (F '' closure V) :=
    isClosed_closure.isCompact.image_of_continuousOn (hF.mono hVK)
  intro w hw
  rw [← hC.isClosed.closure_eq,Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨j,hj,hjB,hjP⟩ := (hlocal.and (hbox.and (T.proximity (ε/2) (half_pos hε)))).exists
  have hwB : w ∈ T.box j := hjB hw
  change w ∈ Icc (T.lo j).1 (T.hi j).1 ×ˢ Icc (T.lo j).2 (T.hi j).2 at hwB
  rw [← T.covering j] at hwB
  obtain ⟨g,hg⟩ := mem_iUnion.mp hwB
  obtain ⟨e,rfl,he⟩ := hj g ⟨w,hg,hw⟩
  have hprox := hjP e (hVK (subset_closure he)) hg
  exact ⟨F (edgeMidpointInCarpet e),mem_image_of_mem F (subset_closure he),hprox.trans_lt (half_lt_self hε)⟩

theorem preimage_in_closure_of_local_tiles (T : ConvergentModelTiling K F)
    (hF : ContinuousOn F K) {O V : Set Carpet} (hO : IsOpen O) (hOK : O ⊆ K)
    {z : ℝ × ℝ} {r : ℝ} (hr : 0 < r)
    (hlocal : ∀ᶠ j in atTop, ∀ e : ↥(edges (T.k j+T.m j)),
      (T.tile j e ∩ Metric.closedBall z r).Nonempty → T.InModelNeighborhood V j e)
    {y : Carpet} (hy : y ∈ O) (hY : F y = z) : y ∈ closure V := by
  obtain ⟨e,w,hw,helim,hwlim⟩ := T.exists_tile_samples hF hO hOK hy
  rw [hY] at hwlim
  apply isClosed_closure.mem_of_tendsto helim
  filter_upwards [hlocal,Metric.tendsto_nhds.mp hwlim r hr] with j hj hnear
  obtain ⟨f,hfe,hf⟩ := hj _ ⟨w j,hw j,hnear.le⟩
  exact subset_closure ((subcellEdge (T.cell j)).injective hfe ▸ hf)

end ConvergentModelTiling

end AttainmentCarpet
