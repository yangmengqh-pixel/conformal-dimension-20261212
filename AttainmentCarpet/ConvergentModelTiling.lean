module

public import AttainmentCarpet.ModelTileSampling
public import AttainmentCarpet.RescaledTiling
public import AttainmentCarpet.NormalizedVerticalPath

/-!
# A sequence of whole tilings viewed from restricted cells

The convergence condition concerns only model midpoints. The box and
marked paths retain the original graph and are available outside the model.
-/

public section

open Set Filter Relation
open scoped Topology

namespace AttainmentCarpet

structure ConvergentModelTiling (K : Set Carpet) (F : Carpet → ℝ × ℝ) where
  k : ℕ → ℕ
  m : ℕ → ℕ
  cell : ∀ j, Vertex (k j)
  depth : Tendsto m atTop atTop
  depth_pos : ∀ j, 0 < m j
  lo : ℕ → ℝ × ℝ
  hi : ℕ → ℝ × ℝ
  voltage : ∀ j, Vertex (k j+m j) → ℝ
  stream : ∀ j, GridFace (k j+m j) → ℝ
  tile : ∀ j, ↥(edges (k j+m j)) → Set (ℝ × ℝ)
  tile_eq : ∀ j e, tile j e = edgeTile (voltage j) (stream j) e.val
  vertical_path : ∀ j t, t ∈ Ioo (lo j).1 (hi j).1 → (∀ a, t ≠ voltage j a) →
    ∃ (N : ℕ) (f : ℕ → GridFace (k j+m j)) (e : Fin N ↪ ↥(edges (k j+m j))),
      stream j (f 0) = (lo j).2 ∧ stream j (f N) = (hi j).2 ∧
      ∀ i : Fin N,
        stream j (f i.val) < stream j (f (i.val+1)) ∧
        ({leftFace (e i).val,rightFace (e i).val} : Set (GridFace (k j+m j))) = {f i.val,f (i.val+1)} ∧
        t ∈ Ioo (min (voltage j (e i).val.1) (voltage j (e i).val.2))
          (max (voltage j (e i).val.1) (voltage j (e i).val.2)) ∧
        ∀ v : ℝ, (t,v) ∈ tile j (e i) ↔ v ∈ Icc (stream j (f i.val)) (stream j (f (i.val+1)))
  nonempty_tile : ∀ j e, (tile j e).Nonempty
  covering : ∀ j, (⋃ e, tile j e) = Icc (lo j).1 (hi j).1 ×ˢ Icc (lo j).2 (hi j).2
  perimeter_tile : ∀ j z, z ∈ Icc (lo j).1 (hi j).1 ×ˢ Icc (lo j).2 (hi j).2 →
    (z.1 = (lo j).1 ∨ z.1 = (hi j).1 ∨ z.2 = (lo j).2 ∨ z.2 = (hi j).2) →
    ∃ e : ↥(edges (k j+m j)), z ∈ tile j e ∧
      (OnWholeGridBoundary e.val.1 ∨ OnWholeGridBoundary e.val.2)
  marked_path : ∀ j z r (e g : ↥(edges (k j+m j))),
    (tile j e ∩ Metric.closedBall z r).Nonempty → (tile j g ∩ Metric.closedBall z r).Nonempty →
      ReflTransGen (fun u v : ↥(edges (k j+m j)) ↦
        (tile j u ∩ Metric.closedBall z r).Nonempty ∧ (tile j v ∩ Metric.closedBall z r).Nonempty ∧
          TileEdgeLink u.val v.val) e g
  proximity : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ e : ↥(edges (m j)), edgeMidpointInCarpet e ∈ K →
    tile j (subcellEdge (cell j) e) ⊆ Metric.closedBall (F (edgeMidpointInCarpet e)) ε

namespace ConvergentModelTiling

variable {K : Set Carpet} {F : Carpet → ℝ × ℝ}

@[expose] def box (T : ConvergentModelTiling K F) (j : ℕ) : Set (ℝ × ℝ) :=
  Icc (T.lo j).1 (T.hi j).1 ×ˢ Icc (T.lo j).2 (T.hi j).2

theorem tile_subset_box (T : ConvergentModelTiling K F) (j : ℕ) (e : ↥(edges (T.k j+T.m j))) :
    T.tile j e ⊆ T.box j := by
  rw [box,← T.covering j]
  exact subset_iUnion (T.tile j) e

theorem exists_tile_samples (T : ConvergentModelTiling K F) (hF : ContinuousOn F K)
    {O : Set Carpet} (hO : IsOpen O) (hOK : O ⊆ K) {x : Carpet} (hx : x ∈ O) :
    ∃ (e : ∀ j, ↥(edges (T.m j))) (z : ℕ → ℝ × ℝ),
      (∀ j, z j ∈ T.tile j (subcellEdge (T.cell j) (e j))) ∧
      Tendsto (fun j ↦ edgeMidpointInCarpet (e j)) atTop (𝓝 x) ∧ Tendsto z atTop (𝓝 (F x)) := by
  obtain ⟨e,he⟩ := exists_model_edges_tendsto T.depth T.depth_pos x
  choose z hz using fun j ↦ T.nonempty_tile j (subcellEdge (T.cell j) (e j))
  have hmid : ∀ᶠ j in atTop, edgeMidpointInCarpet (e j) ∈ K :=
    (he.eventually (hO.mem_nhds hx)).mono (fun j h ↦ hOK h)
  have hF' : Tendsto (fun j ↦ F (edgeMidpointInCarpet (e j))) atTop (𝓝 (F x)) :=
    ((hF.mono hOK).continuousAt (hO.mem_nhds hx)).tendsto.comp he
  refine ⟨e,z,hz,he,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  filter_upwards [T.proximity (ε/3) (by linarith only [hε]),hmid,
    Metric.tendsto_nhds.mp hF' (ε/3) (by linarith only [hε])] with j hprox hj hFj
  have h := hprox (e j) hj (hz j)
  rw [Metric.mem_closedBall] at h
  have htri := dist_triangle (z j) (F (edgeMidpointInCarpet (e j))) (F x)
  linarith only [h,htri,hFj,hε]

theorem tendsto_image_of_marked_model_tiles (T : ConvergentModelTiling K F)
    (hF : ContinuousOn F K) {O : Set Carpet} (hO : IsOpen O) (hOK : O ⊆ K)
    {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) (e : ∀ j, ↥(edges (T.m (σ j))))
    {x : Carpet} (hx : x ∈ O) (he : Tendsto (fun j ↦ edgeMidpointInCarpet (e j)) atTop (𝓝 x))
    (z : ℕ → ℝ × ℝ) (hz : ∀ j, z j ∈ T.tile (σ j) (subcellEdge (T.cell (σ j)) (e j))) :
    Tendsto z atTop (𝓝 (F x)) := by
  have hmid : ∀ᶠ j in atTop, edgeMidpointInCarpet (e j) ∈ K :=
    (he.eventually (hO.mem_nhds hx)).mono (fun j h ↦ hOK h)
  have hF' : Tendsto (fun j ↦ F (edgeMidpointInCarpet (e j))) atTop (𝓝 (F x)) :=
    ((hF.mono hOK).continuousAt (hO.mem_nhds hx)).tendsto.comp he
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hσ.eventually (T.proximity (ε/3) (by linarith only [hε])),hmid,
    Metric.tendsto_nhds.mp hF' (ε/3) (by linarith only [hε])] with j hprox hj hFj
  have h := hprox (e j) hj (hz j)
  rw [Metric.mem_closedBall] at h
  have htri := dist_triangle (z j) (F (edgeMidpointInCarpet (e j))) (F x)
  linarith only [h,htri,hFj,hε]

end ConvergentModelTiling

end AttainmentCarpet
