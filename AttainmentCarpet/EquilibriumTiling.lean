module

public import AttainmentCarpet.EquilibriumPeripheral
public import AttainmentCarpet.ConvergentModelTiling

/-!
# The actual equilibrium arrays as a convergent sequence of tilings

The original boxes and marked paths remain available after rescaling.
Convergence of all incident labels controls every point of a local tile.
-/

public section

open Set Filter MeasureTheory

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]

noncomputable def equilibriumOnCarpet (Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ)
    (x : Carpet) : ℝ × ℝ := by
  classical
  exact if hx : x ∈ gridCellInCarpet interiorModelCell then Φ ⟨x,hx⟩ else 0

theorem equilibriumOnCarpet_eq (Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ)
    (x : Carpet) (hx : x ∈ gridCellInCarpet interiorModelCell) :
    equilibriumOnCarpet Φ x = Φ ⟨x,hx⟩ := by
  rw [equilibriumOnCarpet,dite_eq_left hx]

theorem continuousOn_equilibriumOnCarpet (Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ)
    (hΦ : Continuous Φ) : ContinuousOn (equilibriumOnCarpet Φ) (gridCellInCarpet interiorModelCell) := by
  rw [continuousOn_iff_continuous_domRestrict]
  exact hΦ.congr (fun x ↦ (equilibriumOnCarpet_eq Φ x.val x.property).symm)

theorem EquilibriumInteriorArrays.exists_convergent_model_tiling
    {θ θ₀ : MetricSpace Carpet} {ν : @FiniteMeasure Carpet (borelIn[dCarpet])} {p : ℝ}
    {Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ}
    (W : @EquilibriumInteriorArrays θ θ₀ (borelIn[dCarpet]) euclideanCarpet_borelSpace ν p Φ)
    (hp : 1 < p) (hθ : IsQuasisymmetricIdentity dCarpet θ) :
    Nonempty (ConvergentModelTiling (gridCellInCarpet interiorModelCell) (equilibriumOnCarpet Φ)) := by
  let : MeasurableSpace Carpet := borelIn[dCarpet]
  let : BorelSpace Carpet := euclideanCarpet_borelSpace
  let k (j : ℕ) := W.k (j+1)
  let m (j : ℕ) := W.m (j+1)
  let A (j : ℕ) : Vertex (k j) := W.A (j+1)
  let H (j : ℕ) : Vertex (k j+m j) → ℝ := W.H (j+1)
  let S (j : ℕ) := W.S (j+1)
  let t (j : ℕ) := diamIn[θ] (gridCellInCarpet (A j))
  have hm (j : ℕ) : j+1 ≤ m j := (W.depth (j+1)).2
  have hmt : Tendsto m atTop atTop := tendsto_atTop_mono (fun j ↦ (Nat.le_succ j).trans (hm j)) tendsto_id
  have hn (j : ℕ) : 0 < k j+m j := W.positiveDepth (j+1)
  have hS (j : ℕ) : IsGridStream (fun e ↦ signedPower p (H j e.2-H j e.1)) (S j) :=
    (W.wholeState (j+1)).2.2.2.1
  have hH (j : ℕ) : HasElectrodeValues (H j) := (W.wholeState (j+1)).1
  have hR (j : ℕ) : ∀ a, H j a ∈ Icc 0 1 := (W.wholeState (j+1)).2.1
  have hheight (j : ℕ) : S j 0 0 < S j 0 (3^(k j+m j)) := by
    change W.S (j+1) 0 0 < W.S (j+1) 0 (3^(W.k (j+1)+W.m (j+1)))
    rw [(W.wholeState (j+1)).2.2.2.2.1,(W.wholeState (j+1)).2.2.2.2.2.1,(W.wholeState (j+1)).2.2.1]
    exact oppositeColumnCapacity_pos (hn j) (zero_le_one.trans hp.le)
  have hleft (j : ℕ) : MonotoneOn (S j 0) (Iic (3^(k j+m j))) := (W.wholeState (j+1)).2.2.2.2.2.2.1
  have hright (j : ℕ) : MonotoneOn (S j (3^(k j+m j))) (Iic (3^(k j+m j))) :=
    (W.wholeState (j+1)).2.2.2.2.2.2.2
  obtain ⟨_,_,_,ht⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  let P (j : ℕ) : TileCoordinates := ⟨W.voltageCenter (j+1),W.streamCenter (j+1),t j,t j ^ (p-1),
    (ht _ (A j)).1,Real.rpow_pos_of_pos (ht _ (A j)).1 _⟩
  let lo (j : ℕ) := (P j).normalize (0,S j 0 0)
  let hi (j : ℕ) := (P j).normalize (1,S j 0 (3^(k j+m j)))
  let voltage (j : ℕ) (a : Vertex (k j+m j)) := (H j a-(P j).voltageCenter)/(P j).voltageScale
  let stream (j : ℕ) (f : GridFace (k j+m j)) := ((hS j).faceValues f-(P j).streamCenter)/(P j).streamScale
  let tile (j : ℕ) (e : ↥(edges (k j+m j))) := (P j).original ⁻¹' edgeTile (H j) (hS j).faceValues e.val
  refine ⟨⟨k,m,A,hmt,fun j ↦ (Nat.succ_pos j).trans_le (hm j),lo,hi,voltage,stream,tile,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · intro j e
    ext z
    exact (P j).original_mem_edgeTile_iff (H j) (hS j).faceValues e.val z
  · intro j u hu hreg
    exact (P j).exists_normalized_vertical_path_order (hn j) hp (hH j) (hR j) (hS j)
      (hheight j) (hleft j) (hright j) hu hreg
  · intro j e
    let b := (H j e.val.1,(hS j).faceValues (rightFace e.val))
    have hb : b ∈ edgeTile (H j) (hS j).faceValues e.val := ⟨left_mem_uIcc,left_mem_uIcc⟩
    refine ⟨(P j).normalize b,?_⟩
    change (P j).original ((P j).normalize b) ∈ edgeTile (H j) (hS j).faceValues e.val
    rwa [(P j).original_normalize]
  · intro j
    exact (P j).normalized_tiles_cover (hn j) hp (hH j) (hR j) (hS j) (hheight j) (hleft j) (hright j)
  · intro j z hz hb
    exact (P j).normalized_box_boundary_tile (hn j) (hH j) (hS j) hz hb
  · intro j z r e g
    exact (P j).normalized_marked_path (hn j) hp (hH j) (hR j) (hS j) (hheight j)
      (hleft j) (hright j) z r e g
  · intro ε hε
    have hσ : Tendsto (fun j : ℕ ↦ j+1) atTop atTop :=
      tendsto_atTop_mono (fun j ↦ Nat.le_succ j) tendsto_id
    filter_upwards [hσ.eventually (W.incidentConvergence ε hε)] with j hj
    intro e he z hz
    let x := edgeMidpointInCarpet e
    let Y := equilibriumOnCarpet Φ x
    let g (u : Vertex (m j)) := (H j (subcellVertex (A j) u)-(P j).voltageCenter)/(P j).voltageScale
    let s (i a : ℕ) := (S j (3^(m j)*gridIndex (A j) 0+i) (3^(m j)*gridIndex (A j) 1+a)-
      (P j).streamCenter)/(P j).streamScale
    have hmem : z ∈ cornerTile g s e.val :=
      ((P j).original_mem_subcellTile_iff (A j) (H j) (S j) (hS j) e z).mp hz
    have hnear (u : Vertex (m j)) (hu : x ∈ gridCellInCarpet u) (i a : ℕ) (hi : i ≤ 1) (ha : a ≤ 1) :
        |g u-Y.1| ≤ ε ∧ |s (gridIndex u 0+i) (gridIndex u 1+a)-Y.2| ≤ ε := by
      have h : dist (Φ ⟨x,he⟩) (incidentValue g s u i a) < ε := hj ⟨x,he⟩ u hu hi ha
      rw [← equilibriumOnCarpet_eq Φ x he,Prod.dist_eq,max_lt_iff] at h
      have hv : |Y.1-g u| < ε := h.1
      have hs : |Y.2-s (gridIndex u 0+i) (gridIndex u 1+a)| < ε := h.2
      exact ⟨by rw [abs_sub_comm]; exact hv.le,by rw [abs_sub_comm]; exact hs.le⟩
    have he₁ := (edgeMidpointInCarpet_mem_cells e).1
    have he₂ := (edgeMidpointInCarpet_mem_cells e).2
    exact cornerTile_subset_closedBall_of_limits e Y
      ⟨(hnear e.val.1 he₁ 0 0 (by decide) (by decide)).1,(hnear e.val.2 he₂ 0 0 (by decide) (by decide)).1⟩
      (fun i a hi ha ↦ (hnear e.val.1 he₁ i a hi ha).2) hmem

end AttainmentCarpet
