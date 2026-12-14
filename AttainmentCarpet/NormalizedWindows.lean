module

public import AttainmentCarpet.FineGridWindows
public import AttainmentCarpet.SubcellEnergyMeasure

/-!
# Windows and edge energies under a cell restriction

Coarse windows commute with translation and scaling. When the window
lies strictly inside the restricted square, its original fine edges
are counted by the normalized internal midpoint measure.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "topologyIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topologyIn[θ]

theorem isClosed_gridWindow {n : ℕ} (a : Vertex n) (r : ℝ) : IsClosed (GridWindow a r) := by
  have hc (j : Fin 2) : Continuous (fun x : Carpet ↦ |(3 : ℝ) ^ n * x.val j - (gridIndex a j : ℝ)|) :=
    ((continuous_const.mul ((PiLp.continuous_apply 2 _ j).comp continuous_subtypeVal)).sub continuous_const).abs
  have he : GridWindow a r = ⋂ j : Fin 2, {z : Carpet | |(3 : ℝ) ^ n * z.val j - (gridIndex a j : ℝ)| ≤ r} := by
    ext x
    simp only [GridWindow, mem_iInter, mem_ofPred_eq]
  rw [he]
  exact isClosed_iInter fun j ↦ isClosed_le (hc j) continuous_const

theorem gridWindow_subcell_coordinate {k n : ℕ} (a : Vertex k) (b : Vertex n)
    (x : Carpet) (j : Fin 2) :
    (3 : ℝ) ^ (k + n) * (gridMapOnCarpet a x).val j - (gridIndex (subcellVertex a b) j : ℝ) =
      (3 : ℝ) ^ n * x.val j - (gridIndex b j : ℝ) := by
  change (3 : ℝ) ^ (k + n) * gridMap a x.val j - _ = _
  rw [gridMap_apply, pow_add, mul_comm ((3 : ℝ) ^ k) ((3 : ℝ) ^ n),
    mul_assoc, mul_div_cancel₀ _ (by positivity), gridIndex_subcellVertex]
  push_cast
  ring

theorem mem_gridWindow_subcell_iff {k n : ℕ} (a : Vertex k) (b : Vertex n)
    (r : ℝ) (x : Carpet) :
    gridMapOnCarpet a x ∈ GridWindow (subcellVertex a b) r ↔ x ∈ GridWindow b r := by
  unfold GridWindow
  simp only [mem_ofPred_eq, gridWindow_subcell_coordinate]

theorem gridWindow_subcell_subset_interior {k n : ℕ} (a : Vertex k) (b : Vertex n) {r : ℝ}
    (h₁ : ∀ j, r < (gridIndex b j : ℝ))
    (h₂ : ∀ j, (gridIndex b j : ℝ) + r < (3 : ℝ) ^ n) :
    GridWindow (subcellVertex a b) r ⊆ gridCellInterior a := by
  intro x hx j
  have hw := abs_le.mp (hx j)
  rw [gridIndex_subcellVertex, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add,
    mul_comm ((3 : ℝ) ^ k) ((3 : ℝ) ^ n), mul_assoc] at hw
  change (gridIndex a j : ℝ) < (3 : ℝ) ^ k * x.val j ∧
    (3 : ℝ) ^ k * x.val j < (gridIndex a j : ℝ) + 1
  have hpos : (0 : ℝ) < 3 ^ n := by positivity
  constructor
  · apply (mul_lt_mul_iff_right₀ hpos).mp
    nlinarith only [hw.1, h₁ j]
  · apply (mul_lt_mul_iff_right₀ hpos).mp
    rw [mul_add, mul_one]
    nlinarith only [hw.2, h₂ j]

theorem image_gridWindow_of_buffer {k n : ℕ} (a : Vertex k) (b : Vertex n) {r : ℝ}
    (h₁ : ∀ j, r < (gridIndex b j : ℝ))
    (h₂ : ∀ j, (gridIndex b j : ℝ) + r < (3 : ℝ) ^ n) :
    gridMapOnCarpet a '' GridWindow b r = GridWindow (subcellVertex a b) r := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mem_gridWindow_subcell_iff a b r y).mpr hy
  · intro hx
    have hc := gridCellInterior_subset a (gridWindow_subcell_subset_interior a b h₁ h₂ hx)
    rw [← range_gridMapOnCarpet] at hc
    obtain ⟨y, rfl⟩ := hc
    exact ⟨y, (mem_gridWindow_subcell_iff a b r y).mp hx, rfl⟩

theorem normalized_localEnergy_le_internalMeasure {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (p : ℝ)
    {k m : ℕ} (A : Vertex k) (H : Vertex (k + m) → ℝ)
    (hD : 0 < diamIn[θ] (gridCellInCarpet A))
    {W : Set Carpet} (hW : IsClosed W)
    (hWin : gridMapOnCarpet A '' W ⊆ gridCellInterior A)
    (t : Finset (Vertex (k + m) × Vertex (k + m)))
    (ht : ∀ e ∈ t, ∃ he : e ∈ edges (k + m), edgeMidpointInCarpet ⟨e, he⟩ ∈ gridMapOnCarpet A '' W) :
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    let g (b : Vertex m) := H (subcellVertex A b) / diamIn[θ] (gridCellInCarpet A)
    ENNReal.ofReal (edgeEnergyOn p H t / diamIn[θ] (gridCellInCarpet A) ^ p) ≤
      (edgeEnergyFiniteMeasure p g edgeMidpointInCarpet : Measure Carpet) W := by
  let : MeasurableSpace Carpet := borelIn[dCarpet]
  let g (b : Vertex m) := H (subcellVertex A b) / diamIn[θ] (gridCellInCarpet A)
  let d := diamIn[θ] (gridCellInCarpet A)
  let μ := @edgeEnergyFiniteMeasure Carpet borelIn[θ] (k + m) p H edgeMidpointInCarpet
  let W' := gridMapOnCarpet A '' W
  have hWm : @MeasurableSet Carpet borelIn[θ] W' := by
    have hC : IsClosed W' := (isClosedEmbedding_gridMapOnCarpet A).isClosedMap _ hW
    have hC' : @IsClosed Carpet topologyIn[θ] W' := hθ.topology_eq.symm ▸ hC
    let : TopologicalSpace Carpet := topologyIn[θ]
    let : MeasurableSpace Carpet := borelIn[θ]
    let : BorelSpace Carpet := ⟨rfl⟩
    exact hC'.measurableSet
  have hU : @MeasurableSet Carpet borelIn[θ] (gridCellInterior A) := by
    have hU' : @IsOpen Carpet topologyIn[θ] (gridCellInterior A) :=
      hθ.topology_eq.symm ▸ isOpen_gridCellInterior A
    let : TopologicalSpace Carpet := topologyIn[θ]
    let : MeasurableSpace Carpet := borelIn[θ]
    let : BorelSpace Carpet := ⟨rfl⟩
    exact hU'.measurableSet
  change ENNReal.ofReal (edgeEnergyOn p H t / d ^ p) ≤
    (edgeEnergyFiniteMeasure p g edgeMidpointInCarpet : Measure Carpet) W
  rw [show edgeEnergyFiniteMeasure p g edgeMidpointInCarpet =
      normalizedInteriorGridFiniteMeasure hθ μ p A hD from
      (normalizedInteriorGridFiniteMeasure_edgeEnergy hθ p A hD H).symm]
  change _ ≤ normalizedGridMeasure (μ.val.restrict (gridCellInterior A)) p A W
  rw [normalizedGridMeasure_apply hθ, Measure.restrict_apply' hU,
    inter_eq_left.mpr hWin, show μ.val W' = _ from
      @edgeEnergyFiniteMeasure_apply Carpet borelIn[θ] (k + m) p H edgeMidpointInCarpet _ hWm,
    ← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hD _)]
  apply ENNReal.ofReal_le_ofReal
  apply div_le_div_of_nonneg_right _ (Real.rpow_nonneg hD.le _)
  exact Finset.sum_le_sum_of_subset_of_nonneg (fun e he ↦ (mem_edgesAtPoints _).mpr (ht e he))
    (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

end AttainmentCarpet
