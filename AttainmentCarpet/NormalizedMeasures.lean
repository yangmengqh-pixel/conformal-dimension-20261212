module

public import AttainmentCarpet.NormalizedCells
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-!
# Pullback and normalization of cell measures

The measure on the model carpet is the pullback of the restriction to a
closed cell, divided by its diameter to the power \(p\).
-/

public section

open Function MeasureTheory Set Topology
open scoped ENNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "diamIn[" θ "]" => @Metric.diam Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ)
local notation "borelIn[" θ "]" => @borel Carpet
  (@UniformSpace.toTopologicalSpace Carpet
    (@PseudoMetricSpace.toUniformSpace Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ)))

theorem isClosedEmbedding_gridMapOnCarpet {n : ℕ} (a : Vertex n) :
    IsClosedEmbedding (gridMapOnCarpet a) := by
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  exact .of_continuous_injective_isClosedMap (continuous_gridMapOnCarpet a)
    (injective_gridMapOnCarpet a) (continuous_gridMapOnCarpet a).isClosedMap

theorem measurableEmbedding_gridMapOnCarpet {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {n : ℕ} (a : Vertex n) :
    @MeasurableEmbedding Carpet Carpet borelIn[dCarpet] borelIn[θ] (gridMapOnCarpet a) := by
  rw [hθ.topology_eq]
  let : MeasurableSpace Carpet := borel Carpet
  let : BorelSpace Carpet := ⟨rfl⟩
  exact (isClosedEmbedding_gridMapOnCarpet a).measurableEmbedding

/-- Rescale the measure of a cell to the model carpet. -/
@[expose] noncomputable def normalizedGridMeasure {θ : MetricSpace Carpet}
    (μ : @Measure Carpet borelIn[θ]) (p : ℝ) {n : ℕ} (a : Vertex n) :
    @Measure Carpet borelIn[dCarpet] :=
  (ENNReal.ofReal ((diamIn[θ] (gridCellInCarpet a)) ^ p))⁻¹ •
    @Measure.comap Carpet Carpet borelIn[dCarpet] borelIn[θ] (gridMapOnCarpet a) μ

theorem normalizedGridMeasure_apply {θ : MetricSpace Carpet} (hθ : IsQuasisymmetricIdentity dCarpet θ)
    (μ : @Measure Carpet borelIn[θ]) (p : ℝ) {n : ℕ} (a : Vertex n) (S : Set Carpet) :
    normalizedGridMeasure μ p a S =
      μ (gridMapOnCarpet a '' S) / ENNReal.ofReal ((diamIn[θ] (gridCellInCarpet a)) ^ p) := by
  rw [normalizedGridMeasure, smul_apply, smul_eq_mul, (measurableEmbedding_gridMapOnCarpet hθ a).comap_apply,
    div_eq_mul_inv, mul_comm]

theorem normalizedGridMeasure_univ {θ : MetricSpace Carpet} (hθ : IsQuasisymmetricIdentity dCarpet θ)
    (μ : @Measure Carpet borelIn[θ]) (p : ℝ) {n : ℕ} (a : Vertex n) :
    normalizedGridMeasure μ p a univ =
      μ (gridCellInCarpet a) / ENNReal.ofReal ((diamIn[θ] (gridCellInCarpet a)) ^ p) := by
  rw [normalizedGridMeasure_apply hθ, image_univ, range_gridMapOnCarpet]

theorem normalizedGridMeasure_isFinite {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ)
    (μ : @Measure Carpet borelIn[θ]) (p : ℝ) [IsFiniteMeasure μ]
    {n : ℕ} (a : Vertex n) (hpos : 0 < diamIn[θ] (gridCellInCarpet a)) :
    IsFiniteMeasure (normalizedGridMeasure μ p a) where
  measure_univ_lt_top := by
    rw [normalizedGridMeasure_univ hθ, div_eq_mul_inv]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) (ENNReal.inv_ne_top.mpr
      (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hpos _)).ne').lt_top

theorem normalizedGridMeasure_mono {θ : MetricSpace Carpet} (hθ : IsQuasisymmetricIdentity dCarpet θ)
    {μ ν : @Measure Carpet borelIn[θ]} (h : μ ≤ ν) (p : ℝ) {n : ℕ} (a : Vertex n) :
    normalizedGridMeasure μ p a ≤ normalizedGridMeasure ν p a := by
  refine Measure.le_iff.mpr fun S _ ↦ ?_
  rw [normalizedGridMeasure_apply hθ, normalizedGridMeasure_apply hθ]
  exact ENNReal.div_le_div_right (Measure.le_iff'.mp h _) _

theorem normalizedGridMeasure_add {θ : MetricSpace Carpet} (hθ : IsQuasisymmetricIdentity dCarpet θ)
    (μ ν : @Measure Carpet borelIn[θ]) (p : ℝ) {n : ℕ} (a : Vertex n) :
    normalizedGridMeasure (μ + ν) p a = normalizedGridMeasure μ p a + normalizedGridMeasure ν p a := by
  apply @Measure.ext Carpet borelIn[dCarpet]
  intro S _
  simp only [normalizedGridMeasure_apply hθ, add_apply, div_eq_mul_inv, add_mul]

theorem normalizedGridMeasure_smul {θ : MetricSpace Carpet} (hθ : IsQuasisymmetricIdentity dCarpet θ)
    (μ : @Measure Carpet borelIn[θ]) (c : ℝ≥0∞) (p : ℝ) {n : ℕ} (a : Vertex n) :
    normalizedGridMeasure (c • μ) p a = c • normalizedGridMeasure μ p a := by
  apply @Measure.ext Carpet borelIn[dCarpet]
  intro S _
  simp only [normalizedGridMeasure_apply hθ, smul_apply, smul_eq_mul, div_eq_mul_inv, mul_assoc]

end AttainmentCarpet
