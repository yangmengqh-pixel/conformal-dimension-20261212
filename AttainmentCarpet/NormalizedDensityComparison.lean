module

public import AttainmentCarpet.NormalizedMeasures

/-!
# Density comparison after normalization

Comparison on the selected compact set controls the normalized measures
up to the normalization of the mass outside that set.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "diamIn[" θ "]" => @Metric.diam Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ)
local notation "borelIn[" θ "]" => @borel Carpet
  (@UniformSpace.toTopologicalSpace Carpet
    (@PseudoMetricSpace.toUniformSpace Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ)))

theorem normalizedGridMeasure_compare_of_restrict {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (σ ν : @Measure Carpet borelIn[θ])
    {E : Set Carpet} (hE : @MeasurableSet Carpet borelIn[θ] E) {a b : ℝ≥0∞}
    (hlo : a • σ.restrict E ≤ ν.restrict E) (hhi : ν.restrict E ≤ b • σ.restrict E)
    (p : ℝ) {n : ℕ} (A : Vertex n) :
    let e := normalizedGridMeasure ((σ + ν).restrict Eᶜ) p A
    a • normalizedGridMeasure σ p A ≤ normalizedGridMeasure ν p A + a • e ∧
      normalizedGridMeasure ν p A ≤ b • normalizedGridMeasure σ p A + e := by
  let N (μ : @Measure Carpet borelIn[θ]) := normalizedGridMeasure μ p A
  let e := N ((σ + ν).restrict Eᶜ)
  have hsplit (μ : @Measure Carpet borelIn[θ]) : N (μ.restrict E) + N (μ.restrict Eᶜ) = N μ := by
    dsimp only [N]
    rw [← normalizedGridMeasure_add hθ, Measure.restrict_add_restrict_compl hE]
  have hlo' : a • N (σ.restrict E) ≤ N (ν.restrict E) := by
    dsimp only [N]
    rw [← normalizedGridMeasure_smul hθ]
    exact normalizedGridMeasure_mono hθ hlo p A
  have hhi' : N (ν.restrict E) ≤ b • N (σ.restrict E) := by
    dsimp only [N]
    rw [← normalizedGridMeasure_smul hθ]
    exact normalizedGridMeasure_mono hθ hhi p A
  have hinside (μ : @Measure Carpet borelIn[θ]) : N (μ.restrict E) ≤ N μ :=
    normalizedGridMeasure_mono hθ Measure.restrict_le_self p A
  have hσ : σ ≤ σ + ν := Measure.le_iff'.mpr fun S ↦ by
    rw [add_apply]
    exact le_self_add
  have hν : ν ≤ σ + ν := Measure.le_iff'.mpr fun S ↦ by
    rw [add_apply]
    exact le_add_self
  have hσe : N (σ.restrict Eᶜ) ≤ e :=
    normalizedGridMeasure_mono hθ (Measure.restrict_mono_measure hσ _) p A
  have hνe : N (ν.restrict Eᶜ) ≤ e :=
    normalizedGridMeasure_mono hθ (Measure.restrict_mono_measure hν _) p A
  have hsmul (c : ℝ≥0∞) {μ₁ μ₂ : @Measure Carpet borelIn[dCarpet]} (hh : μ₁ ≤ μ₂) :
      c • μ₁ ≤ c • μ₂ := Measure.le_iff'.mpr fun S ↦ by
    rw [smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
    exact mul_le_mul' le_rfl (Measure.le_iff'.mp hh _)
  constructor
  · calc
      a • N σ = a • N (σ.restrict E) + a • N (σ.restrict Eᶜ) := by
        rw [← smul_add, hsplit]
      _ ≤ N (ν.restrict E) + a • e := add_le_add hlo' (hsmul a hσe)
      _ ≤ _ := add_le_add (hinside ν) le_rfl
  · calc
      N ν = N (ν.restrict E) + N (ν.restrict Eᶜ) := (hsplit ν).symm
      _ ≤ b • N (σ.restrict E) + e := add_le_add hhi' hνe
      _ ≤ _ := add_le_add (hsmul b (hinside σ)) le_rfl

theorem normalizedGridMeasure_mass_le_of_mass_le {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (μ : @Measure Carpet borelIn[θ])
    {p M : ℝ} (hM : 0 ≤ M) {n : ℕ} (A : Vertex n) (hD : 0 < diamIn[θ] (gridCellInCarpet A))
    (h : μ (gridCellInCarpet A) ≤ ENNReal.ofReal (M * diamIn[θ] (gridCellInCarpet A) ^ p)) :
    normalizedGridMeasure μ p A univ ≤ ENNReal.ofReal M := by
  rw [normalizedGridMeasure_univ hθ]
  apply (ENNReal.div_le_iff
    (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hD _)).ne' ENNReal.ofReal_ne_top).mpr
  rwa [← ENNReal.ofReal_mul hM]

end AttainmentCarpet
