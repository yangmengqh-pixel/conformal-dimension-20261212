module

public import AttainmentCarpet.Target
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# The statement of Theorem 1.1

The ordinary conformal dimension uses the extended nonnegative Hausdorff
dimension. This keeps the infimum over the whole quasisymmetric gauge,
including metrics with infinite Hausdorff dimension.
-/

public section

open Set
open scoped ENNReal NNReal

namespace AttainmentCarpet

/-- The metric has the Euclidean carpet topology and satisfies the
quasisymmetry ratio inequality with the prescribed control. -/
@[expose] def HasQuasisymmetryControl (η : ℝ≥0 ≃ₜ ℝ≥0) (θ : MetricSpace Carpet) : Prop :=
  let d := euclideanCarpetMetric
  let td := d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let tθ := θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let dd := @nndist Carpet d.toPseudoMetricSpace.toNNDist
  let dθ := @nndist Carpet θ.toPseudoMetricSpace.toNNDist
  @Continuous Carpet Carpet td tθ id ∧ @Continuous Carpet Carpet tθ td id ∧
    ∀ x y z : Carpet, x ≠ z → dθ x y / dθ x z ≤ η (dd x y / dd x z)

theorem hasQuasisymmetryControl_iff (θ : MetricSpace Carpet) :
    IsQuasisymmetricIdentity euclideanCarpetMetric θ ↔
      ∃ η : ℝ≥0 ≃ₜ ℝ≥0, StrictMono η ∧ HasQuasisymmetryControl η θ := by
  constructor
  · rintro ⟨h, h', η, hη, hr⟩
    exact ⟨η, hη, h, h', hr⟩
  · rintro ⟨η, hη, h, h', hr⟩
    exact ⟨h, h', η, hη, hr⟩

/-- Hausdorff dimension of the entire carpet in the specified metric. -/
@[expose] noncomputable def carpetHausdorffDimension (θ : MetricSpace Carpet) : ℝ≥0∞ :=
  @dimH Carpet (@MetricSpace.toEMetricSpace Carpet θ) (univ : Set Carpet)

/-- The infimum of Hausdorff dimensions in the Euclidean quasisymmetric gauge. -/
@[expose] noncomputable def conformalHausdorffDimension : ℝ≥0∞ :=
  ⨅ (θ : MetricSpace Carpet) (_ : IsQuasisymmetricIdentity euclideanCarpetMetric θ),
    carpetHausdorffDimension θ

/-- Theorem 1.1 of the standalone manuscript, including both nonattainment conclusions. -/
@[expose] def conformalDimensionTheorem : Prop :=
  1 < conformalHausdorffDimension ∧
    conformalHausdorffDimension = ENNReal.ofReal conformalDimension ∧
    conformalHausdorffDimension < 2 ∧
    (∀ η : ℝ≥0 ≃ₜ ℝ≥0, StrictMono η → ∃ ε : ℝ, 0 < ε ∧
      ∀ θ : MetricSpace Carpet, HasQuasisymmetryControl η θ →
        conformalHausdorffDimension + ENNReal.ofReal ε ≤ carpetHausdorffDimension θ) ∧
    (∀ θ : MetricSpace Carpet, IsQuasisymmetricIdentity euclideanCarpetMetric θ →
      conformalHausdorffDimension < carpetHausdorffDimension θ) ∧
    nonattainment

theorem conformalHausdorffDimension_le {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity euclideanCarpetMetric θ) :
    conformalHausdorffDimension ≤ carpetHausdorffDimension θ :=
  iInf₂_le θ hθ

end AttainmentCarpet
