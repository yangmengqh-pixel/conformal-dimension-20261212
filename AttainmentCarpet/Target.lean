module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Topology.MetricSpace.Closeds

/-!
# The carpet and the attainment question

Definitions for P01 and Section 1 of the nonattainment manuscript.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace AttainmentCarpet

noncomputable section

/-- The Euclidean plane. Using the product metric on two copies of the reals would
give the sup metric instead. -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- The eight positions retained in one subdivision. -/
abbrev Digit := {i : Fin 3 × Fin 3 // i ≠ (1, 1)}

/-- The similarity for a retained digit. -/
@[expose] def similarity (i : Digit) (x : Plane) : Plane :=
  (1 / 3 : ℝ) • (x + WithLp.toLp 2 ![(i.val.1.val : ℝ), (i.val.2.val : ℝ)])

/-- The union of the eight similarities applied to a set. -/
@[expose] def retainedUnion (A : Set Plane) : Set Plane := ⋃ i : Digit, similarity i '' A

/-- The closed stage of the standard carpet construction. -/
@[expose] def stage : ℕ → Set Plane
  | 0 => {x | ∀ i : Fin 2, x i ∈ Icc 0 1}
  | n + 1 => retainedUnion (stage n)

/-- The standard carpet, as the intersection of its closed stages. -/
@[expose] def carpet : Set Plane := ⋂ n : ℕ, stage n

abbrev Carpet := ↥carpet

/-- The metric induced on the carpet by the Euclidean plane. -/
abbrev euclideanCarpetMetric : MetricSpace Carpet :=
  Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)

/-- The two metrics are on one carrier. The homeomorphism condition is imposed
on the identity map, and the same map satisfies the ratio inequality. -/
@[expose] def IsQuasisymmetricIdentity {X : Type*} (d θ : MetricSpace X) : Prop :=
  let td := d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let tθ := θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let dd := @nndist X d.toPseudoMetricSpace.toNNDist
  let dθ := @nndist X θ.toPseudoMetricSpace.toNNDist
  @Continuous X X td tθ id ∧ @Continuous X X tθ td id ∧
    ∃ η : ℝ≥0 ≃ₜ ℝ≥0, StrictMono η ∧
      ∀ x y z : X, x ≠ z → dθ x y / dθ x z ≤ η (dd x y / dd x z)

/-- Regularity at exponent `p` on the Borel space of the given metric. The
upper endpoint of the radius interval is included. -/
@[expose] def HasAhlforsRegularMeasure {X : Type*} (θ : MetricSpace X) (p : ℝ) : Prop :=
  letI : MetricSpace X := θ
  letI : MeasurableSpace X := borel X
  ∃ μ : Measure X, μ.OuterRegular ∧
    ∃ C : ℝ, 1 ≤ C ∧ ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ Metric.diam (univ : Set X) →
      ENNReal.ofReal (C⁻¹ * (r ^ p)) ≤ μ (Metric.ball x r) ∧
        μ (Metric.ball x r) ≤ ENNReal.ofReal (C * (r ^ p))

/-- The admitted exponents in the Euclidean quasisymmetric gauge of the standard carpet. -/
@[expose] def admissibleExponents : Set ℝ :=
  {p | 0 < p ∧ ∃ θ : MetricSpace Carpet,
    IsQuasisymmetricIdentity euclideanCarpetMetric θ ∧
    HasAhlforsRegularMeasure θ p}

/-- The Ahlfors regular conformal dimension of the standard carpet. -/
@[expose] def conformalDimension : ℝ := sInf admissibleExponents

/-- The exact conclusion in P01. -/
@[expose] def nonattainment : Prop :=
  ∀ θ : MetricSpace Carpet, IsQuasisymmetricIdentity euclideanCarpetMetric θ →
    ¬ HasAhlforsRegularMeasure θ conformalDimension

end
end AttainmentCarpet
