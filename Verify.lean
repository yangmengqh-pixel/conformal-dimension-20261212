import AttainmentCarpet

set_option warningAsError true

open AttainmentCarpet Set
open scoped ENNReal NNReal

noncomputable abbrev D (θ : MetricSpace Carpet) :=
  @dimH Carpet (@MetricSpace.toEMetricSpace Carpet θ) (univ : Set Carpet)

abbrev HasRatio (η : ℝ≥0 ≃ₜ ℝ≥0) (θ : MetricSpace Carpet) :=
  let d := euclideanCarpetMetric
  let td := d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let tθ := θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let nd := @nndist Carpet d.toPseudoMetricSpace.toNNDist
  let nθ := @nndist Carpet θ.toPseudoMetricSpace.toNNDist
  @Continuous Carpet Carpet td tθ id ∧ @Continuous Carpet Carpet tθ td id ∧
    ∀ x y z, x ≠ z → nθ x y / nθ x z ≤ η (nd x y / nd x z)

abbrev Gauge (θ : MetricSpace Carpet) :=
  ∃ η : ℝ≥0 ≃ₜ ℝ≥0, StrictMono η ∧ HasRatio η θ

noncomputable abbrev Q : ℝ≥0∞ :=
  ⨅ (θ : MetricSpace Carpet) (_ : Gauge θ), D θ

noncomputable abbrev QAR : ℝ :=
  sInf {s : ℝ | 0 < s ∧ ∃ θ : MetricSpace Carpet, Gauge θ ∧ HasAhlforsRegularMeasure θ s}

theorem theorem11Expanded :
    1 < Q ∧ Q = ENNReal.ofReal QAR ∧ Q < 2 ∧
    (∀ η : ℝ≥0 ≃ₜ ℝ≥0, StrictMono η → ∃ ε : ℝ, 0 < ε ∧
      ∀ θ : MetricSpace Carpet, HasRatio η θ → Q + ENNReal.ofReal ε ≤ D θ) ∧
    (∀ θ : MetricSpace Carpet, Gauge θ → Q < D θ) ∧
    (∀ θ : MetricSpace Carpet, Gauge θ → ¬ HasAhlforsRegularMeasure θ QAR) := by
  have he (θ : MetricSpace Carpet) :
      IsQuasisymmetricIdentity euclideanCarpetMetric θ = Gauge θ :=
    propext (hasQuasisymmetryControl_iff θ)
  have he₁ : conformalHausdorffDimension = Q := by
    unfold conformalHausdorffDimension Q
    simp only [he]
    rfl
  have he₂ : conformalDimension = QAR := by
    unfold conformalDimension QAR admissibleExponents
    simp only [he]
  simpa only [conformalDimensionTheorem, nonattainment, he₁, he₂, he, HasQuasisymmetryControl, HasRatio, carpetHausdorffDimension, D] using
    conformal_dimension_theorem

#print axioms theorem11Expanded
#print axioms AttainmentCarpet.conformal_dimension_theorem
#print axioms AttainmentCarpet.exists_fixedControl_hausdorffDimension_gap
#print axioms AttainmentCarpet.nonattainment_theorem

-- Fail the verification if any advertised result uses an axiom outside Lean's standard three.
run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``theorem11Expanded, ``AttainmentCarpet.conformal_dimension_theorem,
      ``AttainmentCarpet.exists_fixedControl_hausdorffDimension_gap,
      ``AttainmentCarpet.nonattainment_theorem] do
    for axiomName in ← Lean.collectAxioms decl do
      unless allowed.contains axiomName do
        throwError "Unexpected axiom {axiomName} in {decl}"
