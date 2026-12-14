module

public import AttainmentCarpet.ComparableMeasureLimits
public import AttainmentCarpet.CarpetDensityCells
public import AttainmentCarpet.NormalizedDensityComparison
public import AttainmentCarpet.NormalizedGridLimits
public import AttainmentCarpet.NormalizedRegularity
public import AttainmentCarpet.RegularityLimit
import Mathlib.Tactic.Positivity

/-!
# Simultaneous metric and measure limits of the selected cells

The normalized error mass tends to zero. A common subsequence preserves
the density comparison and the uniform Ahlfors bounds.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]
local notation "topologyIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topologyIn[θ]

theorem exists_normalized_densityCell_limits {θ : MetricSpace Carpet} {p C : ℝ}
    (hp : 0 ≤ p) (hC : 1 ≤ C) (hθ : IsQuasisymmetricIdentity dCarpet θ)
    (σ ν : @Measure Carpet borelIn[θ]) (hν : IsFiniteMeasure ν)
    (hreg : ∀ x : Carpet, ∀ r : ℝ, 0 < r → r ≤ diamIn[θ] (univ : Set Carpet) →
      ENNReal.ofReal (C⁻¹ * r ^ p) ≤ σ (ballIn[θ] x r) ∧
      σ (ballIn[θ] x r) ≤ ENNReal.ofReal (C * r ^ p))
    {E : Set Carpet} (hE : @MeasurableSet Carpet borelIn[θ] E) (a b : ℝ≥0)
    (hlo : a • σ.restrict E ≤ ν.restrict E) (hhi : ν.restrict E ≤ b • σ.restrict E)
    (k : ℕ → ℕ) (A : ∀ j, Vertex (k j))
    (herror : ∀ j, (σ + ν) (gridCellInCarpet (A j) \ E) ≤
      ENNReal.ofReal (((j : ℝ) + 1)⁻¹) * σ (gridCellInCarpet (A j))) :
    letI : MetricSpace Carpet := dCarpet
    letI : TopologicalSpace Carpet := topologyIn[dCarpet]
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    letI : BorelSpace Carpet := ⟨rfl⟩
    ∃ (θ₀ : MetricSpace Carpet) (σ₀ ν₀ : FiniteMeasure Carpet) (φ : ℕ → ℕ)
      (σj νj : ℕ → FiniteMeasure Carpet) (c M : ℝ),
      StrictMono φ ∧ IsQuasisymmetricIdentity dCarpet θ₀ ∧ diamIn[θ₀] (univ : Set Carpet) = 1 ∧
      TendstoUniformly (fun j (u : Carpet × Carpet) ↦
        distIn[θ] (gridMapOnCarpet (A (φ j)) u.1) (gridMapOnCarpet (A (φ j)) u.2) /
          diamIn[θ] (gridCellInCarpet (A (φ j)))) (fun u ↦ distIn[θ₀] u.1 u.2) atTop ∧
      (∀ j, (σj j : Measure Carpet) = normalizedGridMeasure σ p (A (φ j)) ∧
        (νj j : Measure Carpet) = normalizedGridMeasure ν p (A (φ j))) ∧
      Tendsto σj atTop (𝓝 σ₀) ∧ Tendsto νj atTop (𝓝 ν₀) ∧
      a • (σ₀ : Measure Carpet) ≤ (ν₀ : Measure Carpet) ∧
      (ν₀ : Measure Carpet) ≤ b • (σ₀ : Measure Carpet) ∧
      0 < c ∧ 0 < M ∧ (∀ x r, 0 < r → r ≤ 1 →
        ENNReal.ofReal (c * r ^ p) ≤ (σ₀ : Measure Carpet) (ballIn[θ₀] x r) ∧
        (σ₀ : Measure Carpet) (ballIn[θ₀] x r) ≤ ENNReal.ofReal (M * r ^ p)) := by
  let d : MetricSpace Carpet := dCarpet
  let : MetricSpace Carpet := d
  let : PseudoMetricSpace Carpet := d.toPseudoMetricSpace
  let : TopologicalSpace Carpet := topologyIn[d]
  let : MeasurableSpace Carpet := borelIn[d]
  let : BorelSpace Carpet := ⟨rfl⟩
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  obtain ⟨w, _, _, _⟩ := euclidean_cell_interior_ball (cornerVertex 0)
  let : Nonempty Carpet := ⟨w⟩
  obtain ⟨hσ, _, M, _, hM, hcells⟩ := exists_gridCell_measure_diam_bounds hp hC hθ σ hreg
  let : IsFiniteMeasure σ := hσ
  let : IsFiniteMeasure ν := hν
  let err := (σ + ν).restrict Eᶜ
  have herrFin : IsFiniteMeasure err := MeasureTheory.isFiniteMeasureRestrict _ _
  let : IsFiniteMeasure err := herrFin
  obtain ⟨_, _, _, hinscribed⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  have hD (j : ℕ) : 0 < diamIn[θ] (gridCellInCarpet (A j)) := (hinscribed (k j) (A j)).1
  let N (μ : @Measure Carpet borelIn[θ]) (hμ : IsFiniteMeasure μ) (j : ℕ) : FiniteMeasure Carpet :=
    ⟨normalizedGridMeasure μ p (A j), @normalizedGridMeasure_isFinite θ hθ μ p hμ
      (k j) (A j) (hD j)⟩
  have hmass (j : ℕ) : (N σ hσ j : Measure Carpet) univ ≤ ENNReal.ofReal M :=
    normalizedGridMeasure_mass_le_of_mass_le hθ σ hM.le (A j) (hD j) (hcells (A j)).2
  let rate (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have hrate (j : ℕ) : 0 ≤ rate j := by dsimp only [rate]; positivity
  have hErrMass (j : ℕ) : (N err herrFin j : Measure Carpet) univ ≤ ENNReal.ofReal (rate j * M) := by
    change normalizedGridMeasure err p (A j) univ ≤ _
    rw [normalizedGridMeasure_univ hθ, show err = _ from rfl, Measure.restrict_apply' hE.compl]
    calc
      _ ≤ (ENNReal.ofReal (rate j) * σ (gridCellInCarpet (A j))) /
          ENNReal.ofReal (diamIn[θ] (gridCellInCarpet (A j)) ^ p) :=
        ENNReal.div_le_div_right (herror j) _
      _ = ENNReal.ofReal (rate j) * (N σ hσ j : Measure Carpet) univ := by
        change _ = _ * normalizedGridMeasure σ p (A j) univ
        rw [normalizedGridMeasure_univ hθ, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
      _ ≤ ENNReal.ofReal (rate j) * ENNReal.ofReal M := mul_le_mul' le_rfl (hmass j)
      _ = _ := (ENNReal.ofReal_mul (hrate j)).symm
  have he : Tendsto (fun j ↦ (N err herrFin j).mass) atTop (𝓝 0) := by
    apply ENNReal.tendsto_coe.mp
    simp only [ENNReal.coe_zero, FiniteMeasure.ennreal_mass]
    have hlim : Tendsto rate atTop (𝓝 0) := by
      simpa only [rate, one_div] using
        (tendsto_one_div_add_atTop_nhds_zero_nat :
          Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0))
    have hlim' : Tendsto (fun j ↦ ENNReal.ofReal (rate j * M)) atTop (𝓝 0) := by
      simpa only [Function.comp_def, zero_mul, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto (0 * M)).comp (hlim.mul_const M)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim'
      (fun _ ↦ zero_le) hErrMass
  have hcomp (j : ℕ) : a • (N σ hσ j : Measure Carpet) ≤
        (N ν hν j : Measure Carpet) + a • (N err herrFin j : Measure Carpet) ∧
      (N ν hν j : Measure Carpet) ≤ b • (N σ hσ j : Measure Carpet) + (N err herrFin j : Measure Carpet) := by
    change a • normalizedGridMeasure σ p (A j) ≤
        normalizedGridMeasure ν p (A j) + a • normalizedGridMeasure err p (A j) ∧
      normalizedGridMeasure ν p (A j) ≤
        b • normalizedGridMeasure σ p (A j) + normalizedGridMeasure err p (A j)
    simpa only [Measure.coe_nnreal_smul] using
      normalizedGridMeasure_compare_of_restrict hθ σ ν hE
        (a := (a : ℝ≥0∞)) (b := (b : ℝ≥0∞)) hlo hhi p (A j)
  obtain ⟨σ₀, ν₀, f, hf, hσweak, hνweak, hσν, hνσ⟩ :=
    exists_comparable_weakLimits_of_vanishing_error (N σ hσ) (N ν hν) (N err herrFin)
      a b (NNReal.mk M hM.le)
      (Eventually.of_forall fun j ↦ ENNReal.coe_le_coe.mp (by
        simpa only [FiniteMeasure.ennreal_mass, ENNReal.ofReal_eq_coe_nnreal hM.le] using hmass j))
      he (Eventually.of_forall hcomp)
  obtain ⟨θ₀, g, hg, hqs, hd, hu⟩ := exists_normalized_gridMetric_subseq hθ (k ∘ f) (fun j ↦ A (f j))
  let φ := f ∘ g
  let σj := N σ hσ ∘ φ
  let νj := N ν hν ∘ φ
  let θj (j : ℕ) := normalizedGridMetric θ (A (φ j)) (hD (φ j))
  have hσlim : Tendsto σj atTop (𝓝 σ₀) := hσweak.comp hg.tendsto_atTop
  have hνlim : Tendsto νj atTop (𝓝 ν₀) := hνweak.comp hg.tendsto_atTop
  obtain ⟨c, hc, hballs⟩ := exists_normalizedGridMeasure_ball_bounds hp hC hθ σ hreg
  have hreg₀ := @ball_bounds_of_uniformMetric_weakMeasure_limit Carpet d _ _ θj θ₀
    hqs.topology_eq σj σ₀ hu hσlim p c C M hp hM.le (fun j ↦ hmass (φ j))
    (fun j x r hr hr' ↦ hballs (A (φ j)) (hD (φ j)) x r hr hr')
  exact ⟨θ₀, σ₀, ν₀, φ, σj, νj, _, _, hf.comp hg, hqs, hd, hu, fun j ↦ ⟨rfl, rfl⟩,
    hσlim, hνlim, hσν, hνσ, mul_pos hc (Real.rpow_pos_of_pos (by norm_num) _),
    mul_pos (hM.trans_le (le_max_right _ _)) (Real.rpow_pos_of_pos zero_lt_two _), hreg₀⟩

/-- A nonsingular energy measure admits a sequence of positive-density
cells with simultaneous distance and measure limits. The selected depths
tend to infinity, and the limit measures are comparable. -/
theorem exists_normalized_densityCell_limits_of_not_singular {θ : MetricSpace Carpet} {p C : ℝ}
    (hp : 0 ≤ p) (hC : 1 ≤ C) (hθ : IsQuasisymmetricIdentity dCarpet θ)
    (σ ν : @Measure Carpet borelIn[θ]) (hν : IsFiniteMeasure ν) (hsing : ¬ σ ⟂ₘ ν)
    (hreg : ∀ x : Carpet, ∀ r : ℝ, 0 < r → r ≤ diamIn[θ] (univ : Set Carpet) →
      ENNReal.ofReal (C⁻¹ * r ^ p) ≤ σ (ballIn[θ] x r) ∧
      σ (ballIn[θ] x r) ≤ ENNReal.ofReal (C * r ^ p)) :
    letI : MetricSpace Carpet := dCarpet
    letI : TopologicalSpace Carpet := topologyIn[dCarpet]
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    letI : BorelSpace Carpet := ⟨rfl⟩
    ∃ (θ₀ : MetricSpace Carpet) (σ₀ ν₀ : FiniteMeasure Carpet) (k : ℕ → ℕ)
      (A : ∀ j, Vertex (k j)) (E : Set Carpet) (σj νj : ℕ → FiniteMeasure Carpet)
      (a b : ℝ≥0) (c M : ℝ),
      (∀ j, j ≤ k j) ∧ IsQuasisymmetricIdentity dCarpet θ₀ ∧ diamIn[θ₀] (univ : Set Carpet) = 1 ∧
      E ⊆ cellPerimetersᶜ ∧ @IsCompact Carpet topologyIn[θ] E ∧ 0 < σ E ∧
      (∀ j, (σ + ν) (gridCellInCarpet (A j) \ E) <
        ENNReal.ofReal (((j : ℝ) + 1)⁻¹) * σ (gridCellInCarpet (A j))) ∧
      TendstoUniformly (fun j (u : Carpet × Carpet) ↦
        distIn[θ] (gridMapOnCarpet (A j) u.1) (gridMapOnCarpet (A j) u.2) /
          diamIn[θ] (gridCellInCarpet (A j))) (fun u ↦ distIn[θ₀] u.1 u.2) atTop ∧
      (∀ j, (σj j : Measure Carpet) = normalizedGridMeasure σ p (A j) ∧
        (νj j : Measure Carpet) = normalizedGridMeasure ν p (A j)) ∧
      Tendsto σj atTop (𝓝 σ₀) ∧ Tendsto νj atTop (𝓝 ν₀) ∧
      0 < a ∧ a • (σ₀ : Measure Carpet) ≤ (ν₀ : Measure Carpet) ∧
      (ν₀ : Measure Carpet) ≤ b • (σ₀ : Measure Carpet) ∧
      0 < c ∧ 0 < M ∧ (∀ x r, 0 < r → r ≤ 1 →
        ENNReal.ofReal (c * r ^ p) ≤ (σ₀ : Measure Carpet) (ballIn[θ₀] x r) ∧
        (σ₀ : Measure Carpet) (ballIn[θ₀] x r) ≤ ENNReal.ofReal (M * r ^ p)) := by
  have hσ := (exists_gridCell_measure_diam_bounds hp hC hθ σ hreg).1
  let : IsFiniteMeasure σ := hσ
  obtain ⟨E, a, b, k, A, hG, hE, hpos, ha, hb, hlow, hhigh, hsel⟩ :=
    exists_carpet_density_cells hp hC hθ σ ν hν hsing hreg
  have ha_le_b : a ≤ b := by
    apply (ENNReal.mul_le_mul_iff_right hpos.ne' (measure_ne_top σ E)).mp
    rw [mul_comm (σ E) a, mul_comm (σ E) b]
    have h := Measure.le_iff'.mp (hlow.trans hhigh) (univ : Set Carpet)
    simpa only [smul_apply, smul_eq_mul, Measure.restrict_apply_univ] using h
  have haFin := (ha_le_b.trans_lt hb).ne
  let a' := a.toNNReal
  let b' := b.toNNReal
  have hoa : (a' : ℝ≥0∞) = a := ENNReal.coe_toNNReal haFin
  have hob : (b' : ℝ≥0∞) = b := ENNReal.coe_toNNReal hb.ne
  have ha' : 0 < a' := ENNReal.coe_pos.mp (hoa.symm ▸ ha)
  have hlo' : a' • σ.restrict E ≤ ν.restrict E := by
    rw [← Measure.coe_nnreal_smul, hoa]
    exact hlow
  have hhi' : ν.restrict E ≤ b' • σ.restrict E := by
    rw [← Measure.coe_nnreal_smul, hob]
    exact hhigh
  have hEm : @MeasurableSet Carpet borelIn[θ] E := by
    let : MetricSpace Carpet := θ
    let : PseudoMetricSpace Carpet := θ.toPseudoMetricSpace
    let : UniformSpace Carpet := θ.toPseudoMetricSpace.toUniformSpace
    let : TopologicalSpace Carpet := topologyIn[θ]
    let : MeasurableSpace Carpet := borelIn[θ]
    let : BorelSpace Carpet := ⟨rfl⟩
    exact hE.measurableSet
  obtain ⟨θ₀, σ₀, ν₀, φ, σj, νj, c, M, hφ, hqs, hdiam, hd, hrepr, hσlim, hνlim,
    hcomp, hcomp', hc, hM, hball⟩ := exists_normalized_densityCell_limits hp hC hθ σ ν hν
      hreg hEm a' b' hlo' hhi' k A (fun j ↦ (hsel j).2.2.le)
  have herr (j : ℕ) : (σ + ν) (gridCellInCarpet (A (φ j)) \ E) <
      ENNReal.ofReal (((j : ℝ) + 1)⁻¹) * σ (gridCellInCarpet (A (φ j))) := by
    have hj : (j : ℝ) ≤ (φ j : ℝ) := by exact_mod_cast hφ.id_le j
    have hrate := inv_anti₀ (by positivity : 0 < (j : ℝ) + 1) (add_le_add_left hj 1)
    exact (hsel (φ j)).2.2.trans_le (mul_le_mul' (ENNReal.ofReal_le_ofReal hrate) le_rfl)
  exact ⟨θ₀, σ₀, ν₀, k ∘ φ, fun j ↦ A (φ j), E, σj, νj, a', b', c, M,
    fun j ↦ (hφ.id_le j).trans (hsel (φ j)).1, hqs, hdiam,
    hG, hE, hpos, herr, hd, hrepr, hσlim, hνlim, ha', hcomp, hcomp', hc, hM, hball⟩

end AttainmentCarpet
