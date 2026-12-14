module

public import AttainmentCarpet.NormalizedWindows
public import AttainmentCarpet.WeakMeasureComparison

/-!
# Bounding the rescaled window energy at each fixed model scale

Weak convergence controls every closed grid window from above. Its
limit mass is bounded by the power of the diameter of the central cell.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]
local notation "topologyIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topologyIn[θ]

theorem exists_eventually_window_mass_le_cell_diam {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {p M : ℝ} (hp : 0 < p) (hM : 0 ≤ M) :
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    letI : BorelSpace Carpet := ⟨rfl⟩
    ∀ {ν : FiniteMeasure Carpet} {νj : ℕ → FiniteMeasure Carpet},
    Tendsto νj atTop (𝓝 ν) →
    (∀ x r, 0 < r → r ≤ 1 → (ν : Measure Carpet) (ballIn[θ] x r) ≤ ENNReal.ofReal (M * r ^ p)) →
    ∃ C : ℝ, 0 < C ∧ ∀ (k : ℕ) (a : Vertex k), ∀ᶠ j in atTop,
      (νj j : Measure Carpet) (GridWindow a 20) ≤ ENNReal.ofReal (C * diamIn[θ] (gridCellInCarpet a) ^ p) := by
  let : MeasurableSpace Carpet := borelIn[dCarpet]
  let : BorelSpace Carpet := ⟨rfl⟩
  intro ν νj hν hreg
  obtain ⟨B, hB, hball⟩ := exists_quasisymmetric_gridWindow_ball hθ
  obtain ⟨_, _, _, hpos⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  let A := max M ((ν : Measure Carpet) univ).toReal
  let C := A * B ^ p + 1
  have hA : 0 ≤ A := hM.trans (le_max_left _ _)
  have hC : 0 < C := by dsimp [C]; positivity
  have hupper (x : Carpet) (r : ℝ) (hr : 0 < r) :
      (ν : Measure Carpet) (ballIn[θ] x r) ≤ ENNReal.ofReal (A * r ^ p) := by
    by_cases hr₁ : r ≤ 1
    · exact (hreg x r hr hr₁).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (Real.rpow_nonneg hr.le _)))
    · have hA' : ((ν : Measure Carpet) univ).toReal ≤ A := le_max_right _ _
      have hrpow : 1 ≤ r ^ p := Real.one_le_rpow (le_of_not_ge hr₁) hp.le
      calc
        _ ≤ (ν : Measure Carpet) univ := measure_mono (subset_univ _)
        _ = ENNReal.ofReal ((ν : Measure Carpet) univ).toReal :=
          (ENNReal.ofReal_toReal (measure_ne_top (ν : Measure Carpet) _)).symm
        _ ≤ _ := ENNReal.ofReal_le_ofReal (hA'.trans (le_mul_of_one_le_right hA hrpow))
  refine ⟨C, hC, fun k a ↦ ?_⟩
  let D := diamIn[θ] (gridCellInCarpet a)
  have hD : 0 < D := (hpos k a).1
  obtain ⟨x, _, hx⟩ := hball k a
  have hW : (ν : Measure Carpet) (GridWindow a 20) ≤ ENNReal.ofReal (A * (B * D) ^ p) :=
    (measure_mono hx).trans (hupper x _ (mul_pos hB hD))
  have hlt : ENNReal.ofReal (A * (B * D) ^ p) < ENNReal.ofReal (C * D ^ p) := by
    rw [Real.mul_rpow hB.le hD.le]
    apply (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mpr
    have hpow : 0 < D ^ p := Real.rpow_pos_of_pos hD _
    rw [← mul_assoc]
    exact mul_lt_mul_of_pos_right (lt_add_one _) hpow
  exact (eventually_lt_of_limsup_lt ((FiniteMeasure.limsup_measure_closed_le_of_tendsto
    hν (isClosed_gridWindow a 20)).trans_lt (hW.trans_lt hlt))).mono fun _ h ↦ h.le

end AttainmentCarpet
