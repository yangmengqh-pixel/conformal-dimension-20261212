module

public import AttainmentCarpet.WeakMeasureComparison
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

/-!
# Ahlfors bounds under uniform metric and weak measure convergence
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace AttainmentCarpet

local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace _ θ
local notation "distIn[" θ "]" => @dist _ (@PseudoMetricSpace.toDist _ pMetric[θ])
local notation "ballIn[" θ "]" => @Metric.ball _ pMetric[θ]
local notation "closedBallIn[" θ "]" => @Metric.closedBall _ pMetric[θ]

/-- Uniform regularity on balls of radii at most one passes to the limit,
with a fixed change of constants. Only the topology of the limit metric
is used to apply the weak open- and closed-set inequalities. -/
theorem ball_bounds_of_uniformMetric_weakMeasure_limit {X : Type*} [d : MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (θ : ℕ → MetricSpace X) (θ₀ : MetricSpace X)
    (hTop : θ₀.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace)
    (μ : ℕ → FiniteMeasure X) (μ₀ : FiniteMeasure X)
    (hd : TendstoUniformly (fun j (u : X × X) ↦ distIn[θ j] u.1 u.2)
      (fun u ↦ distIn[θ₀] u.1 u.2) atTop)
    (hμ : letI : MetricSpace X := d
      Tendsto μ atTop (𝓝 μ₀)) {p c C A : ℝ} (hp : 0 ≤ p) (hA : 0 ≤ A)
    (hmass : ∀ j, (μ j : Measure X) univ ≤ ENNReal.ofReal A)
    (hreg : ∀ j x r, 0 < r → r ≤ 1 →
      ENNReal.ofReal (c * r ^ p) ≤ (μ j : Measure X) (ballIn[θ j] x r) ∧
      (μ j : Measure X) (ballIn[θ j] x r) ≤ ENNReal.ofReal (C * r ^ p)) :
    ∀ x r, 0 < r → r ≤ 1 →
      ENNReal.ofReal ((c * (1 / 4 : ℝ) ^ p) * r ^ p) ≤
        (μ₀ : Measure X) (ballIn[θ₀] x r) ∧
      (μ₀ : Measure X) (ballIn[θ₀] x r) ≤ ENNReal.ofReal ((max C A * (2 : ℝ) ^ p) * r ^ p) := by
  let : MetricSpace X := d
  let : PseudoMetricSpace X := d.toPseudoMetricSpace
  let : TopologicalSpace X := d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  intro x r hr hr₁
  let F := closedBallIn[θ₀] x (r / 2)
  let U := ballIn[θ₀] x r
  have hF : IsClosed F := by
    change @IsClosed X d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace F
    rw [← hTop]
    exact @Metric.isClosed_closedBall X θ₀.toPseudoMetricSpace x (r / 2)
  have hU : IsOpen U := by
    change @IsOpen X d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace U
    rw [← hTop]
    exact @Metric.isOpen_ball X θ₀.toPseudoMetricSpace x r
  have hFU : F ⊆ U := by
    intro y hy
    exact (show distIn[θ₀] y x ≤ r / 2 from hy).trans_lt (half_lt_self hr)
  have hlo : ∀ᶠ j in atTop, ENNReal.ofReal (c * (r / 4) ^ p) ≤ (μ j : Measure X) F := by
    filter_upwards [Metric.tendstoUniformly_iff.mp hd (r / 4) (by linarith)] with j hj
    refine (hreg j x (r / 4) (by linarith) (by linarith)).1.trans (measure_mono ?_)
    intro y hy
    have h := hj (y, x)
    rw [Real.dist_eq, abs_lt] at h
    change distIn[θ j] y x < r / 4 at hy
    change distIn[θ₀] y x ≤ r / 2
    linarith only [h.2, hy]
  have hupper : ∀ᶠ j in atTop, (μ j : Measure X) U ≤
      ENNReal.ofReal (max C A * (2 * r) ^ p) := by
    by_cases h : 2 * r ≤ 1
    · filter_upwards [Metric.tendstoUniformly_iff.mp hd r hr] with j hj
      have hsub : U ⊆ ballIn[θ j] x (2 * r) := by
        intro y hy
        have hclose := hj (y, x)
        rw [Real.dist_eq, abs_lt] at hclose
        change distIn[θ₀] y x < r at hy
        change distIn[θ j] y x < 2 * r
        linarith only [hclose.1, hy]
      refine (measure_mono hsub).trans ((hreg j x (2 * r) (by linarith) h).2.trans ?_)
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (le_max_left _ _) (Real.rpow_nonneg (by linarith) _))
    · exact Eventually.of_forall fun j ↦
        (measure_mono (subset_univ U)).trans ((hmass j).trans (ENNReal.ofReal_le_ofReal (by
          calc
            A ≤ max C A := le_max_right _ _
            _ = max C A * 1 := (mul_one _).symm
            _ ≤ max C A * (2 * r) ^ p := mul_le_mul_of_nonneg_left
              (Real.one_le_rpow (le_of_not_ge h) hp) (hA.trans (le_max_right _ _)))))
  constructor
  · have hlo' := (measure_closed_ge_of_eventually_ge hμ hF hlo).trans (measure_mono hFU)
    rw [div_eq_inv_mul, ← one_div, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 1 / 4) hr.le,
      ← mul_assoc] at hlo'
    exact hlo'
  · have hup := measure_open_le_of_eventually_le hμ hU hupper
    rw [Real.mul_rpow zero_le_two hr.le, ← mul_assoc] at hup
    exact hup

end AttainmentCarpet
