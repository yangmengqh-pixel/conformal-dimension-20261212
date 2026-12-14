module

public import AttainmentCarpet.CarpetGridExponent
public import AttainmentCarpet.GridBallCounting
public import AttainmentCarpet.EnergyNonSingularity
public import AttainmentCarpet.WeakMeasureComparison
public import AttainmentCarpet.RegularExponentLower
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Ahlfors regularity of the original Euclidean carpet

The uniform atomic measures have a weak limit. A whole comparison cell
inside each ball gives the lower bound. Counting comparable cells that
meet the ball gives the upper bound.
-/

public section

open Filter Function MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)

theorem exists_euclideanCarpet_regularMeasure :
    HasAhlforsRegularMeasure dCarpet gridExponent := by
  let : MeasurableSpace Carpet := borel Carpet
  let : BorelSpace Carpet := ⟨rfl⟩
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  let : Nonempty Carpet := ⟨carpetOrigin⟩
  obtain ⟨ν, φ, hφ, hν⟩ := exists_subseq_weakLimit_of_mass_bound uniformGridFiniteMeasure 1
    (Eventually.of_forall fun i ↦ (uniformGridFiniteMeasure_mass i).le)
  let μ : Measure Carpet := ν
  have hmass : μ univ ≤ 1 := by
    apply measure_open_le_of_eventually_le hν isOpen_univ
    exact Eventually.of_forall fun j ↦ (uniformGridMeasure_univ (φ j)).le
  have hcell {n : ℕ} (a : Vertex n) : ENNReal.ofReal (gridCellWeight n) ≤ μ (gridCellInCarpet a) := by
    apply measure_closed_ge_of_eventually_ge hν (isCompact_gridCellInCarpet a).isClosed
    filter_upwards [eventually_ge_atTop n] with j hj
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hj.trans (hφ.id_le j))
    change ENNReal.ofReal (gridCellWeight n) ≤ uniformGridMeasure (φ j) (gridCellInCarpet a)
    rw [hm]
    exact uniformGridMeasure_ge_cell_weight a (isCompact_gridCellInCarpet a).isClosed.measurableSet
      (Subset.refl _)
  have hup (x : Carpet) {k : ℕ} {r : ℝ} (hr : r ≤ ((3 : ℝ) ^ k)⁻¹) :
      μ (Metric.ball x r) ≤ ENNReal.ofReal (25 * gridCellWeight k) := by
    classical
    let s : Finset (Vertex k) := Finset.univ.filter fun a ↦
      (gridCellInCarpet a ∩ Metric.ball x r).Nonempty
    have hs (a : Vertex k) (ha : a ∈ s) :
        (gridCellInCarpet a ∩ Metric.ball x r).Nonempty := (Finset.mem_filter.mp ha).2
    have hcard := card_cells_meeting_ball_le_twentyFive x hr s hs
    apply measure_open_le_of_eventually_le hν Metric.isOpen_ball
    filter_upwards [eventually_ge_atTop k] with j hj
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le (hj.trans (hφ.id_le j))
    change uniformGridMeasure (φ j) (Metric.ball x r) ≤ _
    rw [hm]
    refine (uniformGridMeasure_le_prefix_mass (m := m) Metric.isOpen_ball.measurableSet s
      (fun a b hb ↦ Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, ⟨gridSample (subcellVertex a b), gridSample_subcellVertex_mem a b, hb⟩⟩)).trans ?_
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
      (gridCellWeight_pos k).le)
  have hdiam : Metric.diam (univ : Set Carpet) ≤ 2 := by
    apply Metric.diam_le_of_forall_dist_le (by norm_num)
    intro x _ y _
    obtain ⟨a, ha⟩ := exists_gridCellInCarpet_mem 0 x
    have hy : y ∈ gridCellInCarpet a := by
      change y.val ∈ gridMap a '' carpet
      rw [gridMap_depth_zero, image_id]
      exact y.property
    simpa only [pow_zero, inv_one, mul_one] using dist_le_two_mul_gridSide_of_mem_cells ha hy
  have hp := gridExponent_pos
  refine ⟨μ, inferInstance, 256, by norm_num, fun x r hr hrD ↦ ?_⟩
  change ENNReal.ofReal ((256 : ℝ)⁻¹ * r ^ gridExponent) ≤ μ (Metric.ball x r) ∧
    μ (Metric.ball x r) ≤ ENNReal.ofReal (256 * r ^ gridExponent)
  by_cases hr₁ : r ≤ 1
  · obtain ⟨k, hkr, hrk⟩ := exists_triadic_level_bracketing_radius hr hr₁
    let s := ((3 : ℝ) ^ k)⁻¹
    change s < 3 * r at hrk
    have hs : 0 < s := by dsimp only [s]; positivity
    have hw : gridCellWeight k = s ^ gridExponent := gridCellWeight_eq_gridSide_rpow k
    have hlo : r ^ gridExponent ≤ gridCellWeight k := by
      rw [hw]
      exact Real.rpow_le_rpow hr.le hkr hp.le
    have hW : gridCellWeight (k + 2) = gridCellWeight k / 64 := by
      unfold gridCellWeight
      rw [pow_add, mul_inv_rev]
      norm_num
      ring
    have hside : ((3 : ℝ) ^ (k + 2))⁻¹ = s / 9 := by
      unfold s
      rw [pow_add, mul_inv_rev]
      norm_num
      ring
    obtain ⟨a, ha⟩ := exists_gridCellInCarpet_mem (k + 2) x
    have hsub : gridCellInCarpet a ⊆ Metric.ball x r := by
      intro y hy
      have h := dist_le_two_mul_gridSide_of_mem_cells hy ha
      rw [hside] at h
      exact Metric.mem_ball.mpr (by linarith only [h, hrk, hr])
    refine ⟨?_, ?_⟩
    · refine (ENNReal.ofReal_le_ofReal ?_).trans ((hcell a).trans (measure_mono hsub))
      rw [hW]
      have hn := Real.rpow_nonneg hr.le gridExponent
      linarith only [hn, hlo]
    · refine (hup x hkr).trans (ENNReal.ofReal_le_ofReal ?_)
      have hupper : gridCellWeight k ≤ 8 * r ^ gridExponent := by
        rw [hw, ← three_rpow_gridExponent, ← Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 3) hr.le]
        exact Real.rpow_le_rpow hs.le hrk.le hp.le
      have hn := Real.rpow_nonneg hr.le gridExponent
      linarith only [hupper, hn]
  · have hr' : 1 < r := lt_of_not_ge hr₁
    have hr₂ : r ≤ 2 := hrD.trans hdiam
    obtain ⟨a, ha⟩ := exists_gridCellInCarpet_mem 1 x
    have hsub : gridCellInCarpet a ⊆ Metric.ball x r := by
      intro y hy
      have h := dist_le_two_mul_gridSide_of_mem_cells hy ha
      norm_num at h
      exact Metric.mem_ball.mpr (by linarith only [h, hr'])
    refine ⟨?_, ?_⟩
    · refine (ENNReal.ofReal_le_ofReal ?_).trans ((hcell a).trans (measure_mono hsub))
      have hrpow : r ^ gridExponent ≤ 4 := calc
        _ ≤ (2 : ℝ) ^ gridExponent := Real.rpow_le_rpow hr.le hr₂ hp.le
        _ ≤ (2 : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) gridExponent_lt_two.le
        _ = _ := by rw [Real.rpow_two]; norm_num
      norm_num [gridCellWeight]
      linarith only [hrpow]
    · refine ((measure_mono (subset_univ _)).trans hmass).trans ?_
      rw [← ENNReal.ofReal_one]
      have hrpow : 1 ≤ r ^ gridExponent := Real.one_le_rpow hr'.le hp.le
      exact ENNReal.ofReal_le_ofReal (by linarith)

theorem conformalDimension_le_gridExponent : conformalDimension ≤ gridExponent := by
  have hB : BddBelow admissibleExponents := ⟨0, fun _ hp ↦ hp.1.le⟩
  have hqs : IsQuasisymmetricIdentity dCarpet dCarpet :=
    ⟨continuous_id, continuous_id, Homeomorph.refl ℝ≥0, strictMono_id, fun _ _ _ _ ↦ le_rfl⟩
  exact csInf_le hB ⟨gridExponent_pos, dCarpet, hqs, exists_euclideanCarpet_regularMeasure⟩

theorem conformalDimension_lt_two : conformalDimension < 2 :=
  conformalDimension_le_gridExponent.trans_lt gridExponent_lt_two

theorem attaining_exponent_mem_Ioo {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ)
    (h : HasAhlforsRegularMeasure θ conformalDimension) :
    conformalDimension ∈ Ioo (1 : ℝ) 2 :=
  ⟨one_lt_of_quasisymmetric_regular_carpet hθ h, conformalDimension_lt_two⟩

end AttainmentCarpet
