module

public import AttainmentCarpet.PeripheralBank

/-!
# The bank distance after normalization on bottom descendants

A point a fixed proportion of a cell's height above its bottom has
metric distance from the hole bounded below by the cell's metric
diameter times a fixed positive constant.
-/

public section

open Set
open scoped NNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "infDistIn[" θ "]" => @Metric.infDist Carpet pMetric[θ]

theorem exists_normalized_infDist_lower_of_height {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c > (0:ℝ), ∀ (n : ℕ) (u : Vertex n) (P : Set Carpet), P.Nonempty →
      (∀ z ∈ P, (3:ℝ)^n*z.val 1 ≤ gridIndex u 1) →
      ∀ x ∈ gridCellInCarpet u, (gridIndex u 1 : ℝ)+ε ≤ (3:ℝ)^n*x.val 1 →
        c*diamIn[θ] (gridCellInCarpet u) ≤ infDistIn[θ] x P := by
  obtain ⟨η,_,hη⟩ := hθ.exists_dist_le_mul
  let t : ℝ≥0 := ⟨2/ε,div_nonneg zero_le_two hε.le⟩
  let C := (η t : ℝ)+1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (η t).coe_nonneg zero_lt_one
  refine ⟨(2*C)⁻¹,inv_pos.mpr (mul_pos zero_lt_two hC),?_⟩
  intro n u P hP hP' x hx hxH
  let D := diamIn[θ] (gridCellInCarpet u)
  have hside (z : Carpet) (hz : z ∈ P) : ε*((3:ℝ)^n)⁻¹ ≤ dist x z := by
    have h₃ : (0:ℝ) < 3^n := by positivity
    have hy : ε/((3:ℝ)^n) ≤ x.val 1-z.val 1 := by
      apply (div_le_iff₀ h₃).mpr
      rw [sub_mul,mul_comm (x.val 1),mul_comm (z.val 1)]
      linarith only [hxH,hP' z hz]
    have h := PiLp.dist_apply_le x.val z.val (1 : Fin 2)
    rw [Real.dist_eq] at h
    have h' : ε*((3:ℝ)^n)⁻¹ ≤ |x.val 1-z.val 1| := by
      simpa only [div_eq_mul_inv] using hy.trans (le_abs_self _)
    exact h'.trans h
  have hdist (y : Carpet) (hy : y ∈ gridCellInCarpet u) (z : Carpet) (hz : z ∈ P) :
      distIn[θ] x y ≤ C*distIn[θ] x z := by
    have hxz : x ≠ z := by
      intro he
      have hh := hside z hz
      rw [he,dist_self] at hh
      exact (not_le_of_gt (mul_pos hε (by positivity))) hh
    have hz' := hside z hz
    have hxy := dist_le_two_mul_gridSide_of_mem_cells hx hy
    have hb : dist x y ≤ t*dist x z := by
      apply hxy.trans
      change 2*((3:ℝ)^n)⁻¹ ≤ 2/ε*dist x z
      rw [show 2*((3:ℝ)^n)⁻¹ = (2/ε)*(ε*((3:ℝ)^n)⁻¹) by field_simp [hε.ne']]
      exact mul_le_mul_of_nonneg_left hz' t.coe_nonneg
    exact (hη x y z t hxz hb).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (@dist_nonneg Carpet pMetric[θ] _ _))
  apply @Metric.le_infDist Carpet pMetric[θ] _ _ _ hP |>.mpr
  intro z hz
  have hdiam : D ≤ 2*C*distIn[θ] x z := by
    apply @Metric.diam_le_of_forall_dist_le Carpet (gridCellInCarpet u) pMetric[θ] _
      (mul_nonneg (mul_nonneg zero_le_two hC.le) (@dist_nonneg Carpet pMetric[θ] _ _))
    intro y hy w hw
    have hh := @dist_triangle Carpet pMetric[θ] y x w
    rw [@dist_comm Carpet pMetric[θ] y x] at hh
    linarith only [hh,hdist y hy z hz,hdist w hw z hz]
  rw [← div_eq_inv_mul]
  exact (div_le_iff₀ (mul_pos zero_lt_two hC)).mpr (by simpa only [mul_comm (distIn[θ] x z)] using hdiam)

end AttainmentCarpet
