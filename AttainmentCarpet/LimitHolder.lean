module

public import AttainmentCarpet.IncidentConvergence
public import AttainmentCarpet.TriadicDistance

/-!
# Lipschitz voltage and Hölder stream in the limiting metric

At short distances use the smallest triadic scale that exceeds the
original separation. Compactness supplies the bounded oscillation for
pairs separated by at least the fixed starting scale.
-/

public section

open Filter Set
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "distIn[" θ "]" =>
  @dist Carpet (@PseudoMetricSpace.toDist Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ))
local notation "diamIn[" θ "]" => @Metric.diam Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ)

theorem exists_limit_Holder_of_triadic_bounds {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {α C D : ℝ} (hα : 0 < α) (hC : 0 ≤ C) (hD : 0 ≤ D)
    {K : Set Carpet} (hK : IsCompact K) {Φ : K → ℝ × ℝ} (hΦ : Continuous Φ) (N : ℕ)
    (hscale : ∀ n ≥ N, ∀ {x y : K}, dist x y < ((3 : ℝ) ^ n)⁻¹ →
      |(Φ y).1 - (Φ x).1| ≤ C * diamIn[θ] (gridCellInCarpet (sampleCell n x.val)) ∧
      |(Φ y).2 - (Φ x).2| ≤ D * diamIn[θ] (gridCellInCarpet (sampleCell n x.val)) ^ α) :
    ∃ C' D' : ℝ, 0 < C' ∧ 0 < D' ∧ ∀ x y : K,
      |(Φ y).1 - (Φ x).1| ≤ C' * distIn[θ] x.val y.val ∧
      |(Φ y).2 - (Φ x).2| ≤ D' * distIn[θ] x.val y.val ^ α := by
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  obtain ⟨B₀, hB₀⟩ := Metric.isBounded_range_iff.mp (isCompact_range hΦ).isBounded
  let B := max 1 B₀
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let δ := ((3 : ℝ) ^ N)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨c, hc, hfar⟩ := exists_quasisymmetric_positive_separation hθ hδ
  obtain ⟨Q, hQ, hdiam⟩ := exists_cell_diam_le_dist_at_scale hθ
  let C' := max (C * Q) (B / c)
  let D' := max (D * Q ^ α) (B / c ^ α)
  have hcα : 0 < c ^ α := Real.rpow_pos_of_pos hc _
  refine ⟨C', D', (div_pos hB hc).trans_le (le_max_right _ _),
    (div_pos hB hcα).trans_le (le_max_right _ _), ?_⟩
  intro x y
  have hdist : 0 ≤ distIn[θ] x.val y.val := @dist_nonneg Carpet θ.toPseudoMetricSpace _ _
  by_cases hxy : x = y
  · subst y
    simp only [sub_self, abs_zero]
    exact ⟨mul_nonneg ((div_pos hB hc).trans_le (le_max_right (C * Q) _)).le hdist,
      mul_nonneg ((div_pos hB hcα).trans_le (le_max_right (D * Q ^ α) _)).le (Real.rpow_nonneg hdist _)⟩
  · by_cases hclose : dist x y < δ
    · have hpos : 0 < dist x y := by
        have hne : x.val.val ≠ y.val.val := fun he ↦ hxy (Subtype.ext (Subtype.ext he))
        change 0 < dist x.val.val y.val.val
        rw [dist_eq_norm]
        exact norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      obtain ⟨n, hn, hnear, hn'⟩ := exists_triadic_scale (N := N) hpos hclose
      have h := hscale n hn hnear
      have ha := hdiam (mem_sampleCell n x.val) (fun he ↦ hxy (Subtype.ext he)) hn'
      have h₀ : 0 ≤ diamIn[θ] (gridCellInCarpet (sampleCell n x.val)) :=
        @Metric.diam_nonneg Carpet _ θ.toPseudoMetricSpace
      constructor
      · refine h.1.trans ((mul_le_mul_of_nonneg_left ha hC).trans ?_)
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) hdist
      · refine h.2.trans ((mul_le_mul_of_nonneg_left (Real.rpow_le_rpow h₀ ha hα.le) hD).trans ?_)
        rw [Real.mul_rpow hQ.le hdist, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hdist _)
    · have hfar' : c ≤ distIn[θ] x.val y.val := hfar x.val y.val (le_of_not_gt hclose)
      have hd' : c ^ α ≤ distIn[θ] x.val y.val ^ α := Real.rpow_le_rpow hc.le hfar' hα.le
      have h : dist (Φ y) (Φ x) ≤ B := (hB₀ y x).trans (le_max_right _ _)
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at h
      have hBc : B ≤ C' * c := (div_le_iff₀ hc).mp (le_max_right _ _)
      have hBα : B ≤ D' * c ^ α := (div_le_iff₀ hcα).mp (le_max_right _ _)
      exact ⟨h.1.trans (hBc.trans (mul_le_mul_of_nonneg_left hfar'
          ((div_pos hB hc).trans_le (le_max_right (C * Q) _)).le)),
        h.2.trans (hBα.trans (mul_le_mul_of_nonneg_left hd'
          ((div_pos hB hcα).trans_le (le_max_right (D * Q ^ α) _)).le))⟩

end AttainmentCarpet
