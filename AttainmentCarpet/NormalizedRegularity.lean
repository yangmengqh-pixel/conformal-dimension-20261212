module

public import AttainmentCarpet.CellDescendants
public import AttainmentCarpet.CellPacking
public import AttainmentCarpet.NormalizedMeasures
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform regularity of rescaled cell measures

The upper bound follows from an ambient ball. For the lower bound a
descendant through the center lies inside the ball and has comparable
diameter by the first crossing of the requested scale.
-/

public section

open Function MeasureTheory Set Topology
open scoped ENNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet
  (@UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ]))

theorem normalizedGridMetric_topology_eq {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {n : ℕ} (a : Vertex n)
    (hD : 0 < diamIn[θ] (gridCellInCarpet a)) :
    (normalizedGridMetric θ a hD).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      (dCarpet : MetricSpace Carpet).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace := by
  change TopologicalSpace.induced (gridMapOnCarpet a)
    θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace = _
  rw [hθ.topology_eq]
  exact (isClosedEmbedding_gridMapOnCarpet a).isEmbedding.eq_induced.symm

theorem image_ball_normalizedGridMetric {θ : MetricSpace Carpet} {n : ℕ} (a : Vertex n)
    (hD : 0 < diamIn[θ] (gridCellInCarpet a)) (x : Carpet) (r : ℝ) :
    gridMapOnCarpet a '' ballIn[normalizedGridMetric θ a hD] x r =
      gridCellInCarpet a ∩ ballIn[θ] (gridMapOnCarpet a x) (r * diamIn[θ] (gridCellInCarpet a)) := by
  ext z
  constructor
  · rintro ⟨y, hy, rfl⟩
    change distIn[normalizedGridMetric θ a hD] y x < r at hy
    rw [dist_normalizedGridMetric] at hy
    exact ⟨range_gridMapOnCarpet a ▸ mem_range_self y, (div_lt_iff₀ hD).mp hy⟩
  · rintro ⟨hz, hy⟩
    have hzr : z ∈ range (gridMapOnCarpet a) := (range_gridMapOnCarpet a).symm ▸ hz
    obtain ⟨y, rfl⟩ := hzr
    refine ⟨y, ?_, rfl⟩
    change distIn[normalizedGridMetric θ a hD] y x < r
    rw [dist_normalizedGridMetric]
    exact (div_lt_iff₀ hD).mpr hy

theorem exists_normalizedGridMeasure_ball_bounds {θ : MetricSpace Carpet} {p C : ℝ}
    (hp : 0 ≤ p) (hC : 1 ≤ C) (hθ : IsQuasisymmetricIdentity dCarpet θ)
    (μ : @Measure Carpet borelIn[θ])
    (hreg : ∀ x : Carpet, ∀ r : ℝ, 0 < r → r ≤ diamIn[θ] (univ : Set Carpet) →
      ENNReal.ofReal (C⁻¹ * r ^ p) ≤ μ (ballIn[θ] x r) ∧
      μ (ballIn[θ] x r) ≤ ENNReal.ofReal (C * r ^ p)) :
    ∃ c : ℝ, 0 < c ∧ ∀ {n : ℕ} (a : Vertex n) (hD : 0 < diamIn[θ] (gridCellInCarpet a))
      (x : Carpet) (r : ℝ), 0 < r → r ≤ 1 →
      ENNReal.ofReal (c * r ^ p) ≤ normalizedGridMeasure μ p a
        (ballIn[normalizedGridMetric θ a hD] x r) ∧
      normalizedGridMeasure μ p a (ballIn[normalizedGridMetric θ a hD] x r) ≤
        ENNReal.ofReal (C * r ^ p) := by
  obtain ⟨_, c, A, hc, _, hcell⟩ := exists_gridCell_measure_diam_bounds hp hC hθ μ hreg
  obtain ⟨B, hB, hscale⟩ := exists_gridCell_subcell_diam hθ
  let e := (2 * B)⁻¹
  have he : 0 < e := inv_pos.mpr (mul_pos zero_lt_two hB)
  let c' := c * e ^ p
  have hc' : 0 < c' := mul_pos hc (Real.rpow_pos_of_pos he _)
  refine ⟨c', hc', fun {n} a hD x r hr hr₁ ↦ ?_⟩
  let D := diamIn[θ] (gridCellInCarpet a)
  let F := gridMapOnCarpet a
  let W := gridCellInCarpet a ∩ ballIn[θ] (F x) (r * D)
  have hx : F x ∈ gridCellInCarpet a := range_gridMapOnCarpet a ▸ mem_range_self x
  have hD₁ : D ≤ diamIn[θ] (univ : Set Carpet) := by
    refine @Metric.diam_mono Carpet pMetric[θ] _ univ (subset_univ _) ?_
    exact @IsCompact.isBounded Carpet pMetric[θ] _ (hθ.isCompact
      (@isCompact_univ Carpet _ (isCompact_iff_compactSpace.mp isCompact_carpet)))
  have hrD : 0 < r * D := mul_pos hr hD
  have hrD' : r * D ≤ D := mul_le_of_le_one_left hD.le hr₁
  have hDp : 0 < ENNReal.ofReal (D ^ p) := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hD _)
  have hDfinite : ENNReal.ofReal (D ^ p) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [normalizedGridMeasure_apply hθ, image_ball_normalizedGridMetric]
  constructor
  · let ρ := r * D / 2
    have hρ : 0 < ρ := half_pos hrD
    have hρD : ρ < D := (half_lt_self hrD).trans_le hrD'
    obtain ⟨m, b, hxb, hba, hBlo, hBhi⟩ := hscale a hx ρ hρ hρD
    have hW : gridCellInCarpet b ⊆ W := by
      intro y hy
      refine ⟨hba hy, ?_⟩
      have hcompact := hθ.isCompact (isCompact_gridCellInCarpet b)
      have hd := @Metric.dist_le_diam_of_mem Carpet _ y (F x) pMetric[θ]
        (@IsCompact.isBounded Carpet pMetric[θ] _ hcompact) hy hxb
      exact (hd.trans_lt hBhi).trans (half_lt_self hrD)
    apply (ENNReal.le_div_iff_mul_le (.inl hDp.ne') (.inl hDfinite)).mpr
    have harg : e * r * D = ρ / B := by
      dsimp only [ρ, e]
      field_simp [hB.ne']
    have hpow := Real.rpow_le_rpow (mul_nonneg (mul_nonneg he.le hr.le) hD.le)
      (harg.symm ▸ hBlo) hp
    simp only [Real.mul_rpow (mul_nonneg he.le hr.le) hD.le, Real.mul_rpow he.le hr.le] at hpow
    rw [← ENNReal.ofReal_mul (mul_nonneg hc'.le (Real.rpow_nonneg hr.le _))]
    refine (ENNReal.ofReal_le_ofReal ?_).trans ((hcell b).1.trans (measure_mono hW))
    simpa only [c', mul_assoc] using mul_le_mul_of_nonneg_left hpow hc.le
  · apply (ENNReal.div_le_iff hDp.ne' hDfinite).mpr
    refine (measure_mono (inter_subset_right (s := gridCellInCarpet a))).trans ?_
    rw [← ENNReal.ofReal_mul (mul_nonneg (zero_le_one.trans hC) (Real.rpow_nonneg hr.le _)),
      mul_assoc, ← Real.mul_rpow hr.le hD.le]
    exact (hreg (F x) (r * D) hrD (hrD'.trans hD₁)).2

end AttainmentCarpet
