module

public import AttainmentCarpet.CellMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Cell similarities and normalized metrics

Pull the quasisymmetric metric on a cell back to the model carpet and
divide all distances by the diameter of that cell.
-/

public section

open Function Set Topology
open scoped NNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "distIn[" θ "]" =>
  @dist _ (@PseudoMetricSpace.toDist _ (@MetricSpace.toPseudoMetricSpace _ θ))
local notation "diamIn[" θ "]" => @Metric.diam _ (@MetricSpace.toPseudoMetricSpace _ θ)

/-- The cell similarity regarded as a self-map of the carpet. -/
@[expose] noncomputable def gridMapOnCarpet {n : ℕ} (a : Vertex n) (x : Carpet) : Carpet :=
  ⟨gridMap a x.val, by
    have h : gridMap a x.val ∈ gridCell a := mem_image_of_mem _ x.property
    rw [gridCell_eq_carpet_inter_gridSquare] at h
    exact h.1⟩

theorem range_gridMapOnCarpet {n : ℕ} (a : Vertex n) :
    range (gridMapOnCarpet a) = gridCellInCarpet a := by
  ext x
  constructor
  · rintro ⟨y, rfl⟩
    exact mem_image_of_mem _ y.property
  · rintro ⟨y, hy, hx⟩
    exact ⟨⟨y, hy⟩, Subtype.ext hx⟩

theorem dist_gridMapOnCarpet {n : ℕ} (a : Vertex n) (x y : Carpet) :
    dist (gridMapOnCarpet a x) (gridMapOnCarpet a y) = ((3 : ℝ) ^ n)⁻¹ * dist x y :=
  dist_gridMap a x.val y.val

theorem injective_gridMapOnCarpet {n : ℕ} (a : Vertex n) : Injective (gridMapOnCarpet a) := by
  intro x y he
  apply eq_of_dist_eq_zero
  have h := dist_gridMapOnCarpet a x y
  rw [he, dist_self] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (by positivity)

theorem continuous_gridMapOnCarpet {n : ℕ} (a : Vertex n) : Continuous (gridMapOnCarpet a) :=
  ((continuous_gridMap a).comp continuous_subtypeVal).subtype_mk _

theorem IsQuasisymmetricIdentity.topology_eq {X : Type*} {d θ : MetricSpace X}
    (h : IsQuasisymmetricIdentity d θ) :
    θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
      d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace :=
  (continuous_id_iff_le.mp h.2.1).antisymm (continuous_id_iff_le.mp h.1)

/-- Dividing distances by a positive constant preserves the topology. -/
@[expose, instance_reducible] noncomputable def divideMetric {X : Type*} (θ : MetricSpace X)
    (t : ℝ) (ht : 0 < t) :
    MetricSpace X := by
  letI : MetricSpace X := θ
  refine MetricSpace.ofDistTopology (fun x y ↦ dist x y / t)
    (fun x ↦ by rw [dist_self, zero_div]) (fun x y ↦ by rw [dist_comm x y])
    (fun x y z ↦ by rw [← add_div]; exact div_le_div_of_nonneg_right (dist_triangle x y z) ht.le)
    (fun S ↦ ?_) (fun x y h ↦ eq_of_dist_eq_zero ((div_eq_zero_iff.mp h).resolve_right ht.ne'))
  rw [Metric.isOpen_iff]
  constructor
  · intro h x hx
    obtain ⟨ε, hε, hball⟩ := h x hx
    refine ⟨ε / t, div_pos hε ht, fun y hy ↦ hball (Metric.mem_ball.mpr ?_)⟩
    rw [dist_comm]
    exact (div_lt_div_iff_of_pos_right ht).mp hy
  · intro h x hx
    obtain ⟨ε, hε, hball⟩ := h x hx
    refine ⟨ε * t, mul_pos hε ht, fun y hy ↦ hball y ((div_lt_iff₀ ht).mpr ?_)⟩
    rw [dist_comm]
    exact Metric.mem_ball.mp hy

/-- The pullback of a metric to a retained square, normalized to diameter one. -/
@[expose, instance_reducible] noncomputable def normalizedGridMetric {n : ℕ}
    (θ : MetricSpace Carpet) (a : Vertex n)
    (hpos : 0 < diamIn[θ] (gridCellInCarpet a)) : MetricSpace Carpet :=
  MetricSpace.induced (gridMapOnCarpet a) (injective_gridMapOnCarpet a)
    (divideMetric θ (diamIn[θ] (gridCellInCarpet a)) hpos)

theorem dist_normalizedGridMetric {n : ℕ} (θ : MetricSpace Carpet) (a : Vertex n)
    (hpos : 0 < diamIn[θ] (gridCellInCarpet a)) (x y : Carpet) :
    distIn[normalizedGridMetric θ a hpos] x y =
      distIn[θ] (gridMapOnCarpet a x) (gridMapOnCarpet a y) / diamIn[θ] (gridCellInCarpet a) :=
  rfl

theorem diam_normalizedGridMetric {n : ℕ} {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (a : Vertex n)
    (hpos : 0 < diamIn[θ] (gridCellInCarpet a)) :
    diamIn[normalizedGridMetric θ a hpos] (univ : Set Carpet) = 1 := by
  let D := diamIn[θ] (gridCellInCarpet a)
  let m := (normalizedGridMetric θ a hpos).toPseudoMetricSpace
  have hC := hθ.isCompact (isCompact_gridCellInCarpet a)
  have hmem (x : Carpet) : gridMapOnCarpet a x ∈ gridCellInCarpet a :=
    range_gridMapOnCarpet a ▸ mem_range_self x
  have hbound (x y : Carpet) : @dist Carpet m.toDist x y ≤ 1 := by
    rw [show @dist Carpet m.toDist x y = _ from dist_normalizedGridMetric θ a hpos x y]
    apply (div_le_iff₀ hpos).mpr
    rw [one_mul]
    exact @Metric.dist_le_diam_of_mem _ _ _ _ θ.toPseudoMetricSpace
      (@IsCompact.isBounded Carpet θ.toPseudoMetricSpace _ hC) (hmem x) (hmem y)
  have hup := @Metric.diam_le_of_forall_dist_le Carpet univ m 1 zero_le_one
    (fun x _ y _ ↦ hbound x y)
  refine hup.antisymm ?_
  obtain ⟨x, _, _, _⟩ := euclidean_cell_interior_ball a
  have hb : @Bornology.IsBounded Carpet m.toBornology univ :=
    (@Metric.isBounded_iff_subset_closedBall Carpet univ m x).mpr
      ⟨1, fun y _ ↦ hbound y x⟩
  let S := @Metric.diam Carpet m univ
  have hS : 0 ≤ S := @Metric.diam_nonneg Carpet _ m
  have hle : D ≤ S * D := by
    refine @Metric.diam_le_of_forall_dist_le Carpet (gridCellInCarpet a) θ.toPseudoMetricSpace
      (S * D) (mul_nonneg hS hpos.le) (fun u hu v hv ↦ ?_)
    rw [← range_gridMapOnCarpet a] at hu hv
    obtain ⟨y, rfl⟩ := hu
    obtain ⟨z, rfl⟩ := hv
    have h := @Metric.dist_le_diam_of_mem _ _ y z m hb (mem_univ _) (mem_univ _)
    exact (div_le_iff₀ hpos).mp h
  have hdiv : D / D ≤ S := (div_le_iff₀ hpos).mpr hle
  have hDne : D ≠ 0 := hpos.ne'
  simpa only [div_self hDne] using hdiv

/-- An unnormalized quasisymmetry ratio bound transports to the normalized
metric with its original control. -/
theorem normalizedGridMetric_dist_le_mul {n : ℕ} {θ : MetricSpace Carpet}
    (a : Vertex n) (hpos : 0 < diamIn[θ] (gridCellInCarpet a)) {η : ℝ≥0 → ℝ≥0}
    (hRatio : ∀ (x y z : Carpet) (t : ℝ≥0), x ≠ z → dist x y ≤ t * dist x z →
      distIn[θ] x y ≤ η t * distIn[θ] x z)
    (x y z : Carpet) (t : ℝ≥0) (hxz : x ≠ z) (hxy : dist x y ≤ t * dist x z) :
    distIn[normalizedGridMetric θ a hpos] x y ≤ η t * distIn[normalizedGridMetric θ a hpos] x z := by
  rw [dist_normalizedGridMetric, dist_normalizedGridMetric, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hpos.le
  refine hRatio _ _ _ t (fun h ↦ hxz (injective_gridMapOnCarpet a h)) ?_
  rw [dist_gridMapOnCarpet, dist_gridMapOnCarpet, mul_left_comm (↑t : ℝ)]
  exact mul_le_mul_of_nonneg_left hxy (by positivity)

end AttainmentCarpet
