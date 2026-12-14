module

public import AttainmentCarpet.MetricCompactness
public import AttainmentCarpet.NormalizedCells

/-!
# A uniform limit of normalized grid metrics
-/

public section

open Filter Set

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "distIn[" θ "]" =>
  @dist _ (@PseudoMetricSpace.toDist _ (@MetricSpace.toPseudoMetricSpace _ θ))
local notation "diamIn[" θ "]" => @Metric.diam _ (@MetricSpace.toPseudoMetricSpace _ θ)

theorem exists_normalized_gridMetric_subseq {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (k : ℕ → ℕ) (A : ∀ i, Vertex (k i)) :
    ∃ (θ₀ : MetricSpace Carpet) (φ : ℕ → ℕ), StrictMono φ ∧
      IsQuasisymmetricIdentity dCarpet θ₀ ∧ diamIn[θ₀] (univ : Set Carpet) = 1 ∧
      TendstoUniformly (fun i (u : Carpet × Carpet) ↦
        distIn[θ] (gridMapOnCarpet (A (φ i)) u.1) (gridMapOnCarpet (A (φ i)) u.2) /
          diamIn[θ] (gridCellInCarpet (A (φ i)))) (fun u ↦ distIn[θ₀] u.1 u.2) atTop := by
  let d : MetricSpace Carpet := dCarpet
  have hBase : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  have hNontrivial : Nontrivial Carpet := by
    obtain ⟨x, y, _, _, hsep, _⟩ := euclidean_cell_interior_ball (cornerVertex 0)
    refine ⟨x, y, fun h ↦ ?_⟩
    rw [h, dist_self] at hsep
    exact (by norm_num : ¬ ((3 : ℝ) ^ 0)⁻¹ / 2 ≤ 0) hsep
  obtain ⟨η, hmono, hRatio⟩ := hθ.exists_dist_le_mul
  obtain ⟨_, _, _, hballs⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  let m (i : ℕ) := normalizedGridMetric θ (A i) (hballs (k i) (A i)).1
  obtain ⟨θ₀, φ, hφ, _, hd, hqs, _, hu⟩ :=
    @exists_quasisymmetric_uniformMetric_subseq Carpet d hBase hNontrivial m η hmono
      (fun i ↦ diam_normalizedGridMetric hθ (A i) (hballs (k i) (A i)).1)
      (fun i ↦ normalizedGridMetric_dist_le_mul (A i) (hballs (k i) (A i)).1 hRatio)
  exact ⟨θ₀, φ, hφ, hqs, hd, hu⟩

end AttainmentCarpet
