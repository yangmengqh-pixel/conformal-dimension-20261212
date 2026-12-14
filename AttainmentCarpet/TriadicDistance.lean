module

public import AttainmentCarpet.MetricWindows

/-!
# Comparing cell diameter with the distance between two nearby points

The least triadic side strictly exceeding the Euclidean separation is
at most three times that separation. Quasisymmetry then compares the
entire cell diameter with the distance of the two test points.
-/

public section

open Set
open scoped NNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "distIn[" θ "]" =>
  @dist Carpet (@PseudoMetricSpace.toDist Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ))
local notation "diamIn[" θ "]" => @Metric.diam Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ)

theorem exists_triadic_scale {r : ℝ} (hr : 0 < r) {N : ℕ} (hN : r < ((3 : ℝ) ^ N)⁻¹) :
    ∃ n ≥ N, r < ((3 : ℝ) ^ n)⁻¹ ∧ ((3 : ℝ) ^ n)⁻¹ ≤ 3 * r := by
  classical
  have he : ∃ n : ℕ, ((3 : ℝ) ^ n)⁻¹ ≤ r := by
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hr (by norm_num : (3 : ℝ)⁻¹ < 1)
    exact ⟨n, by simpa only [inv_pow] using hn.le⟩
  let L := Nat.find he
  have hL : ((3 : ℝ) ^ L)⁻¹ ≤ r := Nat.find_spec he
  have hn : N < L := by
    by_contra! h
    have hpow : (3 : ℝ) ^ L ≤ (3 : ℝ) ^ N := pow_le_pow_right₀ (by norm_num) h
    exact hN.not_ge ((inv_anti₀ (by positivity) hpow).trans hL)
  let n := L - 1
  have heq : n + 1 = L := Nat.sub_add_cancel (by omega)
  have hc : r < ((3 : ℝ) ^ n)⁻¹ := lt_of_not_ge (Nat.find_min he (by omega : n < L))
  have hd : ((3 : ℝ) ^ n)⁻¹ = 3 * ((3 : ℝ) ^ L)⁻¹ := by
    rw [← heq, pow_succ]
    field_simp [show (3 : ℝ) ^ n ≠ 0 by positivity]
  exact ⟨n, by omega, hc, hd.trans_le (mul_le_mul_of_nonneg_left hL (by norm_num))⟩

theorem exists_cell_diam_le_dist_at_scale {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} {a : Vertex n} {x y : Carpet},
      x ∈ gridCellInCarpet a → x ≠ y →
      ((3 : ℝ) ^ n)⁻¹ ≤ 3 * dist x y →
      diamIn[θ] (gridCellInCarpet a) ≤ C * distIn[θ] x y := by
  obtain ⟨η, _, hη⟩ := hθ.exists_dist_le_mul
  let C := max 1 (2 * (η 6 : ℝ))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨C, hC, ?_⟩
  intro n a x y hx hxy hscale
  have hdist (z : Carpet) (hz : z ∈ gridCellInCarpet a) :
      distIn[θ] x z ≤ (η 6 : ℝ) * distIn[θ] x y := by
    apply hη x z y 6 hxy
    have hr := dist_le_two_mul_gridSide (gridCell_subset_gridSquare a hx) (gridCell_subset_gridSquare a hz)
    change dist x z ≤ 2 * ((3 : ℝ) ^ n)⁻¹ at hr
    change dist x z ≤ 6 * dist x y
    linarith only [hr, hscale]
  refine @Metric.diam_le_of_forall_dist_le Carpet _ θ.toPseudoMetricSpace _
    (mul_nonneg hC.le (@dist_nonneg Carpet θ.toPseudoMetricSpace x y)) ?_
  intro u hu v hv
  calc
    _ ≤ distIn[θ] u x + distIn[θ] x v := @dist_triangle Carpet θ.toPseudoMetricSpace _ _ _
    _ ≤ (2 * (η 6 : ℝ)) * distIn[θ] x y := by
      rw [@dist_comm Carpet θ.toPseudoMetricSpace u x]
      linarith only [hdist u hu, hdist v hv]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (@dist_nonneg Carpet θ.toPseudoMetricSpace x y)

private theorem carpet_all_in_zero_cell (x : Carpet) : x ∈ gridCellInCarpet (cornerVertex 0) := by
  change x.val ∈ gridMap (cornerVertex 0) '' carpet
  exact ⟨x.val, x.property, congrFun (gridMap_depth_zero _) x.val⟩

theorem euclidean_carpet_dist_le_four (x y : Carpet) : dist x y ≤ 4 := by
  have h := euclidean_dist_le_of_gridWindow
    (gridCellInCarpet_subset_gridWindow (cornerVertex 0) (carpet_all_in_zero_cell x))
    (gridCellInCarpet_subset_gridWindow (cornerVertex 0) (carpet_all_in_zero_cell y))
  simpa only [pow_zero, div_one, show 2 * ((1 : ℝ) + 1) = 4 by norm_num] using h

theorem exists_quasisymmetric_positive_separation {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ x y : Carpet, δ ≤ dist x y → ε ≤ distIn[θ] x y := by
  obtain ⟨η, _, hη⟩ := hθ.exists_dist_le_mul
  obtain ⟨a, b, _, _, hab, _⟩ := euclidean_cell_interior_ball (cornerVertex 0)
  have hab' : a ≠ b := by
    intro he
    rw [he, dist_self, pow_zero, inv_one] at hab
    norm_num at hab
  let T : ℝ≥0 := ⟨4 / δ, by positivity⟩
  let C := max 1 (2 * (η T : ℝ))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨distIn[θ] a b / C, div_pos ((@dist_pos Carpet θ a b).mpr hab') hC, ?_⟩
  intro x y hxy
  have hne : x ≠ y := (@dist_pos Carpet dCarpet x y).mp (hδ.trans_le hxy)
  have hdist (z : Carpet) : distIn[θ] x z ≤ (η T : ℝ) * distIn[θ] x y := by
    apply hη x z y T hne
    refine (euclidean_carpet_dist_le_four x z).trans ?_
    change 4 ≤ (4 / δ) * dist x y
    rw [div_mul_eq_mul_div]
    exact (le_div_iff₀ hδ).mpr (mul_le_mul_of_nonneg_left hxy (by norm_num))
  apply (div_le_iff₀ hC).mpr
  rw [mul_comm _ C]
  calc
    _ ≤ distIn[θ] a x + distIn[θ] x b := @dist_triangle Carpet θ.toPseudoMetricSpace _ _ _
    _ ≤ (2 * (η T : ℝ)) * distIn[θ] x y := by
      rw [@dist_comm Carpet θ.toPseudoMetricSpace a x]
      linarith only [hdist a, hdist b]
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (@dist_nonneg Carpet θ.toPseudoMetricSpace _ _)

end AttainmentCarpet
