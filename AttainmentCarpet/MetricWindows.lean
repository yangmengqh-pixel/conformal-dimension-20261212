module

public import AttainmentCarpet.SampleEnergy
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Quasisymmetric metric cutoffs in fixed multiples of a grid square

Window radii are measured in units of the coarse side length, from its
lower left corner. Metric support and Lipschitz bounds are uniform at
all depths.
-/

public section

open Set
open scoped NNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "distIn[" θ "]" =>
  @dist Carpet (@PseudoMetricSpace.toDist Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ))
local notation "diamIn[" θ "]" => @Metric.diam Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ)

/-- Closed window centered at the lower left corner, in grid units. -/
@[expose] def GridWindow {n : ℕ} (a : Vertex n) (r : ℝ) : Set Carpet :=
  {z | ∀ j : Fin 2, |(3 : ℝ) ^ n * z.val j - (gridIndex a j : ℝ)| ≤ r}

theorem gridCellInCarpet_subset_gridWindow {n : ℕ} (a : Vertex n) :
    gridCellInCarpet a ⊆ GridWindow a 1 := by
  intro z hz j
  have h := mem_gridSquare_iff.mp (gridCell_subset_gridSquare a hz) j
  apply abs_le.mpr
  constructor <;> linarith [h.1, h.2]

theorem gridWindow_mono {n : ℕ} (a : Vertex n) {r s : ℝ} (h : r ≤ s) :
    GridWindow a r ⊆ GridWindow a s :=
  fun _ hz j ↦ (hz j).trans h

theorem euclidean_dist_le_of_gridWindow {n : ℕ} {a : Vertex n} {u v : Carpet} {r s : ℝ}
    (hu : u ∈ GridWindow a r) (hv : v ∈ GridWindow a s) :
    dist u v ≤ 2 * (r + s) / (3 : ℝ) ^ n := by
  have hr := (abs_nonneg _).trans (hu 0)
  have hs := (abs_nonneg _).trans (hv 0)
  have hs₀ : (0 : ℝ) < 3 ^ n := by positivity
  have hc (j : Fin 2) : |u.val j - v.val j| ≤ (r + s) / (3 : ℝ) ^ n := by
    apply (le_div_iff₀ hs₀).mpr
    rw [mul_comm, ← abs_of_pos hs₀, ← abs_mul, mul_sub]
    rw [show |(3 : ℝ) ^ n * u.val j - (3 : ℝ) ^ n * v.val j| =
        |((3 : ℝ) ^ n * u.val j - gridIndex a j) - ((3 : ℝ) ^ n * v.val j - gridIndex a j)| by
        congr 1; ring]
    rw [sub_eq_add_neg]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg]
    exact add_le_add (hu j) (hv j)
  change dist u.val v.val ≤ _
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  have h₀ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hc 0)
  have h₁ := (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr (hc 1)
  simp only [sq_abs] at h₀ h₁
  rw [mul_div_assoc]
  nlinarith only [h₀, h₁, sq_nonneg ((r + s) / (3 : ℝ) ^ n)]

theorem euclidean_dist_lower_of_gridWindow_compl {n : ℕ} {a : Vertex n}
    {u v : Carpet} {r s : ℝ} (hu : u ∈ GridWindow a r) (hv : v ∉ GridWindow a s) :
    (s - r) / (3 : ℝ) ^ n ≤ dist u v := by
  have hv' : ∃ j : Fin 2, s < |(3 : ℝ) ^ n * v.val j - (gridIndex a j : ℝ)| := by
    change ¬ ∀ j : Fin 2, |(3 : ℝ) ^ n * v.val j - (gridIndex a j : ℝ)| ≤ s at hv
    push Not at hv
    exact hv
  obtain ⟨j, hj⟩ := hv'
  have h := PiLp.dist_apply_le u.val v.val j
  rw [Real.dist_eq, abs_sub_comm] at h
  have hs₀ : (0 : ℝ) < 3 ^ n := by positivity
  apply (div_le_iff₀ hs₀).mpr
  change _ ≤ dist u.val v.val * _
  have htri := abs_add_le ((3 : ℝ) ^ n * (v.val j - u.val j)) ((3 : ℝ) ^ n * u.val j - gridIndex a j)
  rw [show (3 : ℝ) ^ n * (v.val j - u.val j) + ((3 : ℝ) ^ n * u.val j - gridIndex a j) =
    (3 : ℝ) ^ n * v.val j - gridIndex a j by ring, abs_mul, abs_of_pos hs₀] at htri
  have hx := mul_le_mul_of_nonneg_left h hs₀.le
  nlinarith only [hu j, hj, htri, hx]

theorem exists_quasisymmetric_gridWindow_ball {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (a : Vertex n), ∃ x ∈ gridCellInCarpet a,
      GridWindow a 20 ⊆ @Metric.ball Carpet θ.toPseudoMetricSpace x
        (B * diamIn[θ] (gridCellInCarpet a)) := by
  obtain ⟨η, _, hη⟩ := hθ.exists_dist_le_mul
  let B : ℝ := (η 84 : ℝ) + 1
  have hB : 0 < B := by dsimp [B]; positivity
  refine ⟨B, hB, fun n a ↦ ?_⟩
  obtain ⟨x, z, hx, hz, hsep, _⟩ := euclidean_cell_interior_ball a
  refine ⟨x, hx, fun y hy ↦ ?_⟩
  let s : ℝ := (3 : ℝ) ^ n
  have hs : 0 < s := by dsimp [s]; positivity
  have hxz : x ≠ z := by
    intro he
    rw [he, dist_self] at hsep
    exact (half_pos (inv_pos.mpr hs)).not_ge hsep
  have hC := hθ.isCompact (isCompact_gridCellInCarpet a)
  have hD := @Metric.dist_le_diam_of_mem Carpet _ x z θ.toPseudoMetricSpace (@IsCompact.isBounded Carpet θ.toPseudoMetricSpace _ hC) hx hz
  have hpos : 0 < diamIn[θ] (gridCellInCarpet a) := ((@dist_pos Carpet θ x z).mpr hxz).trans_le hD
  have hupper := euclidean_dist_le_of_gridWindow (gridCellInCarpet_subset_gridWindow a hx) hy
  have hxy : dist x y ≤ (84 : ℝ≥0) * dist x z := by
    norm_num only [NNReal.coe_ofNat] at *
    change dist x y ≤ 84 * dist x z
    have hu : dist x y ≤ 42 / s := by simpa [s] using hupper
    have hlow : s⁻¹ / 2 ≤ dist x z := hsep
    rw [div_eq_mul_inv] at hu
    linarith
  have hbound := (hη x y z 84 hxz hxy).trans (mul_le_mul_of_nonneg_left hD (η 84).coe_nonneg)
  change distIn[θ] y x < B * diamIn[θ] (gridCellInCarpet a)
  rw [@dist_comm Carpet θ.toPseudoMetricSpace]
  refine hbound.trans_lt ?_
  dsimp [B]
  rw [add_mul, one_mul]
  exact lt_add_of_pos_right _ hpos

theorem exists_quasisymmetric_gridWindow_cutoff {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) :
    ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (a : Vertex n), ∃ f : Carpet → ℝ,
      (∀ x, 0 ≤ f x) ∧ (∀ x ∈ GridWindow a 4, f x = 1) ∧
      (∀ x ∉ GridWindow a 10, f x = 0) ∧
      ∀ x y, |f y - f x| ≤ (c * diamIn[θ] (gridCellInCarpet a))⁻¹ * distIn[θ] x y := by
  obtain ⟨η, _, hη⟩ := hθ.exists_dist_le_mul
  obtain ⟨_, _, _, hpos⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  let C : ℝ := max 1 (2 * (η 2 : ℝ))
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let c : ℝ := C⁻¹
  refine ⟨c, inv_pos.mpr hC, fun n a ↦ ?_⟩
  let d := diamIn[θ] (gridCellInCarpet a)
  let r := c * d
  have hr : 0 < r := mul_pos (inv_pos.mpr hC) (hpos n a).1
  let : PseudoMetricSpace Carpet := θ.toPseudoMetricSpace
  let A := GridWindow a 4
  have hA : A.Nonempty := by
    obtain ⟨x, hx, _⟩ := (hpos n a).2
    exact ⟨x, gridWindow_mono a (by norm_num) (gridCellInCarpet_subset_gridWindow a hx)⟩
  have hfar (y : Carpet) (hy : y ∉ GridWindow a 10) : r ≤ Metric.infDist y A := by
    apply (Metric.le_infDist hA).mpr
    intro x hx
    have hlow := euclidean_dist_lower_of_gridWindow_compl hx hy
    have hxy : x ≠ y := by
      intro he
      exact hy (he ▸ gridWindow_mono a (by norm_num : (4 : ℝ) ≤ 10) hx)
    have hdist (z : Carpet) (hz : z ∈ gridCellInCarpet a) :
        distIn[θ] x z ≤ (η 2 : ℝ) * distIn[θ] x y := by
      apply hη x z y 2 hxy
      have hupper := euclidean_dist_le_of_gridWindow hx (gridCellInCarpet_subset_gridWindow a hz)
      norm_num only [NNReal.coe_ofNat] at *
      change dist x.val z.val ≤ 2 * dist x.val y.val
      change dist x.val z.val ≤ 10 / (3 : ℝ) ^ n at hupper
      have hbase : 10 / (3 : ℝ) ^ n ≤ 2 * (6 / (3 : ℝ) ^ n) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right (by norm_num) (by positivity)
      exact hupper.trans (hbase.trans (mul_le_mul_of_nonneg_left hlow zero_le_two))
    have hd : d ≤ C * distIn[θ] x y := by
      apply Metric.diam_le_of_forall_dist_le (mul_nonneg hC.le dist_nonneg)
      intro z hz w hw
      calc
        dist z w ≤ dist z x + dist x w := dist_triangle _ _ _
        _ ≤ (2 * (η 2 : ℝ)) * dist x y := by rw [dist_comm z x]; linarith only [hdist z hz, hdist w hw]
        _ ≤ C * dist x y := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
    rw [dist_comm y x]
    change C⁻¹ * d ≤ _
    exact (inv_mul_le_iff₀ hC).mpr hd
  let clip (t : ℝ) := max 0 (1 - t)
  let f (x : Carpet) := clip (Metric.infDist x A / r)
  have hbase : LipschitzWith 1 (fun t : ℝ ↦ 1 - t) := by
    refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, show 1 - x - (1 - y) = y - x by ring,
      abs_sub_comm]
  have hclip : LipschitzWith 1 clip := hbase.const_max 0
  refine ⟨f, fun _ ↦ le_max_left _ _, ?_, ?_, ?_⟩
  · intro x hx
    simp [f, clip, Metric.infDist_zero_of_mem (show x ∈ A from hx)]
  · intro x hx
    have h : 1 ≤ Metric.infDist x A / r := (le_div_iff₀ hr).mpr (by simpa only [one_mul] using hfar x hx)
    exact max_eq_left (sub_nonpos.mpr h)
  · intro x y
    have he := hclip.dist_le_mul (Metric.infDist y A / r) (Metric.infDist x A / r)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul, ← sub_div, abs_div, abs_of_pos hr] at he
    have hdist := (Metric.lipschitz_infDist_pt A).dist_le_mul y x
    rw [Real.dist_eq, NNReal.coe_one, one_mul, dist_comm y x] at hdist
    exact he.trans (by
      change |Metric.infDist y A - Metric.infDist x A| / r ≤ r⁻¹ * dist x y
      rw [div_eq_mul_inv, mul_comm r⁻¹]
      exact mul_le_mul_of_nonneg_right hdist (inv_nonneg.mpr hr.le))

end AttainmentCarpet
