module

public import AttainmentCarpet.HoleCellContainment
public import AttainmentCarpet.LocalModelChart

/-!
# A uniform distance comparison between distinct peripheral circles

Inside a retained model cell the other holes lie in finer retained
parents. A hole has one side length of clearance to its parent walls.
Quasisymmetry transfers this Euclidean bound to the working metric.
-/

public section

open Set

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "infDistIn[" θ "]" => @Metric.infDist Carpet pMetric[θ]

theorem MissingBlock.inv_gridSide_le_dist_of_outside_birth {d : ℕ} (a : Vertex d)
    {x y : Carpet} (hx : x ∈ (MissingBlock.center a.val).perimeter)
    (hy : y ∉ gridCellInterior a) :
    ((3:ℝ)^(d+1))⁻¹ ≤ dist x y := by
  obtain ⟨j,hj⟩ := not_forall.mp hy
  have hJ : ¬ ((gridIndex a j : ℝ) < (3:ℝ)^d*y.val j ∧
      (3:ℝ)^d*y.val j < (gridIndex a j : ℝ)+1) := hj
  have hxJ : (3:ℝ)*(gridIndex a j : ℝ)+1 ≤ (3:ℝ)^(d+1)*x.val j ∧
      (3:ℝ)^(d+1)*x.val j ≤ (3:ℝ)*(gridIndex a j : ℝ)+2 := by
    obtain ⟨h₀,h₁,h₂,h₃,_⟩ := hx
    fin_cases j
    · change (↑(3*a.val.1.val+1 : ℕ):ℝ) ≤ (3:ℝ)^(d+1)*x.val 0 at h₀
      change (3:ℝ)^(d+1)*x.val 0 ≤ (↑(3*a.val.1.val+1 : ℕ):ℝ)+((1:ℕ):ℝ) at h₁
      change (3:ℝ)*(a.val.1.val:ℝ)+1 ≤ (3:ℝ)^(d+1)*x.val 0 ∧
        (3:ℝ)^(d+1)*x.val 0 ≤ (3:ℝ)*(a.val.1.val:ℝ)+2
      push_cast at h₀ h₁
      exact ⟨h₀,by linarith only [h₁]⟩
    · change (↑(3*a.val.2.val+1 : ℕ):ℝ) ≤ (3:ℝ)^(d+1)*x.val 1 at h₂
      change (3:ℝ)^(d+1)*x.val 1 ≤ (↑(3*a.val.2.val+1 : ℕ):ℝ)+((1:ℕ):ℝ) at h₃
      change (3:ℝ)*(a.val.2.val:ℝ)+1 ≤ (3:ℝ)^(d+1)*x.val 1 ∧
        (3:ℝ)^(d+1)*x.val 1 ≤ (3:ℝ)*(a.val.2.val:ℝ)+2
      push_cast at h₂ h₃
      exact ⟨h₂,by linarith only [h₃]⟩
  have hpos : (0:ℝ) < 3^(d+1) := by positivity
  have he : (3:ℝ)*((3:ℝ)^d*y.val j) = (3:ℝ)^(d+1)*y.val j := by rw [pow_succ]; ring
  have hd : ((3:ℝ)^(d+1))⁻¹ ≤ |x.val j-y.val j| := by
    apply (inv_le_iff_one_le_mul₀' hpos).mpr
    rcases not_and_or.mp hJ with h | h
    · have hY := mul_le_mul_of_nonneg_left (le_of_not_gt h) (by norm_num : (0:ℝ) ≤ 3)
      rw [he] at hY
      have hg : (1:ℝ) ≤ (3:ℝ)^(d+1)*(x.val j-y.val j) := by
        rw [mul_sub]
        linarith only [hxJ.1,hY]
      exact hg.trans (mul_le_mul_of_nonneg_left (le_abs_self _) hpos.le)
    · have hY := mul_le_mul_of_nonneg_left (le_of_not_gt h) (by norm_num : (0:ℝ) ≤ 3)
      rw [he] at hY
      have hg : (1:ℝ) ≤ (3:ℝ)^(d+1)*(-(x.val j-y.val j)) := by
        rw [neg_sub,mul_sub]
        linarith only [hxJ.2,hY]
      exact hg.trans (mul_le_mul_of_nonneg_left (neg_le_abs _) hpos.le)
  change _ ≤ dist x.val y.val
  exact hd.trans (by simpa only [Real.dist_eq] using PiLp.dist_apply_le x.val y.val j)

theorem exists_peripheral_infDist_ratio {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {k : ℕ} (A : Vertex k)
    (hP : (MissingBlock.center A.val).perimeter.Nonempty) :
    ∃ C ≥ (1:ℝ), ∀ x ∈ gridCellInterior A, ∀ y : Carpet, SamePeripheralClass x y →
      infDistIn[θ] y (MissingBlock.center A.val).perimeter ≤
        C*infDistIn[θ] x (MissingBlock.center A.val).perimeter := by
  let P := (MissingBlock.center A.val).perimeter
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  obtain ⟨η,_,hη⟩ := hθ.exists_dist_le_mul
  let C := 1+(η 6 : ℝ)
  have hη₀ : 0 ≤ (η 6 : ℝ) := NNReal.coe_nonneg _
  refine ⟨C,by dsimp [C]; linarith only [hη₀],?_⟩
  intro x hx y hsame
  rcases hsame with rfl | ⟨d,a,hxP,hyP⟩
  · exact le_mul_of_one_le_left (@Metric.infDist_nonneg Carpet pMetric[θ] P x) (by
      dsimp [C]; linarith only [hη₀])
  have hd := MissingBlock.center_depth_of_meets_interior A a hxP hx
  by_cases hdk : d = k
  · subst d
    have he : a = A := by
      by_contra hne
      exact Set.disjoint_left.mp (gridCellInteriors_disjoint hne)
        ((MissingBlock.center_perimeter_subset_parent_interior a) hxP) hx
    subst a
    rw [@Metric.infDist_zero_of_mem Carpet pMetric[θ] P y hyP,
      @Metric.infDist_zero_of_mem Carpet pMetric[θ] P x hxP,mul_zero]
  have hk : k+1 ≤ d := by omega
  have hsep := (MissingBlock.center A.val).perimeter_disjoint_gridCellInterior_of_le A.property a hk
  have hPc := hθ.isCompact (MissingBlock.isClosed_perimeter (MissingBlock.center A.val)).isCompact
  obtain ⟨z,hz,hzDist⟩ := @IsCompact.exists_infDist_eq_dist Carpet pMetric[θ] P hPc hP x
  have hzn : z ∉ gridCellInterior a := fun h ↦ Set.disjoint_left.mp hsep hz h
  have hxz : x ≠ z := fun he ↦ hzn (he ▸ (MissingBlock.center_perimeter_subset_parent_interior a hxP))
  have hdist₁ := MissingBlock.inv_gridSide_le_dist_of_outside_birth a hxP hzn
  have hdist₂ := dist_le_two_mul_gridSide_of_mem_cells
    (gridCellInterior_subset _ (MissingBlock.center_perimeter_subset_parent_interior a hxP))
    (gridCellInterior_subset _ (MissingBlock.center_perimeter_subset_parent_interior a hyP))
  have hr : dist x y ≤ (6:ℝ)*dist x z := by
    have he : 2*((3:ℝ)^d)⁻¹ = 6*((3:ℝ)^(d+1))⁻¹ := by rw [pow_succ,mul_inv]; ring
    rw [he] at hdist₂
    exact hdist₂.trans (mul_le_mul_of_nonneg_left hdist₁ (by norm_num))
  have h := hη x y z 6 hxz hr
  exact (@Metric.infDist_le_dist_of_mem Carpet pMetric[θ] P y z hz).trans
    ((@dist_triangle Carpet pMetric[θ] y x z).trans (by
      rw [@dist_comm Carpet pMetric[θ] y x,← hzDist]
      rw [← hzDist] at h
      dsimp only [C]
      linarith only [h]))

end AttainmentCarpet
