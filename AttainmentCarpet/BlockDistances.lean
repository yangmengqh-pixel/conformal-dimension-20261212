module

public import AttainmentCarpet.WeightedDistance

/-!
# Distances and scales of the block grid

The sup distance gives the stopping depth between two points. Pairs in
one cell have distance at most its side length, and sufficiently close
points in cells of equal depth lie in intersecting cells.
-/

public section

open Filter Set
open scoped Topology

namespace AttainmentCarpet

/-- The scale factor of a block of ternary subdivisions. -/
@[expose] def blockBase (n : ℕ) : ℝ := 3 ^ n

/-- The Euclidean side length of a square after `k` blocks. -/
@[expose] noncomputable def blockSide (n k : ℕ) : ℝ := (blockBase n ^ k)⁻¹

theorem blockBase_pos (n : ℕ) : 0 < blockBase n := by unfold blockBase; positivity

theorem one_lt_blockBase {n : ℕ} (hn : 0 < n) : 1 < blockBase n := by
  exact one_lt_pow₀ (by norm_num : (1 : ℝ) < 3) hn.ne'

theorem blockSide_pos (n k : ℕ) : 0 < blockSide n k := inv_pos.mpr (pow_pos (blockBase_pos n) _)

theorem blockSide_eq_inv_gridWidth (n k : ℕ) : blockSide n k = ((3 : ℝ)^(k*n))⁻¹ := by
  rw [blockSide,blockBase,Nat.mul_comm k n,pow_mul]

theorem blockBase_mul_blockSide_succ (n k : ℕ) : blockBase n * blockSide n (k+1) = blockSide n k := by
  unfold blockSide
  rw [pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ (blockBase_pos n).ne', one_mul]

theorem tendsto_blockSide_zero {n : ℕ} (hn : 0 < n) : Tendsto (blockSide n) atTop (𝓝 0) := by
  change Tendsto (fun k : ℕ ↦ (blockBase n ^ k)⁻¹) atTop (𝓝 0)
  simp only [← inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (blockBase_pos n).le)
    (inv_lt_one_of_one_lt₀ (one_lt_blockBase hn))

/-- Sup distance in the two original planar coordinates. -/
@[expose] def gridSupDistance (x y : Carpet) : ℝ := max |x.val 0 - y.val 0| |x.val 1 - y.val 1|

theorem gridSupDistance_comm (x y : Carpet) : gridSupDistance x y = gridSupDistance y x := by
  unfold gridSupDistance
  rw [abs_sub_comm (x.val 0),abs_sub_comm (x.val 1)]

theorem gridSupDistance_triangle (x y z : Carpet) :
    gridSupDistance x z ≤ gridSupDistance x y + gridSupDistance y z := by
  apply max_le
  · exact (abs_sub_le (x.val 0) (y.val 0) (z.val 0)).trans
      (add_le_add (le_max_left _ _) (le_max_left _ _))
  · exact (abs_sub_le (x.val 1) (y.val 1) (z.val 1)).trans
      (add_le_add (le_max_right _ _) (le_max_right _ _))

theorem gridSupDistance_pos {x y : Carpet} (h : x ≠ y) : 0 < gridSupDistance x y := by
  by_contra! h'
  apply h
  apply Subtype.ext
  apply PiLp.ext
  intro i
  have hh : |x.val i - y.val i| ≤ gridSupDistance x y := by
    fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm (hh.trans h') (abs_nonneg _)))

theorem gridSupDistance_le_dist (x y : Carpet) : gridSupDistance x y ≤ dist x y := by
  change gridSupDistance x y ≤ dist x.val y.val
  apply max_le
  · simpa only [Real.dist_eq] using PiLp.dist_apply_le x.val y.val 0
  · simpa only [Real.dist_eq] using PiLp.dist_apply_le x.val y.val 1

theorem dist_le_two_gridSupDistance (x y : Carpet) : dist x y ≤ 2 * gridSupDistance x y := by
  have h₀ : |x.val 0 - y.val 0| ≤ gridSupDistance x y := le_max_left _ _
  have h₁ : |x.val 1 - y.val 1| ≤ gridSupDistance x y := le_max_right _ _
  have hn := (abs_nonneg _).trans h₀
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg zero_le_two hn)).mp
  change dist x.val y.val ^ 2 ≤ _
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two,Real.dist_eq]
  have h₀' := (sq_le_sq₀ (abs_nonneg _) hn).mpr h₀
  have h₁' := (sq_le_sq₀ (abs_nonneg _) hn).mpr h₁
  nlinarith only [h₀',h₁',sq_nonneg (gridSupDistance x y)]

theorem gridSupDistance_le_one (x y : Carpet) : gridSupDistance x y ≤ 1 := by
  have hx : x.val ∈ stage 0 := mem_iInter.mp x.property 0
  have hy : y.val ∈ stage 0 := mem_iInter.mp y.property 0
  have h (i : Fin 2) : |x.val i - y.val i| ≤ 1 := by
    have h₀ := hx i
    have h₁ := hy i
    exact abs_le.mpr ⟨by linarith only [h₀.1,h₁.2],by linarith only [h₀.2,h₁.1]⟩
  exact max_le (h 0) (h 1)

theorem gridSupDistance_le_blockSide_of_mem_cell {n k : ℕ} {a : BlockVertex n k}
    {x y : Carpet} (hx : x ∈ gridCellInCarpet a) (hy : y ∈ gridCellInCarpet a) :
    gridSupDistance x y ≤ blockSide n k := by
  have h (i : Fin 2) : |x.val i - y.val i| ≤ blockSide n k := by
    have h₀ := mem_gridSquare_iff.mp (gridCell_subset_gridSquare a hx) i
    have h₁ := mem_gridSquare_iff.mp (gridCell_subset_gridSquare a hy) i
    rw [blockSide_eq_inv_gridWidth,← one_div]
    apply (le_div_iff₀ (by positivity)).mpr
    have he : |x.val i - y.val i| * (3 : ℝ) ^ (k*n) =
        |(3 : ℝ) ^ (k*n) * x.val i - (3 : ℝ) ^ (k*n) * y.val i| := by
      rw [← mul_sub,abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ 3 ^ (k*n) by positivity),mul_comm]
    rw [he]
    exact abs_le.mpr ⟨by linarith only [h₀.1,h₁.2],by linarith only [h₀.2,h₁.1]⟩
  exact max_le (h 0) (h 1)

theorem gridCell_overlap_of_gridSupDistance_lt {n k : ℕ} {a b : BlockVertex n k}
    {x y : Carpet} (hx : x ∈ gridCellInCarpet a) (hy : y ∈ gridCellInCarpet b)
    (hxy : gridSupDistance x y < blockSide n k) :
    (gridCellInCarpet a ∩ gridCellInCarpet b).Nonempty := by
  have h (i : Fin 2) : gridIndex a i ≤ gridIndex b i + 1 ∧ gridIndex b i ≤ gridIndex a i + 1 := by
    have h₀ := mem_gridSquare_iff.mp (gridCell_subset_gridSquare a hx) i
    have h₁ := mem_gridSquare_iff.mp (gridCell_subset_gridSquare b hy) i
    have hsup : |x.val i - y.val i| ≤ gridSupDistance x y := by
      fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    have hi := hsup.trans_lt hxy
    rw [blockSide_eq_inv_gridWidth,← one_div,lt_div_iff₀ (by positivity)] at hi
    have he : |x.val i - y.val i| * (3 : ℝ) ^ (k*n) =
        |(3 : ℝ) ^ (k*n) * x.val i - (3 : ℝ) ^ (k*n) * y.val i| := by
      rw [← mul_sub,abs_mul,abs_of_nonneg (show (0 : ℝ) ≤ 3 ^ (k*n) by positivity),mul_comm]
    rw [he,abs_lt] at hi
    have hl : (gridIndex a i : ℝ) < (gridIndex b i : ℝ) + 2 := by linarith only [h₀.1,h₁.2,hi.2]
    have hr : (gridIndex b i : ℝ) < (gridIndex a i : ℝ) + 2 := by linarith only [h₀.2,h₁.1,hi.1]
    exact ⟨Nat.le_of_lt_succ (by exact_mod_cast hl),Nat.le_of_lt_succ (by exact_mod_cast hr)⟩
  let z (i : Fin 2) := max (gridIndex a i) (gridIndex b i)
  exact exists_overlap_of_cornerIncidentCells
    (mem_cornerIncidentCells.mpr fun i ↦ ⟨le_max_left _ _,max_le (Nat.le_succ _) (h i).2⟩)
    (mem_cornerIncidentCells.mpr fun i ↦ ⟨le_max_right _ _,max_le (h i).1 (Nat.le_succ _)⟩)

theorem exists_block_scale {n : ℕ} (hn : 0 < n) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    ∃ k : ℕ, blockSide n k ≤ t ∧ t < blockBase n * blockSide n k := by
  have h : ∃ k, blockSide n k ≤ t :=
    ((tendsto_blockSide_zero hn).eventually (eventually_le_nhds ht)).exists
  refine ⟨Nat.find h,Nat.find_spec h,?_⟩
  cases hN : Nat.find h with
  | zero =>
    rw [blockSide,pow_zero,inv_one,mul_one]
    exact ht₁.trans_lt (one_lt_blockBase hn)
  | succ k =>
    rw [blockBase_mul_blockSide_succ]
    exact lt_of_not_ge (Nat.find_min h (by omega))

end AttainmentCarpet
