module

public import AttainmentCarpet.FixedScaleOscillation

/-!
# Sampling inside a fixed interior model cell

Every point has a retained fine cell at each depth. Two points closer
than one mesh have touching coarse cells, including all choices at a
shared boundary.
-/

public section

open Set

namespace AttainmentCarpet

theorem exists_cell_covering_point (n : ℕ) (x : Carpet) : ∃ a : Vertex n, x ∈ gridCellInCarpet a := by
  let y : Plane := x.val
  have hx : y ∈ carpet := x.property
  rw [carpet_eq_iUnion_gridCell n] at hx
  obtain ⟨a, ha⟩ := mem_iUnion.mp hx
  exact ⟨a, ha⟩

/-- A choice of a containing cell at every level. -/
@[expose] noncomputable def sampleCell (n : ℕ) (x : Carpet) : Vertex n :=
  (exists_cell_covering_point n x).choose

theorem mem_sampleCell (n : ℕ) (x : Carpet) : x ∈ gridCellInCarpet (sampleCell n x) :=
  (exists_cell_covering_point n x).choose_spec

theorem touchingNeighborhood_of_close_points {n : ℕ} {a b : Vertex n} {x y : Carpet}
    (hx : x ∈ gridCellInCarpet a) (hy : y ∈ gridCellInCarpet b)
    (hxy : dist x y < ((3 : ℝ) ^ n)⁻¹) : TouchingNeighborhood a b := by
  apply touchingNeighborhood_of_gridIndicesClose
  intro j
  have hx' := mem_gridSquare_iff.mp (gridCell_subset_gridSquare a hx) j
  have hy' := mem_gridSquare_iff.mp (gridCell_subset_gridSquare b hy) j
  have hpos : (0 : ℝ) < 3 ^ n := by positivity
  have h := (PiLp.dist_apply_le x.val y.val j).trans_lt hxy
  rw [Real.dist_eq, abs_lt] at h
  have hinv : (3 : ℝ) ^ n * ((3 : ℝ) ^ n)⁻¹ = 1 := mul_inv_cancel₀ hpos.ne'
  have hl := mul_lt_mul_of_pos_left h.1 hpos
  have hr := mul_lt_mul_of_pos_left h.2 hpos
  rw [mul_neg, hinv, mul_sub] at hl
  rw [hinv, mul_sub] at hr
  constructor
  · have hlt : (gridIndex a j : ℝ) < gridIndex b j + 2 := by linarith only [hx'.1, hy'.2, hr]
    exact Nat.le_of_lt_succ (by exact_mod_cast hlt)
  · have hlt : (gridIndex b j : ℝ) < gridIndex a j + 2 := by linarith only [hy'.1, hx'.2, hl]
    exact Nat.le_of_lt_succ (by exact_mod_cast hlt)

theorem buffer_of_cell_meeting_interior_cell {k n : ℕ} (hkn : k + 4 ≤ n)
    (A : Vertex k) (hA : ∀ j, 1 ≤ gridIndex A j ∧ gridIndex A j + 1 < 3 ^ k)
    (a : Vertex n) (ha : (gridCellInCarpet a ∩ gridCellInCarpet A).Nonempty) :
    ∀ j, 25 ≤ gridIndex a j ∧ gridIndex a j + 25 < 3 ^ n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (by omega : k ≤ n)
  obtain ⟨x, hxa, hxA⟩ := ha
  have hm : 4 ≤ m := by omega
  have hM : (81 : ℝ) ≤ 3 ^ m := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) hm
    norm_num only [show (3 : ℝ)^4 = 81 by norm_num] at h
    exact h
  intro j
  have hxa' := coarse_scaled_cell_coordinate_bounds hxa j
  have hxA' := mem_gridSquare_iff.mp (gridCell_subset_gridSquare A hxA) j
  have hA₁ : (1 : ℝ) ≤ gridIndex A j := by exact_mod_cast (hA j).1
  have hA₂ : (gridIndex A j : ℝ) + 2 ≤ 3 ^ k := by
    exact_mod_cast (show gridIndex A j + 2 ≤ 3 ^ k from (hA j).2)
  have hlo := mul_le_mul_of_nonneg_left (hA₁.trans hxA'.1) (by positivity : 0 ≤ (3 : ℝ) ^ m)
  have hhi := mul_le_mul_of_nonneg_left
    (show (3 : ℝ) ^ k * x.val j ≤ 3 ^ k - 1 by linarith only [hxA'.2, hA₂])
    (by positivity : 0 ≤ (3 : ℝ) ^ m)
  rw [mul_one] at hlo
  rw [mul_sub, mul_one, ← pow_add, Nat.add_comm m k] at hhi
  have hl : (25 : ℝ) ≤ gridIndex a j := by linarith only [hM, hlo, hxa'.2]
  have hr : (gridIndex a j : ℝ) + 25 < (3 : ℝ) ^ (k + m) := by
    linarith only [hM, hhi, hxa'.1]
  exact ⟨by exact_mod_cast hl, by exact_mod_cast hr⟩

/-- A retained depth-two square whose closure lies inside the open unit square. -/
@[expose] def interiorModelCell : Vertex 2 :=
  ⟨(⟨2, by decide⟩, ⟨2, by decide⟩), by decide⟩

theorem interiorModelCell_buffer (j : Fin 2) :
    1 ≤ gridIndex interiorModelCell j ∧ gridIndex interiorModelCell j + 1 < 3 ^ 2 := by
  fin_cases j <;> decide

end AttainmentCarpet
