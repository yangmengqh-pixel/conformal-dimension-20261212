module

public import AttainmentCarpet.CellMetric
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A Euclidean ball meets few comparable grid squares

If the radius is at most the grid side, any cell meeting the ball
differs in each integer coordinate by at most two from a cell containing
the center. This bounds the number of cells by twenty-five.
-/

public section

open Function Set

namespace AttainmentCarpet

theorem exists_gridCellInCarpet_mem (n : ℕ) (x : Carpet) :
    ∃ a : Vertex n, x ∈ gridCellInCarpet a := by
  have h : carpet ⊆ ⋃ a : Vertex n, gridCell a := (carpet_eq_iUnion_gridCell n).le
  obtain ⟨a, ha⟩ := mem_iUnion.mp (h x.property)
  exact ⟨a, ha⟩

theorem dist_le_two_mul_gridSide_of_mem_cells {n : ℕ} {a : Vertex n} {x y : Carpet}
    (hx : x ∈ gridCellInCarpet a) (hy : y ∈ gridCellInCarpet a) :
    dist x y ≤ 2 * ((3 : ℝ) ^ n)⁻¹ :=
  dist_le_two_mul_gridSide (gridCell_subset_gridSquare a hx) (gridCell_subset_gridSquare a hy)

theorem gridIndex_sub_le_two_of_dist_le_gridSide {n : ℕ} {a b : Vertex n} {x y : Carpet}
    (hx : x ∈ gridCellInCarpet a) (hy : y ∈ gridCellInCarpet b)
    (hxy : dist x y ≤ ((3 : ℝ) ^ n)⁻¹) (j : Fin 2) :
    gridIndex a j ≤ gridIndex b j + 2 ∧ gridIndex b j ≤ gridIndex a j + 2 := by
  have hx' := (mem_gridSquare_iff.mp (gridCell_subset_gridSquare a hx)) j
  have hy' := (mem_gridSquare_iff.mp (gridCell_subset_gridSquare b hy)) j
  have hp : (0 : ℝ) < 3 ^ n := by positivity
  have h := (PiLp.dist_apply_le x.val y.val j).trans hxy
  rw [Real.dist_eq, abs_le] at h
  have h₀ := mul_le_mul_of_nonneg_left h.1 hp.le
  have h₁ := mul_le_mul_of_nonneg_left h.2 hp.le
  rw [mul_neg, mul_inv_cancel₀ hp.ne', mul_sub] at h₀
  rw [mul_inv_cancel₀ hp.ne', mul_sub] at h₁
  constructor
  · exact_mod_cast (show (gridIndex a j : ℝ) ≤ gridIndex b j + 2 from by
      linarith only [hx'.1, hy'.2, h₁])
  · exact_mod_cast (show (gridIndex b j : ℝ) ≤ gridIndex a j + 2 from by
      linarith only [hx'.2, hy'.1, h₀])

theorem card_cells_meeting_ball_le_twentyFive {n : ℕ} (x : Carpet) {r : ℝ}
    (hr : r ≤ ((3 : ℝ) ^ n)⁻¹) (s : Finset (Vertex n))
    (hs : ∀ a ∈ s, (gridCellInCarpet a ∩ Metric.ball x r).Nonempty) : s.card ≤ 25 := by
  obtain ⟨a, ha⟩ := exists_gridCellInCarpet_mem n x
  have hclose (b : ↥s) (j : Fin 2) :
      gridIndex a j ≤ gridIndex b.val j + 2 ∧ gridIndex b.val j ≤ gridIndex a j + 2 := by
    obtain ⟨y, hy, hy'⟩ := hs b.val b.property
    exact gridIndex_sub_le_two_of_dist_le_gridSide ha hy
      ((dist_comm x y).trans_le ((Metric.mem_ball.mp hy').le.trans hr)) j
  let g (b : ↥s) (j : Fin 2) : Fin 5 :=
    ⟨gridIndex b.val j + 2 - gridIndex a j, by have h := (hclose b j).2; omega⟩
  let f (b : ↥s) : Fin 5 × Fin 5 := (g b 0, g b 1)
  have hF : Injective f := by
    intro b c he
    apply Subtype.ext
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      have h := congrArg (fun z : Fin 5 × Fin 5 ↦ z.1.val) he
      change gridIndex b.val 0 + 2 - gridIndex a 0 = gridIndex c.val 0 + 2 - gridIndex a 0 at h
      change gridIndex b.val 0 = gridIndex c.val 0
      have hb := (hclose b 0).1
      have hc := (hclose c 0).1
      omega
    · apply Fin.ext
      have h := congrArg (fun z : Fin 5 × Fin 5 ↦ z.2.val) he
      change gridIndex b.val 1 + 2 - gridIndex a 1 = gridIndex c.val 1 + 2 - gridIndex a 1 at h
      change gridIndex b.val 1 = gridIndex c.val 1
      have hb := (hclose b 1).1
      have hc := (hclose c 1).1
      omega
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin] using
    Fintype.card_le_of_injective f hF

end AttainmentCarpet
