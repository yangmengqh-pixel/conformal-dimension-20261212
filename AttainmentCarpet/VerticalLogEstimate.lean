module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Logarithmic oscillation along a vertical path

The scalar inequality and weighted Cauchy–Schwarz step for (6.4).
The stream increments supply the positive lengths of the path edges.
-/

public section

open scoped BigOperators

namespace AttainmentCarpet

private theorem le_sinh_of_nonneg {z : ℝ} (hz : 0 ≤ z) : z ≤ Real.sinh z := by
  rcases hz.eq_or_lt with rfl | hz'
  · simp
  obtain ⟨x, _, h⟩ := exists_deriv_eq_slope Real.sinh hz'
    Real.continuous_sinh.continuousOn Real.differentiable_sinh.differentiableOn
  rw [Real.deriv_sinh, Real.sinh_zero, sub_zero, sub_zero] at h
  have hle : (1 : ℝ) ≤ Real.sinh z / z := h ▸ Real.one_le_cosh x
  have hmul := (le_div_iff₀ hz').mp hle
  simpa only [one_mul] using hmul

private theorem log_sub_sq_le_of_le {X Y : ℝ} (hY : 0 < Y) (hYX : Y ≤ X) :
    (Real.log X - Real.log Y) ^ 2 ≤ (X - Y) ^ 2 / (X * Y) := by
  have hX := hY.trans_le hYX
  let x := Real.sqrt X
  let y := Real.sqrt Y
  let u := (Real.log X - Real.log Y) / 2
  have hx : 0 < x := Real.sqrt_pos.mpr hX
  have hy : 0 < y := Real.sqrt_pos.mpr hY
  have hx2 : x ^ 2 = X := Real.sq_sqrt hX.le
  have hy2 : y ^ 2 = Y := Real.sq_sqrt hY.le
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr (Real.log_le_log hY hYX)) zero_le_two
  have hu' : u = Real.log (x / y) := by
    rw [Real.log_div hx.ne' hy.ne']
    dsimp only [u, x, y]
    rw [Real.log_sqrt hX.le, Real.log_sqrt hY.le, sub_div]
  have hs : (2 * Real.sinh u) ^ 2 = (X - Y) ^ 2 / (X * Y) := by
    rw [Real.sinh_eq, Real.exp_neg, hu', Real.exp_log (div_pos hx hy), ← hx2, ← hy2]
    field_simp [hx.ne', hy.ne']
  have h := pow_le_pow_left₀ (mul_nonneg zero_le_two hu)
    (mul_le_mul_of_nonneg_left (le_sinh_of_nonneg hu) zero_le_two) 2
  rw [hs] at h
  have he : 2 * u = Real.log X - Real.log Y := by dsimp [u]; ring
  rwa [he] at h

/-- The square of the logarithmic increment is bounded by the relative
quadratic increment, with constant one. -/
theorem log_sub_sq_le {X Y : ℝ} (hX : 0 < X) (hY : 0 < Y) :
    (Real.log X - Real.log Y) ^ 2 ≤ (X - Y) ^ 2 / (X * Y) := by
  rcases le_total Y X with h | h
  · exact log_sub_sq_le_of_le hY h
  · have h' := log_sub_sq_le_of_le hX h
    rw [← neg_sub (Real.log X) (Real.log Y), neg_sq, ← neg_sub X Y, neg_sq, mul_comm Y X] at h'
    exact h'

/-- On a finite vertical path the squared logarithmic endpoint difference
is at most its length times the weighted relative quadratic energy. -/
theorem log_endpoint_sq_le_length_mul_energy (N : ℕ) (u l : ℕ → ℝ)
    (hu : ∀ i ≤ N, 0 < u i) (hl : ∀ i < N, 0 < l i) :
    (Real.log (u N) - Real.log (u 0)) ^ 2 ≤
      (∑ i ∈ Finset.range N, l i) *
        ∑ i ∈ Finset.range N, (u (i + 1) - u i) ^ 2 / (u (i + 1) * u i * l i) := by
  let f (i : ℕ) := Real.log (u (i + 1)) - Real.log (u i)
  have htelescope (n : ℕ) : (∑ i ∈ Finset.range n, f i) = Real.log (u n) - Real.log (u 0) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      dsimp [f]
      ring
  have hbound : (∑ i ∈ Finset.range N, f i ^ 2 / l i) ≤
      ∑ i ∈ Finset.range N, (u (i + 1) - u i) ^ 2 / (u (i + 1) * u i * l i) := by
    apply Finset.sum_le_sum
    intro i hi
    have hi' := Finset.mem_range.mp hi
    rw [← div_div]
    exact div_le_div_of_nonneg_right
      (log_sub_sq_le (hu (i + 1) (Nat.succ_le_of_lt hi')) (hu i hi'.le)) (hl i hi').le
  rcases N.eq_zero_or_pos with rfl | hN
  · simp
  have hL : 0 < ∑ i ∈ Finset.range N, l i := by
    refine (hl 0 hN).trans_le ?_
    exact Finset.single_le_sum (fun i hi ↦ (hl i (Finset.mem_range.mp hi)).le)
      (Finset.mem_range.mpr hN)
  have hC := Finset.sq_sum_div_le_sum_sq_div (Finset.range N) f
    (fun i hi ↦ hl i (Finset.mem_range.mp hi))
  rw [htelescope] at hC
  exact (div_le_iff₀ hL).mp ((hC.trans hbound)) |>.trans_eq (mul_comm _ _)

end AttainmentCarpet
