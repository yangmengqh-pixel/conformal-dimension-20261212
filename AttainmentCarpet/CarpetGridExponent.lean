module

public import AttainmentCarpet.UniformGridMeasure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The carpet grid scale and its regularity exponent
-/

public section

namespace AttainmentCarpet

/-- The regularity exponent of the original Euclidean carpet. -/
@[expose] noncomputable def gridExponent : ℝ := Real.log 8 / Real.log 3

theorem gridExponent_pos : 0 < gridExponent :=
  div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))

theorem gridExponent_lt_two : gridExponent < 2 := by
  have hl := Real.log_lt_log (by norm_num : (0 : ℝ) < 8) (by norm_num : (8 : ℝ) < 3 ^ (2 : ℕ))
  rw [Real.log_pow] at hl
  exact (div_lt_iff₀ (Real.log_pos (by norm_num))).mpr (by simpa using hl)

theorem three_rpow_gridExponent : (3 : ℝ) ^ gridExponent = 8 := by
  rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 3), gridExponent,
    mul_comm,
    div_mul_cancel₀ _ (Real.log_pos (by norm_num : (1 : ℝ) < 3)).ne',
    Real.exp_log (by norm_num : (0 : ℝ) < 8)]

theorem gridCellWeight_eq_gridSide_rpow (n : ℕ) :
    gridCellWeight n = (((3 : ℝ) ^ n)⁻¹) ^ gridExponent := by
  rw [Real.inv_rpow (by positivity), gridCellWeight]
  congr 1
  calc
    (8 : ℝ) ^ n = ((3 : ℝ) ^ gridExponent) ^ n := by rw [three_rpow_gridExponent]
    _ = (3 : ℝ) ^ (gridExponent * (n : ℝ)) := by
      rw [← Real.rpow_natCast ((3 : ℝ) ^ gridExponent) n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
    _ = ((3 : ℝ) ^ n) ^ gridExponent := by
      rw [mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast]

theorem exists_triadic_level_bracketing_radius {r : ℝ} (hr : 0 < r) (hr₁ : r ≤ 1) :
    ∃ k : ℕ, r ≤ ((3 : ℝ) ^ k)⁻¹ ∧ ((3 : ℝ) ^ k)⁻¹ < 3 * r := by
  have hex : ∃ n : ℕ, ((3 : ℝ) ^ n)⁻¹ < r := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt r⁻¹ (by norm_num : (1 : ℝ) < 3)
    exact ⟨n, (inv_lt_comm₀ (by positivity) hr).mpr hn⟩
  let n := Nat.find hex
  have hn := Nat.find_spec hex
  have hn₀ : n ≠ 0 := by
    intro he
    change ((3 : ℝ) ^ n)⁻¹ < r at hn
    rw [he, pow_zero, inv_one] at hn
    exact hn.not_ge hr₁
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn₀
  have hl : r ≤ ((3 : ℝ) ^ k)⁻¹ := by
    by_contra! h
    have hmin := Nat.find_min' hex h
    change n ≤ k at hmin
    omega
  change ((3 : ℝ) ^ n)⁻¹ < r at hn
  have hscale : ((3 : ℝ) ^ (k + 1))⁻¹ = ((3 : ℝ) ^ k)⁻¹ / 3 := by
    rw [pow_succ, mul_inv_rev, div_eq_mul_inv, mul_comm]
  rw [hk, hscale] at hn
  exact ⟨k, hl, by linarith⟩

end AttainmentCarpet
