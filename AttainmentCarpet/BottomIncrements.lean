module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Signed bottom increments and logarithmic comparison

The scalar steps for the nested thirds in Section 7 and for propagation of
zeros along vertical segments in Section 6.
-/

public section

namespace AttainmentCarpet

/-- Increments telescope under subdivision into thirds. The multiplier can
reverse the sign when the bottom voltage is decreasing. -/
theorem oriented_increment_thirds (f : ℝ → ℝ) (ι l a b r : ℝ) :
    ι * (f r - f l) =
      ι * (f a - f l) + ι * (f b - f a) + ι * (f r - f b) := by
  ring

/-- One of the three increments retains the signed lower bound of the parent. -/
theorem le_three_of_sum_le (m a₁ a₂ a₃ b₁ b₂ b₃ : ℝ)
    (h : m * (b₁ + b₂ + b₃) ≤ a₁ + a₂ + a₃) :
    m * b₁ ≤ a₁ ∨ m * b₂ ≤ a₂ ∨ m * b₃ ≤ a₃ := by
  by_cases h₁ : m * b₁ ≤ a₁
  · exact Or.inl h₁
  by_cases h₂ : m * b₂ ≤ a₂
  · exact Or.inr (Or.inl h₂)
  right
  right
  rw [mul_add, mul_add] at h
  linarith only [h, lt_of_not_ge h₁, lt_of_not_ge h₂]

/-- The ratio of two increments on a parent dominates the ratio on some
child when every denominator is positive. -/
theorem exists_child_ratio_le_parent (a₁ a₂ a₃ b₁ b₂ b₃ : ℝ)
    (hb₁ : 0 < b₁) (hb₂ : 0 < b₂) (hb₃ : 0 < b₃) :
    let m := (a₁ + a₂ + a₃) / (b₁ + b₂ + b₃)
    a₁ / b₁ ≤ m ∨ a₂ / b₂ ≤ m ∨ a₃ / b₃ ≤ m := by
  let m := (a₁ + a₂ + a₃) / (b₁ + b₂ + b₃)
  change a₁ / b₁ ≤ m ∨ a₂ / b₂ ≤ m ∨ a₃ / b₃ ≤ m
  have hb : 0 < b₁ + b₂ + b₃ := add_pos (add_pos hb₁ hb₂) hb₃
  have heq : m * (b₁ + b₂ + b₃) = a₁ + a₂ + a₃ := div_mul_cancel₀ _ hb.ne'
  by_cases h₁ : a₁ / b₁ ≤ m
  · exact Or.inl h₁
  by_cases h₂ : a₂ / b₂ ≤ m
  · exact Or.inr (Or.inl h₂)
  right
  right
  apply (div_le_iff₀ hb₃).mpr
  have h₁' := (lt_div_iff₀ hb₁).mp (lt_of_not_ge h₁)
  have h₂' := (lt_div_iff₀ hb₂).mp (lt_of_not_ge h₂)
  rw [mul_add, mul_add] at heq
  linarith only [heq, h₁', h₂']

/-- A uniform bound on the logarithm of `(v + ε) / ε` at all positive
regularizations forces a nonnegative `v` to vanish. -/
theorem eq_zero_of_log_shift_bound {v : ℝ} (hv : 0 ≤ v) (C : ℝ)
    (h : ∀ ε > 0, Real.log ((v + ε) / ε) ≤ C) : v = 0 := by
  by_contra hne
  have hv' : 0 < v := lt_of_le_of_ne hv (Ne.symm hne)
  let ε := v / (Real.exp C + 1)
  have hd : 0 < Real.exp C + 1 := add_pos (Real.exp_pos _) zero_lt_one
  have hε : 0 < ε := div_pos hv' hd
  have hratio : 0 < (v + ε) / ε := div_pos (add_pos hv' hε) hε
  have hle := Real.exp_le_exp.mpr (h ε hε)
  rw [Real.exp_log hratio] at hle
  have hle' := (div_le_iff₀ hε).mp hle
  have heq : ε * (Real.exp C + 1) = v := div_mul_cancel₀ _ hd.ne'
  rw [mul_add, mul_one, mul_comm ε (Real.exp C)] at heq
  linarith only [hle', heq, hε]

end AttainmentCarpet
