module

public import AttainmentCarpet.Voltage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Signed conjugate powers

The inverse-current identity, tile area and positivity of the divided
difference, from Sections 2 and 6.
-/

public section

namespace AttainmentCarpet

theorem signedPower_pos {p x : ℝ} (hx : 0 < x) : 0 < signedPower p x := by
  rw [signedPower_of_pos p hx]
  exact Real.rpow_pos_of_pos hx _

theorem signedPower_neg_of_neg {p x : ℝ} (hx : x < 0) : signedPower p x < 0 := by
  have h := signedPower_pos (p := p) (neg_pos.mpr hx)
  rw [signedPower_neg] at h
  exact neg_pos.mp h

theorem strictMono_signedPower {p : ℝ} (hp : 1 < p) : StrictMono (signedPower p) := by
  intro x y hxy
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · have hy := hx.trans hxy
    rw [signedPower_of_pos p hx, signedPower_of_pos p hy]
    exact Real.rpow_lt_rpow hx.le hxy (sub_pos.mpr hp)
  · rw [signedPower_zero]
    exact signedPower_pos hxy
  · rcases lt_trichotomy 0 y with hy | rfl | hy
    · exact (signedPower_neg_of_neg hx).trans (signedPower_pos hy)
    · rw [signedPower_zero]
      exact signedPower_neg_of_neg hx
    · have hlt : signedPower p (-y) < signedPower p (-x) := by
        rw [signedPower_of_pos p (neg_pos.mpr hy), signedPower_of_pos p (neg_pos.mpr hx)]
        exact Real.rpow_lt_rpow (neg_nonneg.mpr hy.le) (neg_lt_neg hxy) (sub_pos.mpr hp)
      simp only [signedPower_neg, neg_lt_neg_iff] at hlt
      exact hlt

private theorem conjugate_exponents {p : ℝ} (hp : 1 < p) :
    (p - 1) * (p / (p - 1) - 1) = 1 := by
  have h : p - 1 ≠ 0 := (sub_pos.mpr hp).ne'
  field_simp [h]
  ring

/-- Inverting the current recovers the oriented voltage increment. -/
theorem signedPower_conjugate {p : ℝ} (hp : 1 < p) (x : ℝ) :
    signedPower (p / (p - 1)) (signedPower p x) = x := by
  have aux (t : ℝ) (ht : 0 < t) :
      signedPower (p / (p - 1)) (signedPower p t) = t := by
    rw [signedPower_of_pos _ (signedPower_pos ht), signedPower_of_pos _ ht,
      ← Real.rpow_mul ht.le, conjugate_exponents hp, Real.rpow_one]
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · exact aux x hx
  · simp
  · have h := aux (-x) (neg_pos.mpr hx)
    simpa only [signedPower_neg, neg_inj] using h

/-- The tile with a voltage increment as width and a stream increment as
height has area equal to the edge energy. This includes flat edges. -/
theorem tile_area {p : ℝ} (hp : 0 < p) (x : ℝ) :
    |x| * |signedPower p x| = |x| ^ p := by
  have h : signedPower p x * x = |x| ^ p := signedPower_mul_self hp x
  rw [mul_comm, ← abs_mul, h, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]

/-- For a signed power of exponent greater than one the secant coefficient
is positive whenever the two arguments differ. -/
theorem signedPower_secant_pos {p x y : ℝ} (hp : 1 < p) (hxy : x ≠ y) :
    0 < (signedPower p x - signedPower p y) / (x - y) := by
  rcases lt_or_gt_of_ne hxy with h | h
  · exact div_pos_of_neg_of_neg (sub_neg.mpr (strictMono_signedPower hp h)) (sub_neg.mpr h)
  · exact div_pos (sub_pos.mpr (strictMono_signedPower hp h)) (sub_pos.mpr h)

private theorem signedPower_secant_lower_positive {p x y : ℝ} (hp : 2 < p)
    (hx : 0 ≤ x) (hxy : y < x) (habs : |y| ≤ x) :
    x ^ (p - 2) / 2 ≤ (signedPower p x - signedPower p y) / (x - y) := by
  have hxpow : 0 ≤ x ^ (p - 2) := Real.rpow_nonneg hx _
  apply (le_div_iff₀ (sub_pos.mpr hxy)).mpr
  rw [signedPower, abs_of_nonneg hx]
  by_cases hy : 0 ≤ y
  · have h := mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (abs_nonneg y) habs (sub_nonneg.mpr hp.le)) hy
    rw [signedPower]
    have hdiff := mul_nonneg hxpow (sub_pos.mpr hxy).le
    linarith only [h, hdiff]
  · have hj : signedPower p y ≤ 0 := (signedPower_neg_of_neg (lt_of_not_ge hy)).le
    have h := mul_le_mul_of_nonneg_left (le_trans (neg_le_abs y) habs) hxpow
    linarith only [h, hj]

private theorem signedPower_secant_swap (p x y : ℝ) :
    (signedPower p y - signedPower p x) / (y - x) =
      (signedPower p x - signedPower p y) / (x - y) := by
  rw [← neg_sub x y, ← neg_sub (signedPower p x) (signedPower p y), neg_div_neg_eq]

private theorem signedPower_secant_neg (p x y : ℝ) :
    (signedPower p (-x) - signedPower p (-y)) / (-x - -y) =
      (signedPower p x - signedPower p y) / (x - y) := by
  rw [signedPower_neg, signedPower_neg]
  rw [show -signedPower p x - -signedPower p y = -(signedPower p x - signedPower p y) by ring,
    show -x - -y = -(x - y) by ring, neg_div_neg_eq]

/-- Lower bound for the secant coefficient in the logarithmic energy estimate,
including arguments of opposite sign. -/
theorem signedPower_secant_lower {p x y : ℝ} (hp : 2 < p) (hxy : x ≠ y) :
    (max |x| |y|) ^ (p - 2) / 2 ≤ (signedPower p x - signedPower p y) / (x - y) := by
  have aux {a b : ℝ} (hab : a ≠ b) (habs : |b| ≤ |a|) :
      |a| ^ (p - 2) / 2 ≤ (signedPower p a - signedPower p b) / (a - b) := by
    by_cases ha : 0 ≤ a
    · rw [abs_of_nonneg ha] at habs ⊢
      exact signedPower_secant_lower_positive hp ha
        (lt_of_le_of_ne ((le_abs_self b).trans habs) hab.symm) habs
    · rw [abs_of_nonpos (le_of_not_ge ha)] at habs ⊢
      rw [← signedPower_secant_neg]
      have h := (le_abs_self (-b)).trans (by simpa only [abs_neg] using habs)
      exact signedPower_secant_lower_positive hp (by linarith only [lt_of_not_ge ha])
        (lt_of_le_of_ne h (neg_injective.ne hab.symm)) (by simpa only [abs_neg] using habs)
  rcases le_total |y| |x| with h | h
  · rw [max_eq_left h]
    exact aux hxy h
  · rw [max_eq_right h, ← signedPower_secant_swap]
    exact aux hxy.symm h

end AttainmentCarpet
