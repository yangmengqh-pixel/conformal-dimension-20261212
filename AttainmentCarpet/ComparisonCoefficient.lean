module

public import AttainmentCarpet.ConjugatePower
public import AttainmentCarpet.SubcellStream
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Coefficients for comparing two conjugate streams

The secant coefficient controls the voltage difference. Its power
of order q / (q - 2) is bounded by the two stream energies.
-/

public section

open Set

namespace AttainmentCarpet

/-- The derivative value on the diagonal and the secant off the diagonal. -/
@[expose] noncomputable def comparisonCoefficient (q x y : ℝ) : ℝ :=
  if x = y then (q-1) * |x| ^ (q-2) else (signedPower q x - signedPower q y) / (x-y)

theorem comparisonCoefficient_mul (q x y : ℝ) :
    comparisonCoefficient q x y * (x-y) = signedPower q x - signedPower q y := by
  by_cases h : x = y
  · simp [h]
  · rw [comparisonCoefficient,ite_eq_right h,div_mul_cancel₀ _ (sub_ne_zero.mpr h)]

theorem comparisonCoefficient_nonneg {q : ℝ} (hq : 2 < q) (x y : ℝ) :
    0 ≤ comparisonCoefficient q x y := by
  by_cases h : x = y
  · rw [comparisonCoefficient,ite_eq_left h]
    exact mul_nonneg (by linarith only [hq]) (Real.rpow_nonneg (abs_nonneg x) _)
  · rw [comparisonCoefficient,ite_eq_right h]
    exact (signedPower_secant_pos (by linarith only [hq]) h).le

theorem comparisonCoefficient_lower {q : ℝ} (hq : 2 < q) (x y : ℝ) :
    (max |x| |y|) ^ (q-2) / 2 ≤ comparisonCoefficient q x y := by
  by_cases h : x = y
  · subst y
    rw [comparisonCoefficient,ite_eq_left rfl,max_self,div_eq_inv_mul]
    have hn := Real.rpow_nonneg (abs_nonneg x) (q-2)
    have h := mul_le_mul_of_nonneg_right (show (1 : ℝ)/2 ≤ q-1 by linarith only [hq]) hn
    simpa only [one_div] using h
  · rw [comparisonCoefficient,ite_eq_right h]
    exact signedPower_secant_lower hq h

private theorem signedPower_eq_rpow_of_nonneg (q : ℝ) (hq : 1 < q) {x : ℝ} (hx : 0 ≤ x) :
    signedPower q x = x ^ (q-1) := by
  rcases hx.eq_or_lt with rfl | hx
  · rw [signedPower_zero,Real.zero_rpow (sub_pos.mpr hq).ne']
  · exact signedPower_of_pos q hx

private theorem signedPower_secant_upper_aux {q x y : ℝ} (hq : 2 < q) (hyx : y < x) :
    (signedPower q x - signedPower q y) / (x-y) ≤ (q-1) * (max |x| |y|) ^ (q-2) := by
  have hq₁ : 1 < q := by linarith only [hq]
  have hq₀ : 0 ≤ q-1 := sub_nonneg.mpr hq₁.le
  have hq₂ : 0 ≤ q-2 := sub_nonneg.mpr hq.le
  by_cases hy : 0 ≤ y
  · have hx := hy.trans hyx.le
    rw [abs_of_nonneg hx,abs_of_nonneg hy,max_eq_left hyx.le,
      signedPower_eq_rpow_of_nonneg q hq₁ hx,signedPower_eq_rpow_of_nonneg q hq₁ hy]
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (q-1))
      (fun t ↦ (q-1) * t ^ (q-1-1)) hyx (Real.continuous_rpow_const hq₀).continuousOn
      (fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl (hy.trans_lt hs.1).ne'))
    rw [← he,show q-1-1 = q-2 by ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hy.trans hc.1.le) hc.2.le hq₂) hq₀
  by_cases hx : x ≤ 0
  · have hy' := hx.trans' hyx.le
    have hx' : 0 ≤ -x := neg_nonneg.mpr hx
    have hy'' : 0 ≤ -y := neg_nonneg.mpr hy'
    have hlt : -x < -y := neg_lt_neg hyx
    have he (z : ℝ) (hz : 0 ≤ -z) : signedPower q z = -((-z) ^ (q-1)) := by
      rw [← signedPower_eq_rpow_of_nonneg q hq₁ hz,signedPower_neg,neg_neg]
    rw [he x hx',he y hy'',abs_of_nonpos hx,abs_of_nonpos hy',max_eq_right hlt.le,
      show -((-x) ^ (q-1)) - -((-y) ^ (q-1)) = (-y) ^ (q-1) - (-x) ^ (q-1) by ring,
      show x-y = -y- -x by ring]
    obtain ⟨c,hc,he⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ ↦ t ^ (q-1))
      (fun t ↦ (q-1) * t ^ (q-1-1)) hlt (Real.continuous_rpow_const hq₀).continuousOn
      (fun s hs ↦ Real.hasDerivAt_rpow_const (Or.inl (hx'.trans_lt hs.1).ne'))
    rw [← he,show q-1-1 = q-2 by ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hx'.trans hc.1.le) hc.2.le hq₂) hq₀
  let M := (max |x| |y|) ^ (q-2)
  have hx₀ : 0 ≤ x := (lt_of_not_ge hx).le
  have hy₀ : y ≤ 0 := (lt_of_not_ge hy).le
  have hxM : x ^ (q-2) ≤ M :=
    Real.rpow_le_rpow hx₀ ((le_abs_self x).trans (le_max_left _ _)) hq₂
  have hyM : (-y) ^ (q-2) ≤ M :=
    Real.rpow_le_rpow (neg_nonneg.mpr hy₀) ((neg_le_abs y).trans (le_max_right _ _)) hq₂
  have h₀ := mul_le_mul_of_nonneg_right hxM hx₀
  have h₁ := mul_le_mul_of_nonneg_right hyM (neg_nonneg.mpr hy₀)
  have hM : 0 ≤ M := Real.rpow_nonneg ((abs_nonneg x).trans (le_max_left _ _)) _
  calc
    _ ≤ M := by
      apply (div_le_iff₀ (sub_pos.mpr hyx)).mpr
      rw [signedPower,abs_of_nonneg hx₀,signedPower,abs_of_nonpos hy₀]
      linarith only [h₀,h₁]
    _ ≤ _ := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (show 1 ≤ q-1 by linarith only [hq]) hM

theorem comparisonCoefficient_upper {q : ℝ} (hq : 2 < q) (x y : ℝ) :
    comparisonCoefficient q x y ≤ (q-1) * (max |x| |y|) ^ (q-2) := by
  rcases lt_trichotomy y x with h | rfl | h
  · rw [comparisonCoefficient,ite_eq_right h.ne']
    exact signedPower_secant_upper_aux hq h
  · simp [comparisonCoefficient]
  · rw [comparisonCoefficient,ite_eq_right h.ne,← neg_sub y x,
      ← neg_sub (signedPower q y) (signedPower q x),neg_div_neg_eq,max_comm]
    exact signedPower_secant_upper_aux hq h

theorem comparisonCoefficient_rpow_le {q : ℝ} (hq : 2 < q) (x y : ℝ) :
    comparisonCoefficient q x y ^ (q/(q-2)) ≤
      (q-1) ^ (q/(q-2)) * (|x| ^ q + |y| ^ q) := by
  let M := max |x| |y|
  have hM : 0 ≤ M := (abs_nonneg x).trans (le_max_left _ _)
  have hq' : 0 < q := by linarith only [hq]
  have hq₁ : 0 ≤ q-1 := by linarith only [hq]
  have hq₂ : 0 < q-2 := sub_pos.mpr hq
  calc
    _ ≤ ((q-1) * M ^ (q-2)) ^ (q/(q-2)) :=
      Real.rpow_le_rpow (comparisonCoefficient_nonneg hq x y) (comparisonCoefficient_upper hq x y)
        (div_nonneg hq'.le hq₂.le)
    _ = (q-1) ^ (q/(q-2)) * M ^ q := by
      rw [Real.mul_rpow hq₁ (Real.rpow_nonneg hM _),← Real.rpow_mul hM]
      congr 2
      rw [← mul_div_assoc,mul_comm (q-2),mul_div_cancel_right₀ _ hq₂.ne']
    _ ≤ _ := by
      gcongr
      dsimp only [M]
      rcases le_total |x| |y| with h | h
      · rw [max_eq_right h]
        exact le_add_of_nonneg_left (Real.rpow_nonneg (abs_nonneg x) _)
      · rw [max_eq_left h]
        exact le_add_of_nonneg_right (Real.rpow_nonneg (abs_nonneg y) _)

theorem signedPower_mul_pos (q x : ℝ) {a : ℝ} (ha : 0 < a) :
    signedPower q (a*x) = a ^ (q-1) * signedPower q x := by
  have h := signedPower_div_pos q (a*x) ha
  rw [mul_comm a x,mul_div_cancel_right₀ _ ha.ne'] at h
  rw [mul_comm a x,mul_comm (a ^ (q-1))]
  exact ((eq_div_iff (Real.rpow_pos_of_pos ha _).ne').mp h).symm

theorem comparisonCoefficient_conjugate {p a b : ℝ} (hp : 1 < p) (ha : 0 < a) (hb : 0 < b)
    (u v : ℝ) :
    let q := p/(p-1)
    let x := a * signedPower p u
    let y := b * signedPower p v
    comparisonCoefficient q x y * (x-y) = a ^ (q-1) * u - b ^ (q-1) * v := by
  dsimp only
  rw [comparisonCoefficient_mul,signedPower_mul_pos _ _ ha,signedPower_mul_pos _ _ hb,
    signedPower_conjugate hp,signedPower_conjugate hp]

end AttainmentCarpet
