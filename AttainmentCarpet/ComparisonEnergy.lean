module

public import AttainmentCarpet.ComparisonCoefficient
public import AttainmentCarpet.DiscreteComparison
import Mathlib.Analysis.MeanInequalities

/-!
# Energy estimates for the finite comparison tests

The square of each cutoff increment pairs with the secant coefficient
by Hölder. The equality test then controls the voltage energy on the
plateau of an interior cutoff.
-/

public section

open scoped BigOperators

namespace AttainmentCarpet

theorem comparisonCoefficient_rpow_sum_le {E : Type*} (P : Finset E) (x y : E → ℝ)
    {q : ℝ} (hq : 2 < q) :
    (∑ e ∈ P, comparisonCoefficient q (x e) (y e) ^ (q/(q-2))) ≤
      (q-1)^(q/(q-2))*((∑ e ∈ P, |x e|^q) + ∑ e ∈ P, |y e|^q) := by
  rw [← Finset.sum_add_distrib,Finset.mul_sum]
  exact Finset.sum_le_sum fun e _ ↦ comparisonCoefficient_rpow_le hq (x e) (y e)

theorem cutoff_weighted_quadratic_le {E : Type*} (P : Finset E) (A D : E → ℝ)
    {q : ℝ} (hq : 2 < q) (hA : ∀ e ∈ P, 0 ≤ A e) :
    (∑ e ∈ P, A e*(D e)^2) ≤
      (∑ e ∈ P, A e^(q/(q-2)))^(1/(q/(q-2))) *
        (∑ e ∈ P, |D e|^q)^(1/(q/2)) := by
  have hq₀ : 0 < q := by linarith only [hq]
  have h₀ : 0 < (q-2)/q := div_pos (sub_pos.mpr hq) hq₀
  have h₁ : 0 < 2/q := by positivity
  have he : (q-2)/q+2/q=1 := by field_simp [hq₀.ne']; ring
  have hh : (q/(q-2)).HolderConjugate (q/2) := by
    simpa only [inv_div] using Real.HolderConjugate.inv_inv h₀ h₁ he
  have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := P) (f := A) (g := fun e ↦ D e ^ (2:ℕ))
    hh hA (fun e _ ↦ sq_nonneg (D e))
  convert h using 2
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [← sq_abs,← Real.rpow_natCast |D e| 2,← Real.rpow_mul (abs_nonneg _)]
  congr 1
  ring

theorem equality_test_plateau_energy_le {E : Type*} (P : Finset E) (A X Y r s : E → ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ e ∈ P, 0 ≤ A e)
    (hX : ∀ e ∈ P, |X e| ≤ M) (hY : ∀ e ∈ P, |Y e| ≤ M)
    (hgreen : ∑ e ∈ P, A e * ((X e-Y e) * ((r e)^2*X e-(s e)^2*Y e)) = 0) :
    (∑ e ∈ P.filter (fun e ↦ r e = 1 ∧ s e = 1), A e*(X e-Y e)^2) ≤
      M^2 * ∑ e ∈ P, A e*(r e-s e)^2 := by
  classical
  let F (e : E) := A e*(r e*X e-s e*Y e)^2
  have hF (e : E) (he : e ∈ P) : 0 ≤ F e := mul_nonneg (hA e he) (sq_nonneg _)
  have hsum : ∑ e ∈ P, F e = ∑ e ∈ P, A e*(X e*Y e*(r e-s e)^2) := by
    have he (e : E) :
        A e * ((X e-Y e) * ((r e)^2*X e-(s e)^2*Y e)) =
          F e - A e*(X e*Y e*(r e-s e)^2) := by
      rw [equality_test_identity,mul_sub]
    simp_rw [he,Finset.sum_sub_distrib,sub_eq_zero] at hgreen
    exact hgreen
  calc
    _ = ∑ e ∈ P.filter (fun e ↦ r e = 1 ∧ s e = 1), F e := by
      apply Finset.sum_congr rfl
      intro e he
      obtain ⟨_,hr,hs⟩ := Finset.mem_filter.mp he
      simp [F,hr,hs]
    _ ≤ ∑ e ∈ P, F e := Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset _ _) (fun e he _ ↦ hF e he)
    _ = _ := hsum
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro e he
      have h : X e*Y e ≤ M^2 := (le_abs_self (X e*Y e)).trans (by
        rw [abs_mul,pow_two]
        exact mul_le_mul (hX e he) (hY e he) (abs_nonneg _) hM)
      calc
        _ ≤ A e*(M^2*(r e-s e)^2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h (sq_nonneg _)) (hA e he)
        _ = _ := by ring

theorem comparison_voltageEnergy_le {E : Type*} (P : Finset E) (A D : E → ℝ) {p : ℝ}
    (hp : 0 < p) (hp₂ : p < 2) (hA : ∀ e ∈ P, 0 ≤ A e) :
    (∑ e ∈ P, |A e*D e|^p) ≤
      (∑ e ∈ P, A e*D e^2)^(p/2) * (∑ e ∈ P, A e^(p/(2-p)))^(1-p/2) := by
  have ha : 0 < p/2 := by positivity
  have hb : 0 < 1-p/2 := by linarith only [hp₂]
  have hconj := Real.HolderConjugate.inv_inv ha hb (show p/2+(1-p/2)=1 by ring)
  let F (e : E) := (A e*D e^2)^(p/2)
  let G (e : E) := A e^(p/2)
  have hf (e : E) (he : e ∈ P) : 0 ≤ F e := Real.rpow_nonneg (mul_nonneg (hA e he) (sq_nonneg _)) _
  have hg (e : E) (he : e ∈ P) : 0 ≤ G e := Real.rpow_nonneg (hA e he) _
  have he₀ : (p/2)*(p/2)⁻¹ = 1 := mul_inv_cancel₀ ha.ne'
  have he₁ : (p/2)*(1-p/2)⁻¹ = p/(2-p) := by
    have hne : 2-p ≠ 0 := (sub_pos.mpr hp₂).ne'
    field_simp [hb.ne',hne]
  calc
    _ = ∑ e ∈ P, F e*G e := by
      apply Finset.sum_congr rfl
      intro e he
      dsimp only [F,G]
      rw [abs_mul,abs_of_nonneg (hA e he),Real.mul_rpow (hA e he) (abs_nonneg _),
        Real.mul_rpow (hA e he) (sq_nonneg _),← sq_abs,← Real.rpow_natCast |D e| 2,
        ← Real.rpow_mul (abs_nonneg _)]
      norm_num
      rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),mul_right_comm,
        ← Real.rpow_add' (hA e he) (show p/2+p/2 ≠ 0 by linarith only [hp])]
      rw [show p/2+p/2=p by ring]
    _ ≤ _ := by
      have h := Real.inner_le_Lp_mul_Lq_of_nonneg (s := P) hconj hf hg
      simp only [one_div,inv_inv] at h
      convert h using 2 <;> congr 1
      · exact Finset.sum_congr rfl fun e he ↦ by
          dsimp only [F]
          rw [← Real.rpow_mul (mul_nonneg (hA e he) (sq_nonneg _)),he₀,Real.rpow_one]
      · exact Finset.sum_congr rfl fun e he ↦ by
          dsimp only [G]
          rw [← Real.rpow_mul (hA e he),he₁]

end AttainmentCarpet
