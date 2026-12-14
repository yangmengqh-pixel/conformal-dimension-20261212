module

public import AttainmentCarpet.ComparisonCoefficient
public import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import AttainmentCarpet.UnitFlows

/-!
# Integrated energy of vertical columns

Each tile contributes on the interval between its two voltage labels.
After integration the conjugate power cancels the reciprocal stream
length, leaving the coefficient in the logarithmic test.
-/

public section

open Set Filter MeasureTheory
open scoped BigOperators ENNReal

namespace AttainmentCarpet

@[expose] noncomputable def columnEnergy {E : Type*} (P : Finset E)
    (u v X Y R : E → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ∑ e ∈ P, (Ioo (min (u e) (v e)) (max (u e) (v e))).indicator
    (fun _ ↦ ENNReal.ofReal ((X e-Y e)^2/(X e*Y e*|R e|))) t

theorem measurable_columnEnergy {E : Type*} (P : Finset E) (u v X Y R : E → ℝ) :
    Measurable (columnEnergy P u v X Y R) := by
  unfold columnEnergy
  exact Finset.measurable_sum P fun _ _ ↦ measurable_const.indicator measurableSet_Ioo

theorem lintegral_columnEnergy_le {E : Type*} (P : Finset E)
    (u v X Y R T : E → ℝ) {q a : ℝ} (hq : 2 < q) (ha : 0 < a)
    (hX : ∀ e ∈ P, 0 < X e) (hY : ∀ e ∈ P, 0 < Y e)
    (hconj : ∀ e ∈ P, v e-u e = signedPower q (R e)) :
    (∫⁻ t, columnEnergy P u v X Y R t) ≤ ENNReal.ofReal
      ((2/a^(q-2)) * ∑ e ∈ P, comparisonCoefficient q (a*R e) (T e) *
        ((X e-Y e)^2/(X e*Y e))) := by
  have hq₁ : 1 < q := by linarith only [hq]
  have hq₂ : 0 ≤ q-2 := by linarith only [hq]
  have ha₁ : 0 < a^(q-2) := Real.rpow_pos_of_pos ha _
  let A (e : E) := comparisonCoefficient q (a*R e) (T e)
  let B (e : E) := (X e-Y e)^2/(X e*Y e)
  have hA (e : E) : 0 ≤ A e := comparisonCoefficient_nonneg hq _ _
  have hB (e : E) (he : e ∈ P) : 0 ≤ B e :=
    div_nonneg (sq_nonneg _) (mul_pos (hX e he) (hY e he)).le
  change _ ≤ ENNReal.ofReal ((2/a^(q-2)) * ∑ e ∈ P, A e * B e)
  rw [Finset.mul_sum,ENNReal.ofReal_sum_of_nonneg
    (fun e he ↦ mul_nonneg (div_nonneg zero_le_two ha₁.le) (mul_nonneg (hA e) (hB e he)))]
  unfold columnEnergy
  rw [lintegral_finsetSum P (fun _ _ ↦ measurable_const.indicator measurableSet_Ioo)]
  refine Finset.sum_le_sum fun e he ↦ ?_
  have hXe := hX e he
  have hYe := hY e he
  rw [lintegral_indicator_const measurableSet_Ioo,Real.volume_Ioo]
  have hwidth : max (u e) (v e)-min (u e) (v e) = |v e-u e| := by
    rcases le_total (u e) (v e) with h | h
    · rw [max_eq_right h,min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h,min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  rw [hwidth,hconj e he,abs_signedPower_eq_rpow_abs hq₁,
    ← ENNReal.ofReal_mul (div_nonneg (sq_nonneg _) (by positivity))]
  apply ENNReal.ofReal_le_ofReal
  by_cases hR : R e = 0
  · rw [hR,abs_zero,mul_zero,div_zero,zero_mul]
    exact mul_nonneg (div_nonneg zero_le_two ha₁.le) (mul_nonneg (hA e) (hB e he))
  have hr : 0 < |R e| := abs_pos.mpr hR
  have hpow : |R e|^(q-1) = |R e|^(q-2)*|R e| := by
    calc
      _ = |R e|^((q-2)+1) := by congr 1; ring
      _ = _ := by rw [Real.rpow_add hr,Real.rpow_one]
  have hbound : |R e|^(q-2) ≤ (2/a^(q-2))*A e := by
    have h := comparisonCoefficient_lower hq (a*R e) (T e)
    have h' := Real.rpow_le_rpow (abs_nonneg (a*R e)) (le_max_left _ |T e|) hq₂
    rw [show |a * R e| = a * |R e| by rw [abs_mul,abs_of_pos ha]] at h h'
    rw [Real.mul_rpow ha.le (abs_nonneg _)] at h'
    calc
      _ ≤ (2*A e)/a^(q-2) := (le_div_iff₀ ha₁).mpr (by
        change _ ≤ 2*comparisonCoefficient q _ _
        rw [mul_comm]
        linarith only [h,h'])
      _ = _ := by ring
  calc
    _ = |R e|^(q-2)*B e := by
      rw [hpow]
      dsimp only [B]
      field_simp [hr.ne',(hX e he).ne',(hY e he).ne']
    _ ≤ _ := (mul_le_mul_of_nonneg_right hbound (hB e he)).trans_eq (by ring)

theorem ae_iSup_liminf_lt_top_of_eventual_column_bound {Z : Type*}
    [MeasurableSpace Z] (μ : Measure Z) (f : ℕ → ℕ → Z → ℝ≥0∞) {C : ℝ≥0∞}
    (hC : C < ∞) (hf : ∀ m j, Measurable (f m j))
    (hmono : ∀ m n, m ≤ n → ∀ᶠ j in atTop, ∀ z, f m j z ≤ f n j z)
    (hbound : ∀ m, liminf (fun j ↦ ∫⁻ z, f m j z ∂μ) atTop ≤ C) :
    ∀ᵐ z ∂μ, (⨆ m : ℕ, liminf (fun j ↦ f m j z) atTop) < ∞ := by
  let g (m : ℕ) (z : Z) := liminf (fun j ↦ f m j z) atTop
  have hg (m : ℕ) : Measurable (g m) := by
    simp only [g,liminf_eq_iSup_iInf_of_nat]
    exact Measurable.iSup fun n ↦ Measurable.iInf fun j ↦ Measurable.iInf fun _ : n ≤ j ↦ hf m j
  have hgmono : Monotone g := by
    intro m n hmn z
    exact liminf_le_liminf ((hmono m n hmn).mono fun _ h ↦ h z)
  apply ae_lt_top (Measurable.iSup hg)
  apply ne_of_lt
  change (∫⁻ z, ⨆ m, g m z ∂μ) < ∞
  rw [lintegral_iSup hg hgmono]
  exact (iSup_le (fun m ↦ (lintegral_liminf_le (hf m)).trans (hbound m))).trans_lt hC

end AttainmentCarpet
