module

public import AttainmentCarpet.EnergyPairing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Testing the equilibrium equation with a truncated voltage

The truncation contribution has the same sign as the original current.
The cutoff contribution bounds the energy in the voltage slab.
-/

public section

open scoped BigOperators

namespace AttainmentCarpet

theorem edgeEnergyOn_le_slab_cutoff {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h ψ : Vertex n → ℝ} (hh : HasElectrodeValues h)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    (hψ : ∀ a, 0 ≤ ψ a)
    (hψ₀ : ∀ a : Vertex n, a.val.1.val = 0 → ψ a = 0)
    (hψ₁ : ∀ a : Vertex n, a.val.1.val + 1 = 3 ^ n → ψ a = 0)
    {r z : ℝ} (hr : 0 ≤ r) {s t : Finset (Vertex n × Vertex n)}
    (hs : s ⊆ edges n) (ht : t ⊆ edges n)
    (hsupport : ∀ e ∈ edges n \ s, ψ e.2 = ψ e.1)
    (hslab : ∀ e ∈ t, ψ e.1 = 1 ∧ ψ e.2 = 1 ∧ |h e.1 - z| ≤ r ∧ |h e.2 - z| ≤ r) :
    edgeEnergyOn p h t ≤
      r * (edgeEnergyOn p ψ s ^ (1 / p) * edgeEnergyOn p h s ^ (1 / (p / (p - 1)))) := by
  let T (u : ℝ) := min (max (u - z) (-r)) r
  have hmono : Monotone T := by
    intro x y hxy
    exact min_le_min_right _ (max_le_max (sub_le_sub_right hxy _) le_rfl)
  have hT (u : ℝ) : |T u| ≤ r :=
    abs_le.mpr ⟨le_min (le_max_right _ _) (by linarith), min_le_right _ _⟩
  have hT_eq {u : ℝ} (hu : |u - z| ≤ r) : T u = u - z := by
    obtain ⟨hl, hh⟩ := abs_le.mp hu
    simp only [T, max_eq_left hl, min_eq_left hh]
  let J (e : Vertex n × Vertex n) := signedPower p (h e.2 - h e.1)
  let P (e : Vertex n × Vertex n) := J e * ((ψ e.1 + ψ e.2) / 2) * (T (h e.2) - T (h e.1))
  let R (e : Vertex n × Vertex n) := J e * ((T (h e.1) + T (h e.2)) / 2) * (ψ e.2 - ψ e.1)
  let g (a : Vertex n) := ψ a * T (h a)
  have hg₀ (a : Vertex n) (ha : a.val.1.val = 0) : g a = 0 := by
    simp only [g, hψ₀ a ha, zero_mul]
  have hg₁ (a : Vertex n) (ha : a.val.1.val + 1 = 3 ^ n) : g a = 0 := by
    simp only [g, hψ₁ a ha, zero_mul]
  have hzero : (∑ e ∈ edges n, P e) + (∑ e ∈ edges n, R e) = 0 := calc
    _ = ∑ e ∈ edges n, (P e + R e) := (Finset.sum_add_distrib).symm
    _ = ∑ e ∈ edges n, J e * (g e.2 - g e.1) := by
      apply Finset.sum_congr rfl
      intro e _
      dsimp only [P, R, g]
      ring
    _ = 0 := first_variation_eq_zero hp hh hmin hg₀ hg₁
  have hP (e : Vertex n × Vertex n) : 0 ≤ P e := by
    have hmul : 0 ≤ (h e.2 - h e.1) * (T (h e.2) - T (h e.1)) := by
      rcases le_total (h e.1) (h e.2) with h | h
      · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (hmono h))
      · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (hmono h))
    have hcoef : 0 ≤ |h e.2 - h e.1| ^ (p - 2) * ((ψ e.1 + ψ e.2) / 2) :=
      mul_nonneg (Real.rpow_nonneg (abs_nonneg _) _)
        (div_nonneg (add_nonneg (hψ _) (hψ _)) zero_le_two)
    calc
      0 ≤ _ := mul_nonneg hcoef hmul
      _ = P e := by simp only [P, J, signedPower]; ring
  have hPt : (∑ e ∈ t, P e) = edgeEnergyOn p h t := by
    unfold edgeEnergyOn
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨h₁, h₂, h₃, h₄⟩ := hslab e he
    simp only [P, h₁, h₂, hT_eq h₃, hT_eq h₄]
    rw [show (h e.2 - z) - (h e.1 - z) = h e.2 - h e.1 by ring]
    norm_num
    exact signedPower_mul_self (zero_lt_one.trans hp) _
  have hR (e : Vertex n × Vertex n) : -R e ≤ r * (|ψ e.2 - ψ e.1| * |J e|) := by
    have hTavg : |(T (h e.1) + T (h e.2)) / 2| ≤ r := by
      rw [abs_div, show |(2 : ℝ)| = 2 from abs_of_nonneg zero_le_two]
      exact (div_le_iff₀ zero_lt_two).mpr (by
        have ha := abs_add_le (T (h e.1)) (T (h e.2))
        linarith only [ha, hT (h e.1), hT (h e.2)])
    calc
      -R e ≤ |R e| := neg_le_abs _
      _ = |(T (h e.1) + T (h e.2)) / 2| * (|ψ e.2 - ψ e.1| * |J e|) := by
        simp only [R, abs_mul]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hTavg (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hsum : (∑ e ∈ edges n, -R e) = ∑ e ∈ s, -R e := by
    have hout : (∑ e ∈ edges n \ s, -R e) = 0 := Finset.sum_eq_zero fun e he ↦ by
      simp only [R, hsupport e he, sub_self, mul_zero, neg_zero]
    have hsplit := Finset.sum_sdiff hs (f := fun e ↦ -R e)
    rw [hout, zero_add] at hsplit
    exact hsplit.symm
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hHolder : (∑ e ∈ s, |ψ e.2 - ψ e.1| * |J e|) ≤
      edgeEnergyOn p ψ s ^ (1 / p) * edgeEnergyOn p h s ^ (1 / q) := by
    have hh := Real.inner_le_Lp_mul_Lq s (fun e ↦ |ψ e.2 - ψ e.1|) (fun e ↦ |J e|) hpq
    simpa only [edgeEnergyOn, J, abs_abs, abs_signedPower_rpow_conjugate hp, q] using hh
  calc
    edgeEnergyOn p h t = ∑ e ∈ t, P e := hPt.symm
    _ ≤ ∑ e ∈ edges n, P e := Finset.sum_le_sum_of_subset_of_nonneg ht (fun e _ _ ↦ hP e)
    _ = -(∑ e ∈ edges n, R e) := by linarith only [hzero]
    _ = ∑ e ∈ edges n, -R e := (Finset.sum_neg_distrib R).symm
    _ = ∑ e ∈ s, -R e := hsum
    _ ≤ ∑ e ∈ s, r * (|ψ e.2 - ψ e.1| * |J e|) := Finset.sum_le_sum (fun e _ ↦ hR e)
    _ = r * ∑ e ∈ s, |ψ e.2 - ψ e.1| * |J e| := (Finset.mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hHolder hr

end AttainmentCarpet
