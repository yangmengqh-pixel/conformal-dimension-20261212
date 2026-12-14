module

public import AttainmentCarpet.UnitFlows
import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Ring

/-!
# Testing the equilibrium current on an edge split

The equilibrium current pairs to the capacity with every voltage test
having the electrode values. A split of the edges then gives the two
localized Hölder bounds used in the positive-density argument.
-/

public section

open scoped BigOperators

namespace AttainmentCarpet

/-- Voltage energy restricted to the indicated set of original edges. -/
@[expose] noncomputable def edgeEnergyOn {n : ℕ} (p : ℝ) (h : Vertex n → ℝ)
    (t : Finset (Vertex n × Vertex n)) : ℝ :=
  ∑ e ∈ t, |h e.2 - h e.1| ^ p

theorem minimizing_current_pairing {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h f : Vertex n → ℝ} (hh : HasElectrodeValues h) (hf : HasElectrodeValues f)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g) :
    (∑ e ∈ edges n, signedPower p (h e.2 - h e.1) * (f e.2 - f e.1)) = voltageEnergy p h := by
  let ψ (a : Vertex n) := f a - h a
  have hψ₀ (a : Vertex n) (ha : a.val.1.val = 0) : ψ a = 0 := by
    rw [show ψ a = f a - h a from rfl, hf.1 a ha, hh.1 a ha, sub_self]
  have hψ₁ (a : Vertex n) (ha : a.val.1.val + 1 = 3 ^ n) : ψ a = 0 := by
    rw [show ψ a = f a - h a from rfl, hf.2 a ha, hh.2 a ha, sub_self]
  have hzero := first_variation_eq_zero hp hh hmin hψ₀ hψ₁
  calc
    _ = ∑ e ∈ edges n, (signedPower p (h e.2 - h e.1) * (ψ e.2 - ψ e.1) +
        signedPower p (h e.2 - h e.1) * (h e.2 - h e.1)) := by
      apply Finset.sum_congr rfl
      intro e _
      simp only [ψ]
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib, hzero, zero_add]
      simp only [signedPower_mul_self (zero_lt_one.trans hp), voltageEnergy]

theorem current_pairing_on_le {n : ℕ} {p : ℝ} (hp : 1 < p)
    (h f : Vertex n → ℝ) (t : Finset (Vertex n × Vertex n)) :
    (∑ e ∈ t, signedPower p (h e.2 - h e.1) * (f e.2 - f e.1)) ≤
      edgeEnergyOn p f t ^ (1 / p) * edgeEnergyOn p h t ^ (1 / (p / (p - 1))) := by
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have h := Real.inner_le_Lp_mul_Lq t (fun e ↦ f e.2 - f e.1)
    (fun e ↦ signedPower p (h e.2 - h e.1)) hpq
  simpa only [edgeEnergyOn, q, abs_signedPower_rpow_conjugate hp, mul_comm] using h

/-- The two parts of an edge split separately control their contribution
to the capacity pairing. -/
theorem voltageEnergy_le_split_pairing_bound {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h f : Vertex n → ℝ} (hh : HasElectrodeValues h) (hf : HasElectrodeValues f)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    (t : Finset (Vertex n × Vertex n)) (ht : t ⊆ edges n) :
    voltageEnergy p h ≤
      edgeEnergyOn p f t ^ (1 / p) * edgeEnergyOn p h t ^ (1 / (p / (p - 1))) +
        edgeEnergyOn p f (edges n \ t) ^ (1 / p) *
          edgeEnergyOn p h (edges n \ t) ^ (1 / (p / (p - 1))) := by
  classical
  let term (e : Vertex n × Vertex n) := signedPower p (h e.2 - h e.1) * (f e.2 - f e.1)
  calc
    voltageEnergy p h = ∑ e ∈ edges n, term e := (minimizing_current_pairing hp hh hf hmin).symm
    _ = (∑ e ∈ t, term e) + ∑ e ∈ edges n \ t, term e := by
      rw [add_comm, Finset.sum_sdiff ht]
    _ ≤ _ := add_le_add (current_pairing_on_le hp h f t) (current_pairing_on_le hp h f (edges n \ t))

end AttainmentCarpet
