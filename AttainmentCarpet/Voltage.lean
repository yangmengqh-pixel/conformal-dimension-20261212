module

public import AttainmentCarpet.SideGraph
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.InnerProductSpace.NormPow
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The discrete Dirichlet problem

Attainment of the finite minimum and its Euler equation, as used in Section 2
of the manuscript.
-/

public section

open Function Set
open scoped BigOperators

namespace AttainmentCarpet

private theorem continuous_voltageEnergy {n : ℕ} {p : ℝ} (hp : 0 ≤ p) :
    Continuous (voltageEnergy (n := n) p) := by
  unfold voltageEnergy
  apply continuous_finsetSum
  intro e _
  exact (((continuous_apply e.2).sub (continuous_apply e.1)).abs).rpow_const
    (fun _ ↦ Or.inr hp)

private theorem isClosed_electrodeValues (n : ℕ) :
    IsClosed {h : Vertex n → ℝ | HasElectrodeValues h} := by
  have heq : {h : Vertex n → ℝ | HasElectrodeValues h} =
      (⋂ a : Vertex n, ⋂ _ : a.val.1.val = 0, {h | h a = (0 : ℝ)}) ∩
      (⋂ a : Vertex n, ⋂ _ : a.val.1.val + 1 = 3 ^ n, {h | h a = (1 : ℝ)}) := by
    ext h
    simp only [HasElectrodeValues, mem_ofPred_eq, mem_inter_iff, mem_iInter]
  rw [heq]
  exact (isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
    isClosed_eq (continuous_apply a) continuous_const).inter
      (isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦
        isClosed_eq (continuous_apply a) continuous_const)

theorem voltageEnergy_nonneg {n : ℕ} (p : ℝ) (h : Vertex n → ℝ) :
    0 ≤ voltageEnergy p h :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

private theorem voltageEnergy_comp_le {n : ℕ} {p : ℝ} (hp : 0 ≤ p) (h : Vertex n → ℝ)
    {T : ℝ → ℝ} (hT : LipschitzWith 1 T) :
    voltageEnergy p (T ∘ h) ≤ voltageEnergy p h := by
  apply Finset.sum_le_sum
  intro e _
  exact Real.rpow_le_rpow (abs_nonneg _)
    (by simpa only [comp_apply, Real.dist_eq, NNReal.coe_one, one_mul] using
      hT.dist_le_mul (h e.2) (h e.1))
    hp

private theorem exists_electrodeValues {n : ℕ} (hn : 0 < n) :
    ∃ h : Vertex n → ℝ, HasElectrodeValues h := by
  have hpow : 1 < 3 ^ n := one_lt_pow₀ (by decide : 1 < (3 : ℕ)) (Nat.ne_of_gt hn)
  refine ⟨fun a ↦ if a.val.1.val = 0 then 0 else 1, ?_, ?_⟩
  · intro a ha
    exact ite_eq_left ha
  · intro a ha
    apply ite_eq_right
    omega

/-- The finite minimum is attained with all voltages in `[0,1]`. -/
theorem exists_voltageEnergy_minimizer {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 ≤ p) :
    ∃ h : Vertex n → ℝ, HasElectrodeValues h ∧ (∀ a, h a ∈ Icc 0 1) ∧
      voltageEnergy p h = oppositeColumnCapacity n p := by
  let T (t : ℝ) := min (max t 0) 1
  have hT : LipschitzWith 1 T := (LipschitzWith.id.max_const 0).min_const 1
  let B := {f : Vertex n → ℝ | HasElectrodeValues f}
  let C : Set (Vertex n → ℝ) := pi univ (fun _ ↦ Icc 0 1)
  have hclip {f : Vertex n → ℝ} (hf : HasElectrodeValues f) : T ∘ f ∈ C ∩ B := by
    refine ⟨mem_pi.mpr fun a _ ↦ ⟨le_min (le_max_right _ _) zero_le_one, min_le_right _ _⟩, ?_⟩
    exact ⟨fun a ha ↦ by
      simp only [T, comp_apply, hf.1 a ha, max_self, min_eq_left zero_le_one],
      fun a ha ↦ by
        simp only [T, comp_apply, hf.2 a ha, max_eq_left zero_le_one, min_self]⟩
  have hcompact : IsCompact (C ∩ B) :=
    (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_right (isClosed_electrodeValues n)
  obtain ⟨u, hu⟩ := exists_electrodeValues hn
  obtain ⟨h, hh, hmin⟩ :=
    hcompact.exists_isMinOn ⟨T ∘ u, hclip hu⟩ (continuous_voltageEnergy hp).continuousOn
  have hmin' (f : Vertex n → ℝ) (hf : HasElectrodeValues f) :
      voltageEnergy p h ≤ voltageEnergy p f :=
    (isMinOn_iff.mp hmin _ (hclip hf)).trans (voltageEnergy_comp_le hp f hT)
  refine ⟨h, hh.2, fun a ↦ mem_pi.mp hh.1 a (mem_univ _), le_antisymm ?_ ?_⟩
  · exact le_csInf ⟨_, h, hh.2, rfl⟩ (fun _ ⟨f, hf, he⟩ ↦ he ▸ hmin' f hf)
  · exact csInf_le ⟨0, fun _ ⟨f, _, he⟩ ↦ he ▸ voltageEnergy_nonneg p f⟩ ⟨h, hh.2, rfl⟩

private def bottomVertex {n : ℕ} (i : Fin (3 ^ n)) : Vertex n :=
  ⟨(i, ⟨0, pow_pos (by decide : 0 < (3 : ℕ)) _⟩), fun _ h ↦ by
    simpa only [Nat.zero_div, Nat.zero_mod, Nat.zero_ne_one] using h.2⟩

/-- Every admissible voltage has positive energy. The bottom row is an
explicit path between the electrodes at every positive depth. -/
theorem voltageEnergy_pos {n : ℕ} {p : ℝ} {h : Vertex n → ℝ}
    (hh : HasElectrodeValues h) : 0 < voltageEnergy p h := by
  have hwidth : 0 < (3 : ℕ) ^ n := pow_pos (by decide) _
  by_contra hneg
  have hz : voltageEnergy p h = 0 :=
    le_antisymm (le_of_not_gt hneg) (voltageEnergy_nonneg p h)
  have heq (e : Vertex n × Vertex n) (he : e ∈ edges n) : h e.2 = h e.1 := by
    by_contra hne
    have hpos : 0 < |h e.2 - h e.1| ^ p :=
      Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) _
    have hle : |h e.2 - h e.1| ^ p ≤ voltageEnergy p h :=
      Finset.single_le_sum (fun e _ ↦ Real.rpow_nonneg (abs_nonneg (h e.2 - h e.1)) _) he
    exact hpos.not_ge (hz ▸ hle)
  have hrow (i : ℕ) (hi : i < 3 ^ n) : h (bottomVertex ⟨i, hi⟩) = 0 := by
    induction i with
    | zero => exact hh.1 _ rfl
    | succ i ih =>
      let a := bottomVertex (n := n) ⟨i, (Nat.lt_succ_self _).trans hi⟩
      let b := bottomVertex (n := n) ⟨i + 1, hi⟩
      have he : (a, b) ∈ edges n := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩
      exact (heq (a, b) he).trans (ih ((Nat.lt_succ_self _).trans hi))
  let a := bottomVertex (n := n) ⟨3 ^ n - 1, by omega⟩
  have h0 : h a = 0 := hrow _ _
  have h1 : h a = 1 := hh.2 a (show 3 ^ n - 1 + 1 = 3 ^ n by omega)
  exact zero_ne_one (h0.symm.trans h1)

theorem oppositeColumnCapacity_pos {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 ≤ p) :
    0 < oppositeColumnCapacity n p := by
  obtain ⟨h, hh, _, he⟩ := exists_voltageEnergy_minimizer hn hp
  exact he ▸ voltageEnergy_pos hh

theorem oppositeColumnCapacity_le_energy {n : ℕ} {p : ℝ} {h : Vertex n → ℝ}
    (hh : HasElectrodeValues h) : oppositeColumnCapacity n p ≤ voltageEnergy p h := by
  have hm : voltageEnergy p h ∈
      {E : ℝ | ∃ f : Vertex n → ℝ, HasElectrodeValues f ∧ voltageEnergy p f = E} :=
    ⟨h, hh, rfl⟩
  refine csInf_le ⟨0, ?_⟩ hm
  rintro _ ⟨f, _, rfl⟩
  exact Finset.sum_nonneg fun e _ ↦ Real.rpow_nonneg (abs_nonneg _) _

/-- The signed nonlinear edge current in the paper. -/
@[expose] noncomputable def signedPower (p x : ℝ) : ℝ := |x| ^ (p - 2) * x

@[simp] theorem signedPower_zero (p : ℝ) : signedPower p 0 = 0 := by
  simp [signedPower]

@[simp] theorem signedPower_neg (p x : ℝ) : signedPower p (-x) = -signedPower p x := by
  simp [signedPower]

theorem signedPower_of_pos (p : ℝ) {x : ℝ} (hx : 0 < x) :
    signedPower p x = x ^ (p - 1) := by
  calc
    signedPower p x = x ^ (p - 2) * x ^ (1 : ℝ) := by
      rw [signedPower, abs_of_pos hx, Real.rpow_one]
    _ = x ^ (p - 1) := by rw [← Real.rpow_add hx]; congr 1; ring

theorem signedPower_mul_self {p : ℝ} (hp : 0 < p) (x : ℝ) :
    signedPower p x * x = |x| ^ p := by
  by_cases hx : x = 0
  · simp [hx, Real.zero_rpow hp.ne']
  have habs : 0 < |x| := abs_pos.mpr hx
  calc
    signedPower p x * x = |x| ^ (p - 2) * |x| ^ (2 : ℝ) := by
      rw [signedPower, Real.rpow_two, sq_abs]
      ring
    _ = |x| ^ p := by rw [← Real.rpow_add habs]; congr 1; ring

/-- At any minimizer the nonlinear current annihilates variations vanishing
on the two electrode columns. -/
theorem first_variation_eq_zero {n : ℕ} {p : ℝ} (hp : 1 < p) {h f : Vertex n → ℝ}
    (hh : HasElectrodeValues h)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    (hf₀ : ∀ a : Vertex n, a.val.1.val = 0 → f a = 0)
    (hf₁ : ∀ a : Vertex n, a.val.1.val + 1 = 3 ^ n → f a = 0) :
    ∑ e ∈ edges n, signedPower p (h e.2 - h e.1) * (f e.2 - f e.1) = 0 := by
  let u (t : ℝ) (a : Vertex n) := h a + t * f a
  have hub (t : ℝ) : HasElectrodeValues (u t) :=
    ⟨fun a ha ↦ by simp [u, hh.1 a ha, hf₀ a ha], fun a ha ↦ by simp [u, hh.2 a ha, hf₁ a ha]⟩
  have hu₀ : u 0 = h := by ext a; simp [u]
  have hlocal : IsLocalMin (fun t ↦ voltageEnergy p (u t)) 0 :=
    (show IsMinOn (fun t ↦ voltageEnergy p (u t)) univ 0 from
      fun t _ ↦ by
        change voltageEnergy p (u 0) ≤ voltageEnergy p (u t)
        rw [hu₀]
        exact hmin (u t) (hub t)).isLocalMin (by simp)
  have hderiv (e : Vertex n × Vertex n) :
      HasDerivAt (fun t ↦ |u t e.2 - u t e.1| ^ p)
        (p * (signedPower p (h e.2 - h e.1) * (f e.2 - f e.1))) 0 := by
    let b := h e.2 - h e.1
    let c := f e.2 - f e.1
    have hline : HasDerivAt (fun t : ℝ ↦ b + t * c) c 0 := by
      simpa only [id_eq, one_mul] using ((hasDerivAt_id (0 : ℝ)).mul_const c).const_add b
    have hr := (hasDerivAt_abs_rpow b hp).comp_of_eq 0 hline (by simp)
    have heq (t : ℝ) : u t e.2 - u t e.1 = b + t * c := by dsimp [u, b, c]; ring
    simpa only [Function.comp_def, heq, zero_mul, add_zero, b, c, signedPower, mul_assoc]
      using hr
  have hd : HasDerivAt (fun t ↦ voltageEnergy p (u t))
      (∑ e ∈ edges n, p * (signedPower p (h e.2 - h e.1) * (f e.2 - f e.1))) 0 := by
    convert HasDerivAt.sum (fun e (_ : e ∈ edges n) ↦ hderiv e) using 1
    funext t
    simp only [voltageEnergy, Finset.sum_apply]
  have hz := hlocal.hasDerivAt_eq_zero hd
  rw [← Finset.mul_sum] at hz
  exact (mul_eq_zero.mp hz).resolve_left (by positivity)

end AttainmentCarpet
