module

public import AttainmentCarpet.StreamBoundary
public import AttainmentCarpet.ConjugatePower
public import AttainmentCarpet.FoldedCurrent
public import AttainmentCarpet.GridSymmetry
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Unit currents from minimizing voltages

Dividing the current by the voltage energy gives probability charges on
the opposite electrodes and an exact conjugate-power cost.
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet

theorem vertexCharge_div {n : ℕ} (J : Vertex n × Vertex n → ℝ) (c : ℝ) (a : Vertex n) :
    vertexCharge (fun e ↦ J e / c) a = vertexCharge J a / c := by
  classical
  rw [vertexCharge, vertexCharge, FaceGraph.faceSum, FaceGraph.faceSum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

theorem sum_vertexCharge {n : ℕ} (J : Vertex n × Vertex n → ℝ) :
    ∑ a, vertexCharge J a = 0 := by
  classical
  let D : FaceGraph (Vertex n × Vertex n) (Vertex n) := ⟨edges n, Prod.snd, Prod.fst⟩
  change ∑ a, D.faceSum J a = 0
  simpa only [D, FaceGraph.increment, sub_self, mul_zero, Finset.sum_const_zero, mul_one] using
    (D.sum_increment_mul_eq_sum_faceSum J (fun _ ↦ 1)).symm

theorem abs_signedPower_eq_rpow_abs {p : ℝ} (hp : 1 < p) (x : ℝ) :
    |signedPower p x| = |x| ^ (p - 1) := by
  rcases lt_trichotomy 0 x with hx | rfl | hx
  · rw [signedPower_of_pos p hx, abs_of_nonneg (Real.rpow_nonneg hx.le _), abs_of_pos hx]
  · simp [Real.zero_rpow (sub_pos.mpr hp).ne']
  · rw [← abs_neg (signedPower p x), ← signedPower_neg,
      signedPower_of_pos p (neg_pos.mpr hx),
      abs_of_nonneg (Real.rpow_nonneg (neg_nonneg.mpr hx.le) _), abs_of_neg hx]

private theorem conjugate_exponent_mul {p : ℝ} (hp : 1 < p) :
    (p - 1) * (p / (p - 1)) = p := by
  field_simp [sub_ne_zero.mpr hp.ne']

theorem abs_signedPower_rpow_conjugate {p : ℝ} (hp : 1 < p) (x : ℝ) :
    |signedPower p x| ^ (p / (p - 1)) = |x| ^ p := by
  rw [abs_signedPower_eq_rpow_abs hp, ← Real.rpow_mul (abs_nonneg _), conjugate_exponent_mul hp]

private theorem conjugate_exponent_gt_one {p : ℝ} (hp : 1 < p) :
    1 < p / (p - 1) := by
  apply (lt_div_iff₀ (sub_pos.mpr hp)).mpr
  linarith

/-- Nonnegative vertex weights of total mass one supported in a specified set. -/
structure IsPortProbability {n : ℕ} (P : Vertex n → Prop) (μ : Vertex n → ℝ) : Prop where
  nonneg : ∀ a, 0 ≤ μ a
  support : ∀ a, ¬ P a → μ a = 0
  total : ∑ a, μ a = 1

/-- A normalized minimizing current realizes opposite-side probability laws
and has cost exactly the capacity to the power `1 - p / (p - 1)`. -/
theorem exists_normalized_opposite_flow_with_symmetry {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p) :
    ∃ (J : Vertex n × Vertex n → ℝ) (μL μR : Vertex n → ℝ),
      IsPortProbability (fun a ↦ a.val.1.val = 0) μL ∧
      IsPortProbability (fun a ↦ a.val.1.val + 1 = 3 ^ n) μR ∧
      (∀ a, vertexCharge J a = μR a - μL a) ∧
      (∑ e ∈ edges n, |J e| ^ (p / (p - 1))) =
        oppositeColumnCapacity n p ^ (1 - p / (p - 1)) ∧
      (∀ a, μR (horizontalMirror a) = μL a) ∧
      (∀ a, μL (verticalMirror a) = μL a ∧ μR (verticalMirror a) = μR a) := by
  classical
  have hp₀ : 0 ≤ p := (zero_lt_one.trans hp).le
  obtain ⟨h, hh, hrange, henergy⟩ := exists_voltageEnergy_minimizer hn hp₀
  let I := oppositeColumnCapacity n p
  let q := p / (p - 1)
  let J₀ (e : Vertex n × Vertex n) := signedPower p (h e.2 - h e.1)
  let J (e : Vertex n × Vertex n) := J₀ e / I
  let μL (a : Vertex n) := if a.val.1.val = 0 then -vertexCharge J a else 0
  let μR (a : Vertex n) := if a.val.1.val + 1 = 3 ^ n then vertexCharge J a else 0
  have hI : 0 < I := oppositeColumnCapacity_pos hn hp₀
  have hm : 1 < (3 : ℕ) ^ n := one_lt_pow₀ (by decide : 1 < (3 : ℕ)) hn.ne'
  have hmin (g : Vertex n → ℝ) (hg : HasElectrodeValues g) :
      voltageEnergy p h ≤ voltageEnergy p g :=
    henergy.le.trans (oppositeColumnCapacity_le_energy hg)
  have hcharge (a : Vertex n) : vertexCharge J a = μR a - μL a := by
    dsimp only [μR, μL]
    by_cases hL : a.val.1.val = 0
    · have hR : a.val.1.val + 1 ≠ 3 ^ n := by omega
      rw [ite_eq_left hL, ite_eq_right hR, zero_sub, neg_neg]
    · by_cases hR : a.val.1.val + 1 = 3 ^ n
      · rw [ite_eq_right hL, ite_eq_left hR, sub_zero]
      · have hv : vertexCharge J₀ a = 0 := vertexCharge_eq_zero hp hh hmin a hL hR
        rw [ite_eq_right hL, ite_eq_right hR, sub_self]
        exact (vertexCharge_div J₀ I a).trans (by rw [hv, zero_div])
  have hsumR : ∑ a, μR a = 1 := by
    calc
      (∑ a, μR a) = (∑ a : Vertex n,
          if a.val.1.val + 1 = 3 ^ n then vertexCharge J₀ a else 0) / I := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro a _
        by_cases hR : a.val.1.val + 1 = 3 ^ n <;> simp [μR, hR, J, vertexCharge_div]
      _ = 1 := by rw [sum_right_charge_eq_voltageEnergy hp hh hmin, henergy, div_self hI.ne']
  refine ⟨J, μL, μR, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, hsumR⟩, hcharge, ?_, ?_, ?_⟩
  · intro a
    by_cases ha : a.val.1.val = 0
    · simp only [μL, ha, ite_true, J, vertexCharge_div, neg_nonneg]
      exact div_nonpos_of_nonpos_of_nonneg (voltage_left_charge_nonpos hp hh hrange a ha) hI.le
    · dsimp only [μL]
      rw [ite_eq_right ha]
  · intro a ha
    exact ite_eq_right ha
  · have hs := sum_vertexCharge J
    simp only [hcharge, Finset.sum_sub_distrib, hsumR] at hs
    linarith
  · intro a
    by_cases ha : a.val.1.val + 1 = 3 ^ n
    · simp only [μR, ha, ite_true, J, vertexCharge_div]
      exact div_nonneg (voltage_right_charge_nonneg hp hh hrange a ha) hI.le
    · simp [μR, ha]
  · intro a ha
    exact ite_eq_right ha
  · have he (e : Vertex n × Vertex n) :
        |J e| ^ q = |h e.2 - h e.1| ^ p / I ^ q := by
      change |J₀ e / I| ^ q = _
      rw [abs_div, abs_of_pos hI, Real.div_rpow (abs_nonneg (J₀ e)) hI.le]
      change |signedPower p (h e.2 - h e.1)| ^ q / I ^ q = _
      rw [show |signedPower p (h e.2 - h e.1)| ^ q = |h e.2 - h e.1| ^ p from
        abs_signedPower_rpow_conjugate hp _]
    change (∑ e ∈ edges n, |J e| ^ q) = I ^ (1 - q)
    rw [Finset.sum_congr rfl (fun e _ ↦ he e), ← Finset.sum_div]
    change voltageEnergy p h / I ^ q = I ^ (1 - q)
    rw [henergy]
    simpa only [Real.rpow_one] using (Real.rpow_sub hI 1 q).symm
  · intro a
    have hflip : vertexCharge J (horizontalMirror a) = -vertexCharge J a := by
      dsimp only [J]
      rw [vertexCharge_div, vertexCharge_div, ← neg_div]
      congr 1
      exact minimizing_voltage_charge_horizontalMirror hp hh hmin a
    simp only [μL, μR, horizontalMirror_on_right_iff, hflip]
  · intro a
    have hflip : vertexCharge J (verticalMirror a) = vertexCharge J a := by
      dsimp only [J]
      rw [vertexCharge_div, vertexCharge_div]
      congr 1
      exact minimizing_voltage_charge_verticalMirror hp hh hmin a
    have ha : (verticalMirror a).val.1 = a.val.1 := rfl
    simp only [μL, μR, ha, hflip, and_self]

/-- Opposite-side probability laws realized by a normalized minimizing current. -/
theorem exists_normalized_opposite_flow {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p) :
    ∃ (J : Vertex n × Vertex n → ℝ) (μL μR : Vertex n → ℝ),
      IsPortProbability (fun a ↦ a.val.1.val = 0) μL ∧
      IsPortProbability (fun a ↦ a.val.1.val + 1 = 3 ^ n) μR ∧
      (∀ a, vertexCharge J a = μR a - μL a) ∧
      (∑ e ∈ edges n, |J e| ^ (p / (p - 1))) =
        oppositeColumnCapacity n p ^ (1 - p / (p - 1)) := by
  obtain ⟨J, μL, μR, hL, hR, hnet, hcost, _, _⟩ := exists_normalized_opposite_flow_with_symmetry hn hp
  exact ⟨J, μL, μR, hL, hR, hnet, hcost⟩

/-- A uniform positive capacity bound gives a common bound for the cost of
these probability currents over all positive depths. -/
theorem exists_opposite_flows_uniformly_bounded {p : ℝ} (hp : 1 < p)
    (hcap : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ oppositeColumnCapacity n p) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      ∃ (J : Vertex n × Vertex n → ℝ) (μL μR : Vertex n → ℝ),
        IsPortProbability (fun a ↦ a.val.1.val = 0) μL ∧
        IsPortProbability (fun a ↦ a.val.1.val + 1 = 3 ^ n) μR ∧
        (∀ a, vertexCharge J a = μR a - μL a) ∧
        (∑ e ∈ edges n, |J e| ^ (p / (p - 1))) ≤ C := by
  obtain ⟨c, hc, hcap⟩ := hcap
  let q := p / (p - 1)
  refine ⟨c ^ (1 - q), Real.rpow_pos_of_pos hc _, fun n hn ↦ ?_⟩
  obtain ⟨J, μL, μR, hL, hR, hnet, hcost⟩ := exists_normalized_opposite_flow hn hp
  refine ⟨J, μL, μR, hL, hR, hnet, hcost.le.trans ?_⟩
  exact Real.rpow_le_rpow_of_nonpos hc (hcap n hn) (sub_nonpos.mpr (conjugate_exponent_gt_one hp).le)

/-- The pushforward of a vertex weight through diagonal folding. -/
@[expose] noncomputable def foldedPort {n : ℕ} (μ : Vertex n → ℝ) (b : Vertex n) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a ↦ diagonalFold a = b), μ a

theorem IsPortProbability.folded {n : ℕ} {P Q : Vertex n → Prop} {μ : Vertex n → ℝ}
    (hμ : IsPortProbability P μ) (hmap : ∀ a, P a → Q (diagonalFold a)) :
    IsPortProbability Q (foldedPort μ) := by
  classical
  refine ⟨fun b ↦ Finset.sum_nonneg (fun a _ ↦ hμ.nonneg a), ?_, ?_⟩
  · intro b hb
    unfold foldedPort
    apply Finset.sum_eq_zero
    intro a ha
    refine hμ.support a (fun hP ↦ hb ?_)
    exact (Finset.mem_filter.mp ha).2 ▸ hmap a hP
  · unfold foldedPort
    rw [Finset.sum_fiberwise_of_maps_to (fun _ _ ↦ Finset.mem_univ _)]
    exact hμ.total

theorem foldedPort_eq_of_left {n : ℕ} {μ : Vertex n → ℝ}
    (hμ : IsPortProbability (fun a ↦ a.val.1.val = 0) μ) (b : Vertex n) :
    foldedPort μ b = μ b := by
  classical
  by_cases hb : b.val.1.val = 0
  · unfold foldedPort
    apply Finset.sum_eq_single_of_mem b
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, diagonalFold_eq_self_of_left hb⟩
    · intro a ha hne
      apply hμ.support a
      intro h
      exact hne ((diagonalFold_eq_self_of_left h).symm.trans (Finset.mem_filter.mp ha).2)
  · have hfold := hμ.folded (Q := fun a ↦ a.val.1.val = 0)
      (fun a ha ↦ by rwa [diagonalFold_eq_self_of_left ha])
    exact (hfold.support b hb).trans (hμ.support b hb).symm

theorem diagonalFold_eq_diagonalReflection_of_right {n : ℕ} {a : Vertex n}
    (ha : a.val.1.val + 1 = 3 ^ n) : diagonalFold a = diagonalReflection a := by
  have h : a.val.2 ≤ a.val.1 := by
    have hlt := a.val.2.isLt
    change a.val.2.val ≤ a.val.1.val
    omega
  by_cases he : a.val.1 ≤ a.val.2
  · rw [diagonalFold, ite_eq_left he]
    have heq := he.antisymm h
    exact Subtype.ext (Prod.ext heq heq.symm)
  · exact ite_eq_right he

theorem foldedPort_eq_diagonalReflection_of_right {n : ℕ} {μ : Vertex n → ℝ}
    (hμ : IsPortProbability (fun a ↦ a.val.1.val + 1 = 3 ^ n) μ) (b : Vertex n) :
    foldedPort μ b = μ (diagonalReflection b) := by
  classical
  by_cases hb : b.val.2.val + 1 = 3 ^ n
  · unfold foldedPort
    apply Finset.sum_eq_single_of_mem (diagonalReflection b)
    · refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rw [diagonalFold_eq_diagonalReflection_of_right (a := diagonalReflection b) hb,
        diagonalReflection_involution]
    · intro a ha hne
      apply hμ.support a
      intro h
      have hfold := (diagonalFold_eq_diagonalReflection_of_right h).symm.trans (Finset.mem_filter.mp ha).2
      apply hne
      rw [← hfold, diagonalReflection_involution]
  · have hfold := hμ.folded (Q := fun a ↦ a.val.2.val + 1 = 3 ^ n)
      (fun _ ha ↦ diagonalFold_mem_top_of_right ha)
    exact (hfold.support b hb).trans (hμ.support (diagonalReflection b) hb).symm

/-- Folding the opposite flow keeps the left probability and sends the right
probability to the top. The signed charge is their difference, including at a
vertex belonging to both sides. -/
theorem exists_normalized_left_top_flow {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p) :
    ∃ (J : Vertex n × Vertex n → ℝ) (μL μT : Vertex n → ℝ),
      IsPortProbability (fun a ↦ a.val.1.val = 0) μL ∧
      IsPortProbability (fun a ↦ a.val.2.val + 1 = 3 ^ n) μT ∧
      (∀ a, vertexCharge J a = μT a - μL a) ∧
      (∑ e ∈ edges n, |J e| ^ (p / (p - 1))) ≤
        (2 : ℝ) ^ (p / (p - 1) - 1) * oppositeColumnCapacity n p ^ (1 - p / (p - 1)) := by
  obtain ⟨J, μL, μR, hL, hR, hnet, hcost⟩ := exists_normalized_opposite_flow hn hp
  have hT := hR.folded (Q := fun a ↦ a.val.2.val + 1 = 3 ^ n)
    (fun _ ha ↦ diagonalFold_mem_top_of_right ha)
  refine ⟨foldedCurrent J, μL, foldedPort μR, hL, hT, ?_, ?_⟩
  · intro a
    calc
      vertexCharge (foldedCurrent J) a = foldedPort μR a - foldedPort μL a := by
        rw [vertexCharge_foldedCurrent]
        simp only [hnet, Finset.sum_sub_distrib, foldedPort]
      _ = _ := by rw [foldedPort_eq_of_left hL]
  · simpa only [hcost] using foldedCurrent_cost_le (conjugate_exponent_gt_one hp).le J

end AttainmentCarpet
