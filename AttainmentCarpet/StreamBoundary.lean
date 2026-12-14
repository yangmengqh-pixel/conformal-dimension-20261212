module

public import AttainmentCarpet.CarpetCurrent
import AttainmentCarpet.ConjugatePower
import AttainmentCarpet.ElectrodeConnectivity
import Mathlib.Tactic.Linarith

/-!
# Boundary values of the grid stream

The stream differences on the vertical boundary record the electrode
charges. In the minimizing network they are nonnegative, and the total
increase from bottom to top is the voltage energy.
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet

/-- A rectangular grid stream with constant bottom and top values and the
rotated current on all interior dual segments. -/
structure IsGridStream {n : ℕ} (J : Vertex n × Vertex n → ℝ) (S : ℕ → ℕ → ℝ) : Prop where
  bottom : ∀ i ≤ 3 ^ n, S i 0 = S 0 0
  top : ∀ i ≤ 3 ^ n, S i (3 ^ n) = S 0 (3 ^ n)
  rightStep : ∀ i < 3 ^ n, ∀ j ≤ 3 ^ n, S (i + 1) j - S i j = -verticalCurrent J i j
  upStep : ∀ i, 0 < i → i < 3 ^ n → ∀ j < 3 ^ n,
    S i (j + 1) - S i j = horizontalCurrent J i j

private theorem horizontalCurrent_at_outer_side {n : ℕ} (J : Vertex n × Vertex n → ℝ)
    {i : ℕ} (hi : i = 0 ∨ i = 3 ^ n) (j : ℕ) : horizontalCurrent J i j = 0 := by
  classical
  unfold horizontalCurrent CrossesUpward
  apply Finset.sum_eq_zero
  intro e _
  apply ite_eq_right
  intro h
  have hlt := e.2.val.1.isLt
  rcases hi with hi | hi <;> omega

theorem IsGridStream.left_step_eq_neg_charge {n : ℕ} (hn : 0 < n)
    {J : Vertex n × Vertex n → ℝ} {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S)
    {a : Vertex n} (ha : a.val.1.val = 0) :
    S 0 (a.val.2.val + 1) - S 0 a.val.2.val = -vertexCharge J a := by
  have hm : 1 < (3 : ℕ) ^ n := one_lt_pow₀ (by decide : 1 < (3 : ℕ)) hn.ne'
  rw [vertexCharge_eq_neg_grid_divergence, neg_neg, ha, zero_add,
    horizontalCurrent_at_outer_side J (Or.inl rfl)]
  have hj := a.val.2.isLt
  linarith only [hS.rightStep 0 (by omega) (a.val.2.val + 1) hj,
    hS.rightStep 0 (by omega) a.val.2.val hj.le, hS.upStep 1 (by decide) hm a.val.2.val hj]

theorem IsGridStream.right_step_eq_charge {n : ℕ} (hn : 0 < n)
    {J : Vertex n × Vertex n → ℝ} {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S)
    {a : Vertex n} (ha : a.val.1.val + 1 = 3 ^ n) :
    S (3 ^ n) (a.val.2.val + 1) - S (3 ^ n) a.val.2.val = vertexCharge J a := by
  have hm : 1 < (3 : ℕ) ^ n := one_lt_pow₀ (by decide : 1 < (3 : ℕ)) hn.ne'
  rw [vertexCharge_eq_neg_grid_divergence, ha,
    horizontalCurrent_at_outer_side J (Or.inr rfl)]
  have hi := a.val.1.isLt
  have hj := a.val.2.isLt
  have h₀ := hS.rightStep a.val.1.val hi a.val.2.val hj.le
  have h₁ := hS.rightStep a.val.1.val hi (a.val.2.val + 1) hj
  rw [ha] at h₀ h₁
  linarith only [h₀, h₁, hS.upStep a.val.1.val (by omega) hi a.val.2.val hj]

theorem voltage_left_charge_nonpos {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    (a : Vertex n) (ha : a.val.1.val = 0) :
    vertexCharge (fun e ↦ signedPower p (h e.2 - h e.1)) a ≤ 0 := by
  classical
  unfold vertexCharge FaceGraph.faceSum
  apply Finset.sum_nonpos
  intro e _
  dsimp only [Prod.fst, Prod.snd]
  have hIn : (if e.2 = a then signedPower p (h e.2 - h e.1) else 0) ≤ 0 := by
    by_cases h₂ : e.2 = a
    · rw [ite_eq_left h₂, h₂, hh.1 a ha]
      have hle : (0 : ℝ) - h e.1 ≤ 0 := by linarith [(hrange e.1).1]
      simpa only [signedPower_zero] using (strictMono_signedPower hp).monotone hle
    · simp [h₂]
  have hOut : 0 ≤ (if e.1 = a then signedPower p (h e.2 - h e.1) else 0) := by
    by_cases h₁ : e.1 = a
    · rw [ite_eq_left h₁, h₁, hh.1 a ha, sub_zero]
      simpa only [signedPower_zero] using (strictMono_signedPower hp).monotone (hrange e.2).1
    · simp [h₁]
  by_cases h₁ : e.1 = a <;> by_cases h₂ : e.2 = a <;>
    simp only [h₁, h₂, ite_true, ite_false] at hIn hOut ⊢ <;> linarith

theorem voltage_right_charge_nonneg {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    (a : Vertex n) (ha : a.val.1.val + 1 = 3 ^ n) :
    0 ≤ vertexCharge (fun e ↦ signedPower p (h e.2 - h e.1)) a := by
  classical
  unfold vertexCharge FaceGraph.faceSum
  apply Finset.sum_nonneg
  intro e _
  dsimp only [Prod.fst, Prod.snd]
  have hIn : 0 ≤ (if e.2 = a then signedPower p (h e.2 - h e.1) else 0) := by
    by_cases h₂ : e.2 = a
    · rw [ite_eq_left h₂, h₂, hh.2 a ha]
      have hle : 0 ≤ 1 - h e.1 := by linarith [(hrange e.1).2]
      simpa only [signedPower_zero] using (strictMono_signedPower hp).monotone hle
    · simp [h₂]
  have hOut : (if e.1 = a then signedPower p (h e.2 - h e.1) else 0) ≤ 0 := by
    by_cases h₁ : e.1 = a
    · rw [ite_eq_left h₁, h₁, hh.2 a ha]
      have hle : h e.2 - 1 ≤ 0 := by linarith [(hrange e.2).2]
      simpa only [signedPower_zero] using (strictMono_signedPower hp).monotone hle
    · simp [h₁]
  by_cases h₁ : e.1 = a <;> by_cases h₂ : e.2 = a <;>
    simp only [h₁, h₂, ite_true, ite_false] at hIn hOut ⊢ <;> linarith

private def lastColumnIndex (n : ℕ) : Fin (3 ^ n) :=
  ⟨3 ^ n - 1, Nat.sub_lt (grid_width_pos n) (by decide)⟩

private theorem lastColumnIndex_succ (n : ℕ) : (lastColumnIndex n).val + 1 = 3 ^ n :=
  Nat.sub_add_cancel (grid_width_pos n)

private def rightColumnVertex {n : ℕ} (j : Fin (3 ^ n)) : Vertex n :=
  columnVertex (lastColumnIndex n) j (Or.inr (lastColumnIndex_succ n))

private theorem rightColumnVertex_on_right {n : ℕ} (j : Fin (3 ^ n)) :
    (rightColumnVertex j).val.1.val + 1 = 3 ^ n :=
  lastColumnIndex_succ n

private theorem sum_right_coefficients {n : ℕ} (F : Vertex n → ℝ) :
    (∑ a, if a.val.1.val + 1 = 3 ^ n then F a else 0) =
      ∑ j : Fin (3 ^ n), F (rightColumnVertex j) := by
  classical
  rw [← Finset.sum_filter]
  symm
  refine Finset.sum_bij (fun j _ ↦ rightColumnVertex j) (fun j _ ↦ ?_) ?_ ?_ (fun _ _ ↦ rfl)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rightColumnVertex_on_right j⟩
  · intro j _ k _ h
    exact congrArg (fun v : Vertex n ↦ v.val.2) h
  · intro a ha
    refine ⟨a.val.2, Finset.mem_univ _, Subtype.ext (Prod.ext (Fin.ext ?_) rfl)⟩
    have h := (Finset.mem_filter.mp ha).2
    have hlast := lastColumnIndex_succ n
    change (lastColumnIndex n).val = a.val.1.val
    omega

theorem IsGridStream.sum_right_charge_eq_height {n : ℕ} (hn : 0 < n)
    {J : Vertex n × Vertex n → ℝ} {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S) :
    (∑ a, if a.val.1.val + 1 = 3 ^ n then vertexCharge J a else 0) =
      S 0 (3 ^ n) - S 0 0 := by
  rw [sum_right_coefficients]
  calc
    (∑ j : Fin (3 ^ n), vertexCharge J (rightColumnVertex j)) =
        ∑ j : Fin (3 ^ n), (S (3 ^ n) (j.val + 1) - S (3 ^ n) j.val) :=
      Finset.sum_congr rfl fun j _ ↦
        (hS.right_step_eq_charge hn (rightColumnVertex_on_right j)).symm
    _ = S (3 ^ n) (3 ^ n) - S (3 ^ n) 0 := by
      exact (Fin.sum_univ_eq_sum_range (fun j ↦ S (3 ^ n) (j + 1) - S (3 ^ n) j) _).trans
        (Finset.sum_range_sub (S (3 ^ n)) _)
    _ = _ := by rw [hS.top _ le_rfl, hS.bottom _ le_rfl]

private theorem monotoneOn_Iic_of_step {m : ℕ} {f : ℕ → ℝ}
    (hf : ∀ j < m, f j ≤ f (j + 1)) : MonotoneOn f (Iic m) := by
  have ho : Monotone (fun j : ℕ ↦ f (min j m)) := by
    apply monotone_nat_of_le_succ
    intro j
    by_cases hj : j < m
    · simpa only [min_eq_left hj.le, min_eq_left (Nat.succ_le_of_lt hj)] using hf j hj
    · have h := le_of_not_gt hj
      rw [min_eq_right h, min_eq_right (h.trans (Nat.le_succ j))]
  intro j hj k hk hjk
  simpa only [min_eq_left (mem_Iic.mp hj), min_eq_left (mem_Iic.mp hk)] using ho hjk

/-- For a minimizing voltage in `[0,1]`, the normalized stream is zero
along the bottom and equal to the voltage energy along the top. On each
vertical side it is nondecreasing from bottom to top. -/
theorem exists_normalized_voltage_stream {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g) :
    ∃ S : ℕ → ℕ → ℝ,
      IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S ∧
      S 0 0 = 0 ∧ S 0 (3 ^ n) = voltageEnergy p h ∧
      MonotoneOn (S 0) (Iic (3 ^ n)) ∧ MonotoneOn (S (3 ^ n)) (Iic (3 ^ n)) := by
  classical
  let J : Vertex n × Vertex n → ℝ := fun e ↦ signedPower p (h e.2 - h e.1)
  obtain ⟨S, hbot, htop, hx, hy⟩ := exists_voltage_stream hn hp hh hmin
  have hS : IsGridStream J S :=
    ⟨fun i hi ↦ (hbot i hi).trans (hbot 0 (Nat.zero_le _)).symm, htop, hx, hy⟩
  have hright (j : Fin (3 ^ n)) :
      S (3 ^ n) (j.val + 1) - S (3 ^ n) j.val = vertexCharge J (rightColumnVertex j) :=
    hS.right_step_eq_charge hn (rightColumnVertex_on_right j)
  refine ⟨S, hS, hbot 0 (Nat.zero_le _), ?_, ?_, ?_⟩
  · have hs := hS.sum_right_charge_eq_height hn
    rw [hbot 0 (Nat.zero_le _), sub_zero] at hs
    exact hs.symm.trans (sum_right_charge_eq_voltageEnergy hp hh hmin)
  · apply monotoneOn_Iic_of_step
    intro j hj
    let a : Vertex n := columnVertex ⟨0, grid_width_pos n⟩ ⟨j, hj⟩ (Or.inl rfl)
    have hl := hS.left_step_eq_neg_charge hn (a := a) rfl
    change S 0 (j + 1) - S 0 j = -vertexCharge J a at hl
    have hc : vertexCharge J a ≤ 0 := voltage_left_charge_nonpos hp hh hrange a rfl
    linarith
  · apply monotoneOn_Iic_of_step
    intro j hj
    let k : Fin (3 ^ n) := ⟨j, hj⟩
    have hr := hright k
    have hc : 0 ≤ vertexCharge J (rightColumnVertex k) :=
      voltage_right_charge_nonneg hp hh hrange _ (rightColumnVertex_on_right k)
    change S (3 ^ n) (j + 1) - S (3 ^ n) j = vertexCharge J (rightColumnVertex k) at hr
    linarith

end AttainmentCarpet
