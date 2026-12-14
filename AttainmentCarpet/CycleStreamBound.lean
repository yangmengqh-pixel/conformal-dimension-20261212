module

public import AttainmentCarpet.CycleWeights
public import AttainmentCarpet.CirculationStream
public import AttainmentCarpet.StreamOscillation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# A simple unit cycle has stream bounded by one

A stream threshold that differs between one corner and the exterior
must carry a nonzero current. Conservation forces that threshold to
cross every edge of the cycle. Two such levels separated by one are
impossible because the stream interval of each cycle edge has length one.
-/

public section

open Set

namespace AttainmentCarpet

theorem IsGridStream.eq_base_of_zeroCurrent {n : ℕ} {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S)
    (hleft : ∀ j ≤ 3 ^ n, S 0 j = S 0 0)
    (hright : ∀ j ≤ 3 ^ n, S (3 ^ n) j = S (3 ^ n) 0)
    (hJ : ∀ e ∈ edges n, J e = 0)
    (i : ℕ) (hi : i ≤ 3 ^ n) (j : ℕ) (hj : j ≤ 3 ^ n) : S i j = S 0 0 := by
  induction j with
  | zero => exact hS.bottom i hi
  | succ j ih =>
    have h := hS.upStep_of_constant_outerSides hleft hright i hi j hj
    have hzero : horizontalCurrent J i j = 0 := by
      unfold horizontalCurrent
      exact Finset.sum_eq_zero fun e he ↦ by rw [hJ e he, ite_self]
    rw [hzero, sub_eq_zero] at h
    exact h.trans (ih (Nat.le_of_succ_le hj))

theorem cycleStream_active_at_every_edge {n : ℕ}
    (A : (primalFaceGraph n).CycleOnEdges) {S : ℕ → ℕ → ℝ} (hS : IsGridStream A.current S)
    (hleft : ∀ j ≤ 3 ^ n, S 0 j = S 0 0)
    (hright : ∀ j ≤ 3 ^ n, S (3 ^ n) j = S (3 ^ n) 0)
    {v : ℝ} {a b : ℕ} (ha : a ≤ 3 ^ n) (hb : b ≤ 3 ^ n)
    (hne : levelStep v (S a b) ≠ levelStep v (S 0 0)) (i : Fin A.length) :
    sliceCurrent S v (A.edge i) ≠ 0 := by
  let T (a b : ℕ) := levelStep v (S a b)
  let K := sliceCurrent (n := n) S v
  have hK : IsGridStream K T := hS.comp (levelStep v)
  have hL (j : ℕ) (hj : j ≤ 3 ^ n) : T 0 j = T 0 0 := congrArg (levelStep v) (hleft j hj)
  have hR (j : ℕ) (hj : j ≤ 3 ^ n) : T (3 ^ n) j = T (3 ^ n) 0 := congrArg (levelStep v) (hright j hj)
  have hcharge (x : Vertex n) : (primalFaceGraph n).faceSum K x = 0 :=
    hK.charge_eq_zero_of_constant_outerSides hL hR x
  let w (i : Fin A.length) := |K (A.edge i)|
  have hsign (i : Fin A.length) : K (A.edge i) = A.sign i * w i := by
    have he := hS.rotatedCurrent_eq (A.edge_mem i)
    let e := A.edge i
    let x := S (rightCorner e).val.1 (rightCorner e).val.2
    let y := S (leftCorner e).val.1 (leftCorner e).val.2
    change y - x = A.current (A.edge i) at he
    rw [A.current_on_edge] at he
    change levelStep v y - levelStep v x = A.sign i * |levelStep v y - levelStep v x|
    rcases A.orientation i with ⟨hs, _, _⟩ | ⟨hs, _, _⟩
    · have hxy : x ≤ y := by rw [hs] at he; linarith
      rw [hs, one_mul, levelStep_sub_of_le hxy, abs_of_nonneg (by split_ifs <;> norm_num)]
    · have hxy : y ≤ x := by rw [hs] at he; linarith
      rw [hs, neg_one_mul, abs_of_nonpos]
      · simp
      · rw [← neg_sub, levelStep_sub_of_le hxy]
        split_ifs <;> norm_num
  have hoff (e : Vertex n × Vertex n) (he : e ∈ edges n) (hn : e ∉ range A.edge) : K e = 0 := by
    have hc := (hS.rotatedCurrent_eq he).trans (A.current_eq_zero_of_not_mem_range hn)
    rw [rotatedCurrent, sub_eq_zero] at hc
    change T (leftCorner e).val.1 (leftCorner e).val.2 -
      T (rightCorner e).val.1 (rightCorner e).val.2 = 0
    exact sub_eq_zero.mpr (congrArg (levelStep v) hc)
  by_contra hz
  apply hne
  apply hK.eq_base_of_zeroCurrent hL hR _ a ha b hb
  intro e he
  by_cases hu : e ∈ range A.edge
  · obtain ⟨j, rfl⟩ := hu
    have hw := A.eq_weights_of_conservative K w hoff hsign hcharge j i
    change |K (A.edge j)| = |K (A.edge i)| at hw
    exact abs_eq_zero.mp (hw.trans (by rw [show K (A.edge i) = 0 from hz, abs_zero]))
  · exact hoff e he hu

theorem abs_le_one_of_cycleStream {n : ℕ}
    (A : (primalFaceGraph n).CycleOnEdges) {S : ℕ → ℕ → ℝ} (hS : IsGridStream A.current S)
    (hzero : S 0 0 = 0) (hleft : ∀ j ≤ 3 ^ n, S 0 j = 0)
    (hright : ∀ j ≤ 3 ^ n, S (3 ^ n) j = 0)
    (a : ℕ) (ha : a ≤ 3 ^ n) (b : ℕ) (hb : b ≤ 3 ^ n) : |S a b| ≤ 1 := by
  let i : Fin A.length := ⟨0, A.length_pos⟩
  let e := A.edge i
  have hs : |rotatedCurrent S e| = 1 := by
    rw [hS.rotatedCurrent_eq (A.edge_mem i), A.current_on_edge]
    rcases A.orientation i with ⟨hs, _, _⟩ | ⟨hs, _, _⟩ <;> simp only [hs, abs_neg, abs_one]
  have hn {v : ℝ} (h : levelStep v (S a b) ≠ levelStep v 0) : v ∈ streamInterval S e :=
    (sliceCurrent_ne_zero_iff S v e).mp (cycleStream_active_at_every_edge A hS
      (fun j hj ↦ (hleft j hj).trans hzero.symm)
      (fun j hj ↦ (hright j hj).trans (hright 0 (Nat.zero_le _)).symm) ha hb
      (by rwa [hzero]) i)
  have hspan (t : ℝ) (h₁ : t ∈ streamInterval S e) (h₂ : t + 1 ∈ streamInterval S e) : False := by
    let x := S (rightCorner e).val.1 (rightCorner e).val.2
    let y := S (leftCorner e).val.1 (leftCorner e).val.2
    have hL : min x y ≤ t := h₁.1
    have hU : t + 1 < max x y := h₂.2
    have hW : max x y - min x y = 1 := by
      rw [max_sub_min_eq_abs]
      exact hs
    linarith only [hL, hU, hW]
  apply abs_le.mpr
  constructor
  · by_contra! h
    refine hspan (S a b) (hn ?_) (hn ?_)
    · simp [levelStep, show S a b < 0 by linarith]
    · simp [levelStep, show ¬ S a b + 1 < S a b by linarith, show S a b + 1 < 0 by linarith]
  · by_contra! h
    refine hspan 0 (hn ?_) (hn ?_)
    · simp [levelStep, show 0 < S a b by linarith]
    · simp [levelStep, h]

end AttainmentCarpet
