module

public import AttainmentCarpet.StreamTransform
import Mathlib.Tactic.NormNum

/-!
# Dual charges on the missing-edge quotient

The Green pairing with a face function that is constant across the top
and bottom rows is its top value minus its bottom value. Testing with a
face indicator gives conservation at every class disjoint from those rows.
-/

public section

open scoped BigOperators

namespace AttainmentCarpet

/-- Evaluate a face function on the rectangular grid, extending it by
zero outside the grid. -/
@[expose] noncomputable def faceCornerArray {n : ℕ} (s : GridFace n → ℝ) (i j : ℕ) : ℝ :=
  if hi : i ≤ 3 ^ n then
    if hj : j ≤ 3 ^ n then s (Quot.mk _ ⟨(i, j), hi, hj⟩) else 0
  else 0

theorem faceCornerArray_at {n : ℕ} (s : GridFace n → ℝ) {i j : ℕ}
    (hi : i ≤ 3 ^ n) (hj : j ≤ 3 ^ n) :
    faceCornerArray s i j = s (Quot.mk _ ⟨(i, j), hi, hj⟩) := by
  simp [faceCornerArray, hi, hj]

private theorem faceCornerArray_rotatedCurrent {n : ℕ} (s : GridFace n → ℝ)
    (e : Vertex n × Vertex n) :
    rotatedCurrent (faceCornerArray s) e = s (leftFace e) - s (rightFace e) := by
  rw [rotatedCurrent, faceCornerArray_at s (leftCorner e).property.1 (leftCorner e).property.2,
    faceCornerArray_at s (rightCorner e).property.1 (rightCorner e).property.2]
  rfl

theorem faceCornerArray_isGridStream {n : ℕ} (s : GridFace n → ℝ)
    (hbot : ∀ i ≤ 3 ^ n, faceCornerArray s i 0 = faceCornerArray s 0 0)
    (htop : ∀ i ≤ 3 ^ n, faceCornerArray s i (3 ^ n) = faceCornerArray s 0 (3 ^ n)) :
    IsGridStream (rotatedCurrent (n := n) (faceCornerArray s)) (faceCornerArray s) := by
  apply IsGridStream.of_missing_steps hbot htop
  · intro i hi j hj hm
    by_cases h₀ : j = 0
    · subst j
      rw [hbot _ hi, hbot _ hi.le]
    by_cases h₁ : j = 3 ^ n
    · subst j
      rw [htop _ hi, htop _ hi.le]
    rw [faceCornerArray_at s hi hj, faceCornerArray_at s hi.le hj]
    exact congrArg s (Quot.sound
      (show MissingPrimalEdge ⟨(i, j), hi.le, hj⟩ ⟨(i + 1, j), hi, hj⟩ from
        Or.inr ⟨Nat.pos_of_ne_zero h₀, lt_of_le_of_ne hj h₁, rfl, hm⟩)).symm
  · intro i hi him j hj hm
    rw [faceCornerArray_at s him.le hj, faceCornerArray_at s him.le hj.le]
    exact congrArg s (Quot.sound
      (show MissingPrimalEdge ⟨(i, j), him.le, hj.le⟩ ⟨(i, j + 1), him.le, hj⟩ from
        Or.inl ⟨hi, him, rfl, hm⟩)).symm

/-- Dual Green pairing for any function with the two electrode values. -/
theorem dual_pairing_eq_height {n : ℕ} (hn : 0 < n) {g : Vertex n → ℝ}
    (hg : HasElectrodeValues g) (s : GridFace n → ℝ)
    (hbot : ∀ i ≤ 3 ^ n, faceCornerArray s i 0 = faceCornerArray s 0 0)
    (htop : ∀ i ≤ 3 ^ n, faceCornerArray s i (3 ^ n) = faceCornerArray s 0 (3 ^ n)) :
    (∑ e ∈ edges n, (s (leftFace e) - s (rightFace e)) * (g e.2 - g e.1)) =
      faceCornerArray s 0 (3 ^ n) - faceCornerArray s 0 0 := by
  simpa only [faceCornerArray_rotatedCurrent] using
    (faceCornerArray_isGridStream s hbot htop).pairing_eq_height hn hg

/-- The dual graph of original edge incidences, with each edge pointing
from its right face to its left face. -/
@[expose] def dualFaceGraph (n : ℕ) : FaceGraph (Vertex n × Vertex n) (GridFace n) :=
  ⟨edges n, leftFace, rightFace⟩

/-- The dual current of voltage increments has zero charge on any quotient
class disjoint from the top and bottom grid rows. This includes all bounded
faces once identified with the corresponding classes. -/
theorem dual_charge_eq_zero_of_avoids_rows {n : ℕ} (hn : 0 < n) {g : Vertex n → ℝ}
    (hg : HasElectrodeValues g) (a : GridFace n)
    (hbot : ∀ i (hi : i ≤ 3 ^ n), Quot.mk _ ⟨(i, 0), hi, Nat.zero_le _⟩ ≠ a)
    (htop : ∀ i (hi : i ≤ 3 ^ n), Quot.mk _ ⟨(i, 3 ^ n), hi, le_rfl⟩ ≠ a) :
    (dualFaceGraph n).faceSum (fun e ↦ g e.2 - g e.1) a = 0 := by
  classical
  let s (f : GridFace n) : ℝ := if f = a then 1 else 0
  have h₀ (i : ℕ) (hi : i ≤ 3 ^ n) : faceCornerArray s i 0 = 0 := by
    rw [faceCornerArray_at s hi (Nat.zero_le _)]
    exact ite_eq_right (hbot i hi)
  have h₁ (i : ℕ) (hi : i ≤ 3 ^ n) : faceCornerArray s i (3 ^ n) = 0 := by
    rw [faceCornerArray_at s hi le_rfl]
    exact ite_eq_right (htop i hi)
  have hpair := dual_pairing_eq_height hn hg s
    (fun i hi ↦ (h₀ i hi).trans (h₀ 0 (Nat.zero_le _)).symm)
    (fun i hi ↦ (h₁ i hi).trans (h₁ 0 (Nat.zero_le _)).symm)
  rw [h₀ 0 (Nat.zero_le _), h₁ 0 (Nat.zero_le _), sub_self] at hpair
  rw [← hpair, dualFaceGraph, FaceGraph.faceSum]
  apply Finset.sum_congr rfl
  intro e _
  by_cases hl : leftFace e = a <;> by_cases hr : rightFace e = a <;> simp [s, hl, hr]

end AttainmentCarpet
