module

public import AttainmentCarpet.LatticeDarts
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Logic.Relation
import Mathlib.Tactic.Linarith

/-!
# A closed lattice walk separates different auxiliary stream values

The walk may use lattice vertices inside a deleted block. A path of
original vertices avoiding the walk carries a single auxiliary stream
value in all its incident corners.
-/

public section

open Relation
open scoped BigOperators

namespace AttainmentCarpet

/-- A closed walk through unit lattice segments of a bounded rectangle. -/
structure LatticeLoop (width height : ℕ) where
  length : ℕ
  vertex : ℕ → ℕ × ℕ
  close : vertex length = vertex 0
  bounds : ∀ i ≤ length, (vertex i).1 < width ∧ (vertex i).2 < height
  dart : Fin length → LatticeDart
  tail_dart : ∀ i, (dart i).tail = vertex i
  head_dart : ∀ i, (dart i).head = vertex (i.val + 1)

namespace LatticeLoop

variable {width height : ℕ} (L : LatticeLoop width height)

@[expose] def horizontal (i j : ℕ) : ℝ := ∑ d : Fin L.length, (L.dart d).horizontal i j

@[expose] def vertical (i j : ℕ) : ℝ := ∑ d : Fin L.length, (L.dart d).vertical i j

theorem divergence_zero (i j : ℕ) :
    L.horizontal (i + 1) j - L.horizontal i j +
      (L.vertical i (j + 1) - L.vertical i j) = 0 := by
  let F (k : ℕ) : ℝ := if L.vertex k = (i, j) then 1 else 0
  unfold horizontal vertical
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  simp_rw [LatticeDart.divergence, L.tail_dart, L.head_dart]
  change (∑ k : Fin L.length, (F k - F (k.val + 1))) = 0
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ F k - F (k + 1))]
  calc
    _ = ∑ k ∈ Finset.range L.length, -(F (k + 1) - F k) :=
      Finset.sum_congr rfl fun _ _ ↦ (neg_sub _ _).symm
    _ = 0 := by
      rw [Finset.sum_neg_distrib, Finset.sum_range_sub]
      simp only [F, L.close, sub_self, neg_zero]

theorem horizontal_zero_on_side (i : ℕ) (hi : i = 0 ∨ i = width) (j : ℕ) :
    L.horizontal i j = 0 := by
  apply Finset.sum_eq_zero
  intro d _
  apply LatticeDart.horizontal_zero_on_side _ _ _ hi
  · rw [L.tail_dart]
    exact (L.bounds d d.isLt.le).1
  · rw [L.head_dart]
    exact (L.bounds _ d.isLt).1

theorem vertical_zero_on_side (i j : ℕ) (hj : j = 0 ∨ j = height) :
    L.vertical i j = 0 := by
  apply Finset.sum_eq_zero
  intro d _
  apply LatticeDart.vertical_zero_on_side _ _ _ hj
  · rw [L.tail_dart]
    exact (L.bounds d d.isLt.le).2
  · rw [L.head_dart]
    exact (L.bounds _ d.isLt).2

theorem exists_stream :
    ∃ S : ℕ → ℕ → ℝ, (∀ i ≤ width, S i 0 = 0 ∧ S i height = 0) ∧
      (∀ j ≤ height, S 0 j = 0 ∧ S width j = 0) ∧
      (∀ i < width, ∀ j ≤ height, S (i + 1) j - S i j = -L.vertical i j) ∧
      (∀ i ≤ width, ∀ j < height, S i (j + 1) - S i j = L.horizontal i j) :=
  exists_stream_of_rectangular_closed_balance width height L.horizontal L.vertical
    (fun i _ j _ ↦ L.divergence_zero i j) L.horizontal_zero_on_side L.vertical_zero_on_side

/-- Signed flux of the walk through the vertical ray below the corner. -/
@[expose] def rayFlux (i j : ℕ) : ℝ := ∑ l ∈ Finset.range j, L.horizontal i l

theorem stream_eq_rayFlux {S : ℕ → ℕ → ℝ}
    (hbot : ∀ i ≤ width, S i 0 = 0)
    (hup : ∀ i ≤ width, ∀ j < height, S i (j + 1) - S i j = L.horizontal i j)
    (i : ℕ) (hi : i ≤ width) (j : ℕ) (hj : j ≤ height) : S i j = L.rayFlux i j := by
  have h := Finset.sum_congr (rfl : Finset.range j = Finset.range j)
    (fun l hl ↦ hup i hi l ((Finset.mem_range.mp hl).trans_le hj))
  rw [Finset.sum_range_sub, hbot i hi, sub_zero] at h
  exact h

@[expose] def OffLoop (a : ℕ × ℕ) : Prop := ∀ d ≤ L.length, L.vertex d ≠ a

theorem incident_steps_zero {i j : ℕ} (h : L.OffLoop (i, j)) :
    L.horizontal i j = 0 ∧ L.horizontal (i + 1) j = 0 ∧
      L.vertical i j = 0 ∧ L.vertical i (j + 1) = 0 := by
  have hd (d : Fin L.length) := (L.dart d).incident_steps_zero_of_not_endpoint i j
    (by rw [L.tail_dart]; exact h d d.isLt.le) (by rw [L.head_dart]; exact h _ d.isLt)
  exact ⟨Finset.sum_eq_zero (fun d _ ↦ (hd d).1), Finset.sum_eq_zero (fun d _ ↦ (hd d).2.1),
    Finset.sum_eq_zero (fun d _ ↦ (hd d).2.2.1), Finset.sum_eq_zero (fun d _ ↦ (hd d).2.2.2)⟩

theorem corner_eq_of_offLoop {S : ℕ → ℕ → ℝ}
    (hx : ∀ i < width, ∀ j ≤ height, S (i + 1) j - S i j = -L.vertical i j)
    (hy : ∀ i ≤ width, ∀ j < height, S i (j + 1) - S i j = L.horizontal i j)
    {i j : ℕ} (hi : i < width) (hj : j < height) (h : L.OffLoop (i, j))
    {u v : ℕ} (hu : u ≤ 1) (hv : v ≤ 1) :
    S (i + u) (j + v) = S i j := by
  obtain ⟨hw, he, hb, _⟩ := L.incident_steps_zero h
  have hbottom := hx i hi j hj.le
  have hwest := hy i hi.le j hj
  have heast := hy (i + 1) hi j hj
  rw [hb, neg_zero, sub_eq_zero] at hbottom
  rw [hw, sub_eq_zero] at hwest
  rw [he, sub_eq_zero] at heast
  have hu' : u = 0 ∨ u = 1 := by omega
  have hv' : v = 0 ∨ v = 1 := by omega
  rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
  · rfl
  · exact hwest
  · exact hbottom
  · exact heast.trans hbottom

end LatticeLoop
end AttainmentCarpet
