module

public import AttainmentCarpet.CycleCurrents
import Mathlib.Data.Nat.ModEq

/-!
# Read a simple cycle from any of its vertices

Rotating the index preserves the original edges, signs, and unit
current. This lets a terminal cycle start at the auxiliary pole.
-/

public section

open Function Set

namespace AttainmentCarpet.FaceGraph.CycleOnEdges

variable {E V : Type*} {D : FaceGraph E V}

/-- Rotate an index in a cycle of positive length. -/
@[expose] def rotateIndex (A : D.CycleOnEdges) (start : Fin A.length) (i : Fin A.length) : Fin A.length :=
  ⟨(start.val + i.val) % A.length, Nat.mod_lt _ A.length_pos⟩

theorem rotateIndex_injective (A : D.CycleOnEdges) (start : Fin A.length) :
    Injective (A.rotateIndex start) := by
  intro i j h
  apply Fin.ext
  have hm : start.val + i.val ≡ start.val + j.val [MOD A.length] := congrArg Fin.val h
  have hmod := hm.add_left_cancel' start.val
  change i.val % A.length = j.val % A.length at hmod
  rwa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hmod

theorem rotateVertex_succ (A : D.CycleOnEdges) (start i : Fin A.length) :
    A.vertex ((start.val + (i.val + 1)) % A.length) =
      A.vertex ((A.rotateIndex start i).val + 1) := by
  let j := A.rotateIndex start i
  have hmod : (start.val + (i.val + 1)) % A.length = (j.val + 1) % A.length := by
    change (start.val + (i.val + 1)) % A.length = ((start.val + i.val) % A.length + 1) % A.length
    rw [Nat.mod_add_mod, Nat.add_assoc]
  by_cases hj : j.val + 1 < A.length
  · rw [hmod, Nat.mod_eq_of_lt hj]
  · have he : j.val + 1 = A.length := by have h := j.isLt; omega
    rw [hmod, he, Nat.mod_self, A.close]

/-- Rotate a cycle without changing its oriented edges. -/
@[expose] def rotate (A : D.CycleOnEdges) (start : Fin A.length) : D.CycleOnEdges where
  length := A.length
  length_pos := A.length_pos
  vertex i := A.vertex ((start.val + i) % A.length)
  close := by rw [Nat.add_mod_right, Nat.add_zero]
  distinct := by
    intro i hi j hj h
    have hmod : A.rotateIndex start ⟨i, hi⟩ = A.rotateIndex start ⟨j, hj⟩ :=
      Fin.ext (A.distinct (Nat.mod_lt _ A.length_pos) (Nat.mod_lt _ A.length_pos) h)
    exact congrArg (fun z : Fin A.length ↦ z.val) (A.rotateIndex_injective start hmod)
  edge := (⟨A.rotateIndex start, A.rotateIndex_injective start⟩ : Fin A.length ↪ Fin A.length).trans A.edge
  edge_mem i := A.edge_mem (A.rotateIndex start i)
  sign i := A.sign (A.rotateIndex start i)
  orientation i := by
    have h := A.orientation (A.rotateIndex start i)
    change (A.sign (A.rotateIndex start i) = 1 ∧ _ ∧
      D.left (A.edge (A.rotateIndex start i)) = A.vertex ((start.val + (i.val + 1)) % A.length)) ∨
      (A.sign (A.rotateIndex start i) = -1 ∧ _ ∧
      D.right (A.edge (A.rotateIndex start i)) = A.vertex ((start.val + (i.val + 1)) % A.length))
    rw [A.rotateVertex_succ]
    exact h

theorem rotate_vertex_zero (A : D.CycleOnEdges) (start : Fin A.length) :
    (A.rotate start).vertex 0 = A.vertex start := by
  change A.vertex ((start.val + 0) % A.length) = _
  rw [Nat.add_zero, Nat.mod_eq_of_lt start.isLt]

theorem rotate_current (A : D.CycleOnEdges) (start : Fin A.length) :
    (A.rotate start).current = A.current := by
  funext e
  have hsurj := Finite.surjective_of_injective (A.rotateIndex_injective start)
  by_cases he : e ∈ range A.edge
  · obtain ⟨i, rfl⟩ := he
    obtain ⟨j, hj⟩ := hsurj i
    rw [← hj]
    change (A.rotate start).current ((A.rotate start).edge j) = A.current (A.edge (A.rotateIndex start j))
    exact ((A.rotate start).current_on_edge j).trans (A.current_on_edge (A.rotateIndex start j)).symm
  · rw [A.current_eq_zero_of_not_mem_range he]
    exact (A.rotate start).current_eq_zero_of_not_mem_range (fun h ↦ by
      obtain ⟨i, hi⟩ := h
      exact he ⟨A.rotateIndex start i, hi⟩)

end AttainmentCarpet.FaceGraph.CycleOnEdges
