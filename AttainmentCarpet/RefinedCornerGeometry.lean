module

public import AttainmentCarpet.BlockWeights

/-!
# Integer corner coordinates in adjacent parents

A corner position at the refined depth can lie in two coarse squares.
In a coordinate where their indices differ, the two local parameters
are the opposite endpoints of that coordinate interval.
-/

public section

namespace AttainmentCarpet

/-- A grid corner in the refined coordinates of a block parent. -/
@[expose] def cornerInBlockParent {n k : ℕ} (a : BlockVertex n k) (z : Fin 2 → ℕ) : Prop :=
  ∀ j, 3 ^ n * gridIndex a j ≤ z j ∧ z j ≤ 3 ^ n * gridIndex a j + 3 ^ n

/-- Convert a global refined grid corner to the parent coordinates. -/
@[expose] def blockLocalCorner {n k : ℕ} (a : BlockVertex n k) (z : Fin 2 → ℕ) : Fin 2 → ℕ :=
  fun j ↦ z j - 3 ^ n * gridIndex a j

theorem blockLocalCorner_le_width {n k : ℕ} {a : BlockVertex n k} {z : Fin 2 → ℕ}
    (h : cornerInBlockParent a z) (j : Fin 2) : blockLocalCorner a z j ≤ 3 ^ n := by
  have hh := h j
  unfold blockLocalCorner
  omega

theorem blockLocalCorner_add {n k : ℕ} {a : BlockVertex n k} {z : Fin 2 → ℕ}
    (h : cornerInBlockParent a z) (j : Fin 2) : 3 ^ n * gridIndex a j + blockLocalCorner a z j = z j := by
  exact Nat.add_sub_of_le (h j).1

theorem blockParent_of_incident_child_corner {n k : ℕ} {a : BlockVertex n k} {b : Vertex n}
    {z : Fin 2 → ℕ} (h : blockChildEquiv n k (a,b) ∈ cornerIncidentCells ((k+1)*n) z) :
    cornerInBlockParent a z ∧ b ∈ cornerIncidentCells n (blockLocalCorner a z) := by
  have h' (j : Fin 2) := mem_cornerIncidentCells.mp h j
  have hj (j : Fin 2) : gridIndex b j < 3 ^ n := by
    fin_cases j
    · exact b.val.1.isLt
    · exact b.val.2.isLt
  constructor
  · intro j
    have hh := h' j
    rw [gridIndex_blockChildEquiv] at hh
    have hB := hj j
    omega
  · apply mem_cornerIncidentCells.mpr
    intro j
    have hh := h' j
    rw [gridIndex_blockChildEquiv] at hh
    unfold blockLocalCorner
    omega

theorem blockLocalCorner_same_or_endpoints {n k : ℕ} {a b : BlockVertex n k} {z : Fin 2 → ℕ}
    (ha : cornerInBlockParent a z) (hb : cornerInBlockParent b z) (j : Fin 2) :
    (gridIndex a j = gridIndex b j ∧ blockLocalCorner a z j = blockLocalCorner b z j) ∨
    (gridIndex a j + 1 = gridIndex b j ∧ blockLocalCorner a z j = 3 ^ n ∧ blockLocalCorner b z j = 0) ∨
    (gridIndex b j + 1 = gridIndex a j ∧ blockLocalCorner b z j = 3 ^ n ∧ blockLocalCorner a z j = 0) := by
  let B := 3 ^ n
  let x := gridIndex a j
  let y := gridIndex b j
  let t := z j
  have hA : B*x ≤ t ∧ t ≤ B*x+B := ha j
  have hB : B*y ≤ t ∧ t ≤ B*y+B := hb j
  have hpos : 0 < B := grid_width_pos n
  have hl : x ≤ y+1 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left B (show y+2 ≤ x by omega)
    rw [Nat.mul_add,Nat.mul_two] at hh
    omega
  have hr : y ≤ x+1 := by
    by_contra! h
    have hh := Nat.mul_le_mul_left B (show x+2 ≤ y by omega)
    rw [Nat.mul_add,Nat.mul_two] at hh
    omega
  change (x=y ∧ t-B*x=t-B*y) ∨
    (x+1=y ∧ t-B*x=B ∧ t-B*y=0) ∨ (y+1=x ∧ t-B*y=B ∧ t-B*x=0)
  obtain he | he | he : x=y ∨ x+1=y ∨ y+1=x := by omega
  · exact Or.inl ⟨he,by rw [he]⟩
  · right
    left
    rw [← he,Nat.mul_add,Nat.mul_one] at hB
    refine ⟨he,by omega,?_⟩
    rw [← he,Nat.mul_add,Nat.mul_one]
    omega
  · right
    right
    rw [← he,Nat.mul_add,Nat.mul_one] at hA
    refine ⟨he,by omega,?_⟩
    rw [← he,Nat.mul_add,Nat.mul_one]
    omega

end AttainmentCarpet
