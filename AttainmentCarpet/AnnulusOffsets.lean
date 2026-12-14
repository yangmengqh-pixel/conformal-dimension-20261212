module

public import AttainmentCarpet.QuadrantBlocks
public import AttainmentCarpet.EnclosingBlockCurrent
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# The fixed outer row of four neighboring depth-two blocks

Each quadrant contains nine cells along its side. The outer row of the
resulting eighteen by eighteen square contains sixty-eight cells.
-/

public section

namespace AttainmentCarpet

/-- Counterclockwise indices of the outer row, starting at the lower left. -/
@[expose] def annulusOffset (i : Fin 68) : ℕ × ℕ :=
  if i.val < 17 then (i.val, 0)
  else if i.val < 34 then (17, i.val - 17)
  else if i.val < 51 then (51 - i.val, 17)
  else (0, 68 - i.val)

theorem annulusOffset_lt (i : Fin 68) :
    (annulusOffset i).1 < 18 ∧ (annulusOffset i).2 < 18 := by
  have h := i.isLt
  unfold annulusOffset
  split_ifs <;> dsimp <;> omega

theorem annulusOffset_boundary : ∀ i : Fin 68,
    (annulusOffset i).1 = 0 ∨ (annulusOffset i).1 = 17 ∨
      (annulusOffset i).2 = 0 ∨ (annulusOffset i).2 = 17 := by
  decide

theorem annulusOffset_injective : Function.Injective annulusOffset := by
  intro i j h
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  unfold annulusOffset at h
  split_ifs at h <;> simp only [Prod.mk.injEq, and_true, true_and] at h <;> omega

/-- The quadrant containing the specified ring cell. -/
@[expose] def annulusQuadrant (i : Fin 68) : Fin 2 × Fin 2 :=
  (⟨(annulusOffset i).1 / 9, by have h := (annulusOffset_lt i).1; omega⟩,
   ⟨(annulusOffset i).2 / 9, by have h := (annulusOffset_lt i).2; omega⟩)

/-- Its address within the quadrant. -/
@[expose] def annulusDigit (i : Fin 68) : Grid 2 :=
  (⟨(annulusOffset i).1 % 9, Nat.mod_lt _ (by decide)⟩,
   ⟨(annulusOffset i).2 % 9, Nat.mod_lt _ (by decide)⟩)

theorem annulusDigit_retained : ∀ i : Fin 68, IsRetained (annulusDigit i) := by
  decide

@[expose] def annulusNext : Fin 68 ≃ Fin 68 := finRotate 68

theorem annulusNext_ne : ∀ i : Fin 68, annulusNext i ≠ i := by
  decide

theorem annulusNext_twice_ne : ∀ i : Fin 68, annulusNext (annulusNext i) ≠ i := by
  decide

/-- The port at which the counterclockwise route enters the indexed block. -/
@[expose] def annulusEntry (i : Fin 68) : SquareSide :=
  if i.val = 0 then .top else if i.val ≤ 17 then .left
  else if i.val ≤ 34 then .bottom else if i.val ≤ 51 then .right else .top

/-- The port at which the counterclockwise route leaves the indexed block. -/
@[expose] def annulusExit (i : Fin 68) : SquareSide :=
  if i.val < 17 then .right else if i.val < 34 then .top
  else if i.val < 51 then .left else .bottom

theorem annulusEntry_ne_exit : ∀ i : Fin 68, annulusEntry i ≠ annulusExit i := by
  decide

theorem annulus_port_step : ∀ i : Fin 68,
    let a := annulusOffset i
    let b := annulusOffset (annulusNext i)
    let s := annulusExit i
    let t := annulusEntry (annulusNext i)
    (s = .right ∧ t = .left ∧ b.1 = a.1 + 1 ∧ b.2 = a.2) ∨
    (s = .top ∧ t = .bottom ∧ b.2 = a.2 + 1 ∧ b.1 = a.1) ∨
    (s = .left ∧ t = .right ∧ a.1 = b.1 + 1 ∧ a.2 = b.2) ∨
    (s = .bottom ∧ t = .top ∧ a.2 = b.2 + 1 ∧ a.1 = b.1) := by
  decide

theorem annulus_other_crossing_at_top : ∀ i : Fin 68,
    i ≠ 8 →
    let a := annulusOffset i
    let b := annulusOffset (annulusNext i)
    ((a.1 + 1 = 9 ∧ b.1 = 9) ∨ (b.1 + 1 = 9 ∧ a.1 = 9)) →
      a.2 = 17 ∧ b.2 = 17 := by
  decide

end AttainmentCarpet
