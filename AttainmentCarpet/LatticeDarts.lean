module

public import AttainmentCarpet.GridStream
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Oriented lattice edges, including edges drawn inside a deleted square

Directions use the lower integer endpoint as the coordinate. The
discrete divergence of one dart is one at its tail and minus one at
its head.
-/

public section

namespace AttainmentCarpet

/-- An oriented unit segment between lattice cell centers. -/
inductive LatticeDart where
  | east (x y : ℕ)
  | north (x y : ℕ)
  | west (x y : ℕ)
  | south (x y : ℕ)

namespace LatticeDart

@[expose] def tail : LatticeDart → ℕ × ℕ
  | .east x y | .north x y => (x, y)
  | .west x y => (x + 1, y)
  | .south x y => (x, y + 1)

@[expose] def head : LatticeDart → ℕ × ℕ
  | .east x y => (x + 1, y)
  | .north x y => (x, y + 1)
  | .west x y | .south x y => (x, y)

/-- Signed intersection with the upward dual unit segment. -/
@[expose] def horizontal : LatticeDart → ℕ → ℕ → ℝ
  | .east x y, i, j => if i = x + 1 ∧ j = y then 1 else 0
  | .west x y, i, j => if i = x + 1 ∧ j = y then -1 else 0
  | _, _, _ => 0

/-- Signed current through the rightward dual unit segment. -/
@[expose] def vertical : LatticeDart → ℕ → ℕ → ℝ
  | .north x y, i, j => if j = y + 1 ∧ i = x then 1 else 0
  | .south x y, i, j => if j = y + 1 ∧ i = x then -1 else 0
  | _, _, _ => 0

theorem divergence (d : LatticeDart) (i j : ℕ) :
    d.horizontal (i + 1) j - d.horizontal i j +
      (d.vertical i (j + 1) - d.vertical i j) =
    (if d.tail = (i, j) then (1 : ℝ) else 0) - (if d.head = (i, j) then 1 else 0) := by
  cases d <;> simp only [horizontal, vertical, head, tail, Prod.mk.injEq]
  all_goals split_ifs <;> norm_num <;> omega

theorem horizontal_zero_on_side (d : LatticeDart) {w i j : ℕ}
    (ht : d.tail.1 < w) (hh : d.head.1 < w) (hi : i = 0 ∨ i = w) :
    d.horizontal i j = 0 := by
  cases d <;> dsimp only [horizontal, tail, head] at *
  all_goals (apply ite_eq_right; intro h; exact (by omega : False))

theorem vertical_zero_on_side (d : LatticeDart) {h i j : ℕ}
    (ht : d.tail.2 < h) (hh : d.head.2 < h) (hj : j = 0 ∨ j = h) :
    d.vertical i j = 0 := by
  cases d <;> dsimp only [vertical, tail, head] at *
  all_goals (apply ite_eq_right; intro h; exact (by omega : False))

theorem incident_steps_zero_of_not_endpoint (d : LatticeDart) (i j : ℕ)
    (ht : d.tail ≠ (i, j)) (hh : d.head ≠ (i, j)) :
    d.horizontal i j = 0 ∧ d.horizontal (i + 1) j = 0 ∧
      d.vertical i j = 0 ∧ d.vertical i (j + 1) = 0 := by
  cases d <;> simp only [horizontal, vertical, tail, head, ne_eq, Prod.mk.injEq] at *
  all_goals split_ifs <;> norm_num <;> omega

theorem exists_of_neighbors {a b : ℕ × ℕ}
    (h : (b.1 = a.1 + 1 ∧ b.2 = a.2) ∨ (b.2 = a.2 + 1 ∧ b.1 = a.1) ∨
      (a.1 = b.1 + 1 ∧ a.2 = b.2) ∨ (a.2 = b.2 + 1 ∧ a.1 = b.1)) :
    ∃ d : LatticeDart, d.tail = a ∧ d.head = b := by
  rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact ⟨.east a.1 a.2, rfl, Prod.ext hx.symm hy.symm⟩
  · exact ⟨.north a.1 a.2, rfl, Prod.ext hx.symm hy.symm⟩
  · exact ⟨.west b.1 b.2, Prod.ext hx.symm hy.symm, rfl⟩
  · exact ⟨.south b.1 b.2, Prod.ext hx.symm hy.symm, rfl⟩

end LatticeDart
end AttainmentCarpet
