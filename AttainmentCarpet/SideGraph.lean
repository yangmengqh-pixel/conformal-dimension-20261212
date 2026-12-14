module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fintype.Prod

/-!
# The finite side-adjacency graphs

The graph at depth `n` has the retained grid squares as vertices and
one edge per full side adjacency. Currents use rightward or upward orientations.
-/

public section

open scoped BigOperators

namespace AttainmentCarpet

/-- A pair of horizontal and vertical integer indices at depth `n`. -/
abbrev Grid (n : ℕ) := Fin (3 ^ n) × Fin (3 ^ n)

/-- All ternary digit pairs of a grid square avoid the deleted center. -/
@[expose] def IsRetained {n : ℕ} (a : Grid n) : Prop :=
  ∀ k : Fin n, ¬ (a.1.val / 3 ^ k.val % 3 = 1 ∧ a.2.val / 3 ^ k.val % 3 = 1)

instance {n : ℕ} (a : Grid n) : Decidable (IsRetained a) :=
  inferInstanceAs (Decidable (∀ k : Fin n,
    ¬ (a.1.val / 3 ^ k.val % 3 = 1 ∧ a.2.val / 3 ^ k.val % 3 = 1)))

/-- A retained square at depth `n`. -/
abbrev Vertex (n : ℕ) := {a : Grid n // IsRetained a}

/-- The head is immediately right of or above the tail. -/
@[expose] def IsSideEdge {n : ℕ} (a b : Vertex n) : Prop :=
  (b.val.1.val = a.val.1.val + 1 ∧ b.val.2 = a.val.2) ∨
    (b.val.2.val = a.val.2.val + 1 ∧ b.val.1 = a.val.1)

instance {n : ℕ} (a b : Vertex n) : Decidable (IsSideEdge a b) :=
  inferInstanceAs (Decidable
    ((b.val.1.val = a.val.1.val + 1 ∧ b.val.2 = a.val.2) ∨
      (b.val.2.val = a.val.2.val + 1 ∧ b.val.1 = a.val.1)))

/-- Each positive-direction edge occurs once. -/
@[expose] def edges (n : ℕ) : Finset (Vertex n × Vertex n) :=
  Finset.univ.filter fun e ↦ IsSideEdge e.1 e.2

/-- The unweighted energy in the sum-once convention. -/
@[expose] noncomputable def voltageEnergy {n : ℕ} (p : ℝ) (h : Vertex n → ℝ) : ℝ :=
  ∑ e ∈ edges n, |h e.2 - h e.1| ^ p

/-- The boundary values on the entire left and right columns. -/
@[expose] def HasElectrodeValues {n : ℕ} (h : Vertex n → ℝ) : Prop :=
  (∀ a : Vertex n, a.val.1.val = 0 → h a = 0) ∧
    (∀ a : Vertex n, a.val.1.val + 1 = 3 ^ n → h a = 1)

/-- The infimum of the energies with the opposing electrode values. Its attainment
is a separate result of finite-dimensional minimization. -/
@[expose] noncomputable def oppositeColumnCapacity (n : ℕ) (p : ℝ) : ℝ :=
  sInf {E | ∃ h : Vertex n → ℝ, HasElectrodeValues h ∧ voltageEnergy p h = E}

end AttainmentCarpet
