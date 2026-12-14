module

public import AttainmentCarpet.CellMetric

/-!
# A descendant of controlled diameter through a specified point

Every cell is covered by its eight children. Follow any address of a point
in the cell until the diameter first falls below the requested threshold.
-/

public section

open Set

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "diamIn[" θ "]" => @Metric.diam Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ)

theorem exists_mem_gridCell_child {n : ℕ} (a : Vertex n) {x : Carpet}
    (hx : x ∈ gridCellInCarpet a) :
    ∃ d : Vertex 1, x ∈ gridCellInCarpet (childVertex a d) := by
  obtain ⟨y, hy, hx⟩ := hx
  have hy' : y ∈ retainedUnion carpet := retainedUnion_carpet.symm ▸ hy
  obtain ⟨d, z, hz, rfl⟩ := mem_iUnion.mp hy'
  refine ⟨digitVertex d, ?_⟩
  change x.val ∈ gridCell (childVertex a (digitVertex d))
  rw [← hx]
  exact ⟨z, hz, by rw [gridMap_childVertex, Function.comp_apply, vertexDigit_digitVertex]⟩

/-- Every point of a cell lies in a descendant just below any specified
positive diameter threshold smaller than the parent diameter. -/
theorem exists_gridCell_subcell_diam_depth {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ} (a : Vertex n) {x : Carpet},
      x ∈ gridCellInCarpet a → ∀ r : ℝ, 0 < r → r < diamIn[θ] (gridCellInCarpet a) →
      ∃ (m : ℕ) (b : Vertex m), n ≤ m ∧ x ∈ gridCellInCarpet b ∧
        gridCellInCarpet b ⊆ gridCellInCarpet a ∧
        r / B ≤ diamIn[θ] (gridCellInCarpet b) ∧ diamIn[θ] (gridCellInCarpet b) < r := by
  classical
  obtain ⟨B, hB, hchild⟩ := exists_quasisymmetric_parent_diam_le_mul_child hθ
  refine ⟨B, hB, fun {n} a {x} hx r hr hrA ↦ ?_⟩
  let T (i : ℕ) := {b : Vertex (n + i) // x ∈ gridCellInCarpet b ∧
    gridCellInCarpet b ⊆ gridCellInCarpet a}
  let d (i : ℕ) (b : T i) : Vertex 1 := (exists_mem_gridCell_child b.val b.property.1).choose
  let b₀ : T 0 := ⟨a, hx, Subset.rfl⟩
  let next (i : ℕ) (b : T i) : T (i + 1) :=
    ⟨childVertex b.val (d i b), (exists_mem_gridCell_child b.val b.property.1).choose_spec,
      (fun _ hx' ↦ b.property.2 (gridCell_child_subset b.val (d i b) hx'))⟩
  let b : ∀ i, T i := Nat.rec b₀ next
  let D (i : ℕ) := diamIn[θ] (gridCellInCarpet (b i).val)
  have hD (i : ℕ) : D i ≤ B * D (i + 1) := hchild (n + i) (b i).val (d i (b i))
  have hex : ∃ i, D i < r := by
    obtain ⟨i, hi⟩ := exists_uniform_gridCell_diam_lt hθ r hr
    exact ⟨i, hi (n + i) (Nat.le_add_left _ _) (b i).val⟩
  have hj : Nat.find hex ≠ 0 := by
    intro he
    have hs := Nat.find_spec hex
    rw [he] at hs
    exact (not_lt_of_ge hrA.le) hs
  obtain ⟨i, hi⟩ := Nat.exists_eq_succ_of_ne_zero hj
  have hlt : D (i + 1) < r := by
    have h := Nat.find_spec hex
    rwa [hi] at h
  have hi' : i < Nat.find hex := by rw [hi]; exact Nat.lt_succ_self i
  have hge : r ≤ D i := le_of_not_gt (Nat.find_min hex hi')
  exact ⟨n + (i + 1), (b (i + 1)).val, Nat.le_add_right _ _,
    (b (i + 1)).property.1, (b (i + 1)).property.2,
    (div_le_iff₀ hB).mpr (by rw [mul_comm]; exact hge.trans (hD i)), hlt⟩

theorem exists_gridCell_subcell_diam {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ} (a : Vertex n) {x : Carpet},
      x ∈ gridCellInCarpet a → ∀ r : ℝ, 0 < r → r < diamIn[θ] (gridCellInCarpet a) →
      ∃ (m : ℕ) (b : Vertex m), x ∈ gridCellInCarpet b ∧
        gridCellInCarpet b ⊆ gridCellInCarpet a ∧
        r / B ≤ diamIn[θ] (gridCellInCarpet b) ∧ diamIn[θ] (gridCellInCarpet b) < r := by
  obtain ⟨B,hB,h⟩ := exists_gridCell_subcell_diam_depth hθ
  refine ⟨B,hB, fun {n} a {x} hx r hr hrd ↦ ?_⟩
  obtain ⟨m,b,_,hb⟩ := h a hx r hr hrd
  exact ⟨m,b,hb⟩

end AttainmentCarpet
