module

public import AttainmentCarpet.HoleBirthGeometry
public import AttainmentCarpet.SubcellEmbedding

/-!
# A hole meeting an open retained cell lies inside it

A hole at the model depth cannot meet the interior of a retained
square. A later hole lies in the interior of its retained birth
parent, which is a descendant of the model cell.
-/

public section

open Set

namespace AttainmentCarpet

theorem MissingBlock.center_perimeter_subset_parent_interior {n : ℕ} (a : Vertex n) :
    (MissingBlock.center a.val).perimeter ⊆ gridCellInterior a := by
  intro x hx j
  obtain ⟨hl,hu,hl',hu',_⟩ := hx
  fin_cases j
  · change (↑(3*a.val.1.val+1 : ℕ) : ℝ) ≤ (3:ℝ)^(n+1)*x.val 0 at hl
    change (3:ℝ)^(n+1)*x.val 0 ≤ (↑(3*a.val.1.val+1 : ℕ) : ℝ)+((1 : ℕ) : ℝ) at hu
    change (a.val.1.val : ℝ) < (3:ℝ)^n*x.val 0 ∧ (3:ℝ)^n*x.val 0 < (a.val.1.val : ℝ)+1
    push_cast at hl hu
    rw [pow_succ] at hl hu
    constructor <;> linarith only [hl,hu]
  · change (↑(3*a.val.2.val+1 : ℕ) : ℝ) ≤ (3:ℝ)^(n+1)*x.val 1 at hl'
    change (3:ℝ)^(n+1)*x.val 1 ≤ (↑(3*a.val.2.val+1 : ℕ) : ℝ)+((1 : ℕ) : ℝ) at hu'
    change (a.val.2.val : ℝ) < (3:ℝ)^n*x.val 1 ∧ (3:ℝ)^n*x.val 1 < (a.val.2.val : ℝ)+1
    push_cast at hl' hu'
    rw [pow_succ] at hl' hu'
    constructor <;> linarith only [hl',hu']

private theorem MissingBlock.no_perimeter_point_in_same_depth_interior {n : ℕ}
    (B : MissingBlock n) (hB : B.Valid) (A : Vertex n) {x : Carpet}
    (hx : x ∈ B.perimeter) (hA : x ∈ gridCellInterior A) : False := by
  obtain ⟨hl,hu,hl',hu',_⟩ := hx
  have hX := hA 0
  have hY := hA 1
  change (A.val.1.val : ℝ) < (3:ℝ)^n*x.val 0 ∧ (3:ℝ)^n*x.val 0 < (A.val.1.val : ℝ)+1 at hX
  change (A.val.2.val : ℝ) < (3:ℝ)^n*x.val 1 ∧ (3:ℝ)^n*x.val 1 < (A.val.2.val : ℝ)+1 at hY
  have h₀ : B.bounds.x < A.val.1.val+1 := by exact_mod_cast hl.trans_lt hX.2
  have h₁ : A.val.1.val < B.bounds.x+B.bounds.width := by exact_mod_cast hX.1.trans_le hu
  have h₂ : B.bounds.y < A.val.2.val+1 := by exact_mod_cast hl'.trans_lt hY.2
  have h₃ : A.val.2.val < B.bounds.y+B.bounds.width := by exact_mod_cast hY.1.trans_le hu'
  have hinside : B.Contains A.val := ⟨by omega,h₁,by omega,h₃⟩
  have h := (missingBlockLabel_eq_some_iff A.val B).mpr ⟨hB,hinside⟩
  rw [(missingBlockLabel_eq_none_iff A.val).mpr A.property] at h
  contradiction

theorem MissingBlock.perimeter_disjoint_gridCellInterior_of_le {n k : ℕ}
    (B : MissingBlock n) (hB : B.Valid) (A : Vertex k) (hn : n ≤ k) :
    Disjoint B.perimeter (gridCellInterior A) := by
  apply Set.disjoint_left.mpr
  intro x hx hA
  exact (B.refineTo hn).no_perimeter_point_in_same_depth_interior (B.refineTo_valid hB hn) A
    ((B.refineTo_perimeter hn).symm ▸ hx) hA

theorem MissingBlock.center_depth_of_meets_interior {k d : ℕ} (A : Vertex k) (a : Vertex d)
    {x : Carpet} (hx : x ∈ (MissingBlock.center a.val).perimeter) (hA : x ∈ gridCellInterior A) :
    k ≤ d := by
  by_contra! h
  exact Set.disjoint_left.mp ((MissingBlock.center a.val).perimeter_disjoint_gridCellInterior_of_le
    a.property A h) hx hA

theorem mem_range_subcellVertex_of_meets_interior {k m : ℕ} (A : Vertex k) (B : Vertex (k+m))
    {x : Carpet} (hA : x ∈ gridCellInterior A) (hB : x ∈ gridCellInCarpet B) :
    B ∈ range (subcellVertex A) := by
  apply (mem_range_subcellVertex_iff A B).mpr
  intro j
  have hlow := hA j
  have hbox := mem_gridSquare_iff.mp (gridCell_subset_gridSquare _ hB) j
  have hD : 0 < (3 : ℝ)^m := by positivity
  have hx : (3:ℝ)^(k+m)*x.val j = (3:ℝ)^m*((3:ℝ)^k*x.val j) := by rw [pow_add]; ring
  have h₀ := mul_lt_mul_of_pos_left hlow.1 hD
  have h₁ := mul_lt_mul_of_pos_left hlow.2 hD
  rw [← hx] at h₀ h₁
  rw [mul_add,mul_one] at h₁
  have hn₀ : 3^m*gridIndex A j < gridIndex B j+1 := by exact_mod_cast h₀.trans_le hbox.2
  have hn₁ : gridIndex B j < 3^m*gridIndex A j+3^m := by exact_mod_cast hbox.1.trans_lt h₁
  exact ⟨by omega,hn₁⟩

theorem gridCellInterior_subcell_subset {k m : ℕ} (A : Vertex k) (a : Vertex m) :
    gridCellInterior (subcellVertex A a) ⊆ gridCellInterior A := by
  intro x hx j
  have hbox := hx j
  have hD : 0 < (3 : ℝ)^m := by positivity
  have hidx : (gridIndex (subcellVertex A a) j : ℝ) = (3:ℝ)^m * gridIndex A j + gridIndex a j := by
    exact_mod_cast gridIndex_subcellVertex A a j
  have hja : gridIndex a j+1 ≤ 3^m := by
    fin_cases j
    · exact a.val.1.isLt
    · exact a.val.2.isLt
  have hja' : (gridIndex a j : ℝ)+1 ≤ (3:ℝ)^m := by exact_mod_cast hja
  have he : (3:ℝ)^(k+m)*x.val j = (3:ℝ)^m*((3:ℝ)^k*x.val j) := by rw [pow_add]; ring
  change _ < (3:ℝ)^(k+m)*x.val j ∧ (3:ℝ)^(k+m)*x.val j < _ at hbox
  rw [hidx,he] at hbox
  refine ⟨(mul_lt_mul_iff_right₀ hD).mp ?_,(mul_lt_mul_iff_right₀ hD).mp ?_⟩
  · exact (le_add_of_nonneg_right (Nat.cast_nonneg _)).trans_lt hbox.1
  · rw [mul_add,mul_one]
    linarith only [hbox.2,hja']

theorem MissingBlock.center_perimeter_subset_of_meets_interior {k d : ℕ} (A : Vertex k) (a : Vertex d)
    {x : Carpet} (hx : x ∈ (MissingBlock.center a.val).perimeter) (hA : x ∈ gridCellInterior A) :
    (MissingBlock.center a.val).perimeter ⊆ gridCellInterior A := by
  have hde := MissingBlock.center_depth_of_meets_interior A a hx hA
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hde
  have hx' := gridCellInterior_subset a (MissingBlock.center_perimeter_subset_parent_interior a hx)
  obtain ⟨b,rfl⟩ := mem_range_subcellVertex_of_meets_interior A a hA hx'
  exact (MissingBlock.center_perimeter_subset_parent_interior _).trans (gridCellInterior_subcell_subset A b)

private theorem MissingBlock.eq_of_common_perimeter_point {n : ℕ} {A B : MissingBlock n}
    (hA : A.Valid) (hB : B.Valid) {x : Carpet} (hx : x ∈ A.perimeter) (hy : x ∈ B.perimeter) :
    A = B := by
  obtain ⟨hAx,hAX,hAy,hAY,_⟩ := hx
  obtain ⟨hBx,hBX,hBy,hBY,_⟩ := hy
  let i := max A.bounds.x B.bounds.x
  let j := max A.bounds.y B.bounds.y
  have hi₀ : i ≤ A.bounds.x+A.bounds.width := by
    apply max_le (Nat.le_add_right _ _)
    exact_mod_cast hBx.trans hAX
  have hi₁ : i ≤ B.bounds.x+B.bounds.width := by
    apply max_le _ (Nat.le_add_right _ _)
    exact_mod_cast hAx.trans hBX
  have hj₀ : j ≤ A.bounds.y+A.bounds.width := by
    apply max_le (Nat.le_add_right _ _)
    exact_mod_cast hBy.trans hAY
  have hj₁ : j ≤ B.bounds.y+B.bounds.width := by
    apply max_le _ (Nat.le_add_right _ _)
    exact_mod_cast hAy.trans hBY
  let z : GridCorner n := ⟨(i,j),hi₀.trans A.bounds_strictly_inside.2.2.1.le,
    hj₀.trans A.bounds_strictly_inside.2.2.2.2.le⟩
  exact missingBlock_eq_of_common_corner hA hB
    (z := z) ⟨le_max_left _ _,hi₀,le_max_left _ _,hj₀⟩ ⟨le_max_right _ _,hi₁,le_max_right _ _,hj₁⟩

theorem MissingBlock.perimeter_eq_of_common_point {n m : ℕ} {A : MissingBlock n} {B : MissingBlock m}
    (hA : A.Valid) (hB : B.Valid) {x : Carpet} (hx : x ∈ A.perimeter) (hy : x ∈ B.perimeter) :
    A.perimeter = B.perimeter := by
  have hn := le_max_left n m
  have hm := le_max_right n m
  have h₀ := A.refineTo_perimeter hn
  have h₁ := B.refineTo_perimeter hm
  have hEq := MissingBlock.eq_of_common_perimeter_point (A.refineTo_valid hA hn) (B.refineTo_valid hB hm)
    (h₀.symm ▸ hx) (h₁.symm ▸ hy)
  exact h₀.symm.trans ((congrArg MissingBlock.perimeter hEq).trans h₁)

end AttainmentCarpet
