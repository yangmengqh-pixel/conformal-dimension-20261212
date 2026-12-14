module

public import AttainmentCarpet.BankBottomFaces
public import AttainmentCarpet.ModelBoundaryCoordinates
public import AttainmentCarpet.GridBallCounting
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Adjacent cells above a central peripheral top side

The top middle child contains a complete bottom row. Two consecutive
members of that row can be put in any prescribed neighborhood
of a point in the open top side.
-/

public section

open Set Filter
open scoped Topology

namespace AttainmentCarpet

@[expose] def topMiddleDigit : Vertex 1 := ⟨(1,2),by decide⟩

@[expose] def topMiddleChild {d : ℕ} (a : Vertex d) : Vertex (d+1) := subcellVertex a topMiddleDigit

theorem topMiddleChild_bank {d : ℕ} (a : Vertex d) :
    (MissingBlock.center a.val).TopBankCell (le_rfl : d+1 ≤ d+1) (topMiddleChild a) := by
  dsimp only [MissingBlock.TopBankCell,MissingBlock.refineTo]
  rw [Nat.leRecOn_self]
  simp only [topMiddleChild,gridIndex_subcellVertex,MissingBlock.bounds]
  exact ⟨le_rfl,le_rfl,rfl⟩

theorem gridCellInCarpet_iff_mem_gridSquare {n : ℕ} (a : Vertex n) (x : Carpet) :
    x ∈ gridCellInCarpet a ↔ x.val ∈ gridSquare a := by
  change x.val ∈ gridCell a ↔ _
  rw [gridCell_eq_carpet_inter_gridSquare]
  exact ⟨fun h ↦ h.2,fun h ↦ ⟨x.property,h⟩⟩

theorem exists_adjacent_bottom_cells_in_nhds (t : UnitInterval) (ht : t.val < 1)
    {V : Set Carpet} (hV : IsOpen V) (htV : modelBottom t ∈ V) :
    ∃ (m : ℕ) (i j : Fin (3^m)), i.val+1 = j.val ∧
      gridCellInCarpet (SquareSide.bottom.portVertex m i) ⊆ V ∧
      gridCellInCarpet (SquareSide.bottom.portVertex m j) ⊆ V := by
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hV (modelBottom t) htV
  have hlim := tendsto_grid_mesh_zero
  have hsmall : ∀ᶠ m in atTop, ((3:ℝ)^m)⁻¹ < (1-t.val)/2 :=
    hlim.eventually_lt_const (half_pos (sub_pos.mpr ht))
  have hball' : ∀ᶠ m in atTop, 4*((3:ℝ)^m)⁻¹ < ε :=
    (hlim.const_mul (4:ℝ)).eventually_lt_const (by simpa only [mul_zero] using hε)
  obtain ⟨m,hm,hεm⟩ := (hsmall.and hball').exists
  let k := ⌊(3:ℝ)^m*t.val⌋₊
  have h₃ : (0:ℝ) < 3^m := by positivity
  have hlo : (k:ℝ) ≤ (3:ℝ)^m*t.val := Nat.floor_le (mul_nonneg h₃.le t.property.1)
  have hhi : (3:ℝ)^m*t.val < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have h := (div_lt_iff₀ h₃).mp (show (1:ℝ)/3^m < (1-t.val)/2 by simpa only [one_div] using hm)
  have h₁ : k+1 < 3^m := by
    have hh : (k:ℝ)+1 < (3:ℝ)^m := by rw [div_mul_eq_mul_div,mul_comm (1-t.val),mul_sub,mul_one] at h; linarith only [h,hlo]
    exact_mod_cast hh
  let i : Fin (3^m) := ⟨k,(Nat.lt_succ_self _).trans h₁⟩
  let j : Fin (3^m) := ⟨k+1,h₁⟩
  let a := SquareSide.bottom.portVertex m i
  let b := SquareSide.bottom.portVertex m j
  have hA₀ : gridIndex a 0 = k := rfl
  have hA₁ : gridIndex a 1 = 0 := rfl
  have hB₀ : gridIndex b 0 = k+1 := rfl
  have hB₁ : gridIndex b 1 = 0 := rfl
  have htA : modelBottom t ∈ gridCellInCarpet a := by
    apply (gridCellInCarpet_iff_mem_gridSquare a _).mpr (mem_gridSquare_iff.mpr ?_)
    intro d
    fin_cases d
    · change (gridIndex a 0 : ℝ) ≤ (3:ℝ)^m*t.val ∧ (3:ℝ)^m*t.val ≤ (gridIndex a 0 : ℝ)+1
      rw [hA₀]
      exact ⟨hlo,hhi.le⟩
    · change (gridIndex a 1 : ℝ) ≤ (3:ℝ)^m*0 ∧ (3:ℝ)^m*0 ≤ (gridIndex a 1 : ℝ)+1
      simp only [hA₁,Nat.cast_zero,mul_zero,zero_add,le_refl,zero_le_one,and_self]
  let o := modelBottom ⟨0,⟨le_rfl,zero_le_one⟩⟩
  let w := gridMapOnCarpet b o
  have hwB : w ∈ gridCellInCarpet b := range_gridMapOnCarpet b ▸ mem_range_self o
  have hwA : w ∈ gridCellInCarpet a := by
    apply (gridCellInCarpet_iff_mem_gridSquare a w).mpr (mem_gridSquare_iff.mpr ?_)
    intro d
    have hw := mem_gridSquare_iff.mp (gridCell_subset_gridSquare _ hwB)
    fin_cases d
    · change (gridIndex a 0 : ℝ) ≤ (3:ℝ)^m*w.val 0 ∧ (3:ℝ)^m*w.val 0 ≤ (gridIndex a 0 : ℝ)+1
      have hw₀ : (3:ℝ)^m*w.val 0 = k+1 := by
        change (3:ℝ)^m*gridMap b o.val 0 = k+1
        rw [gridMap_apply,mul_div_cancel₀ _ h₃.ne',hB₀,Nat.cast_add,Nat.cast_one]
        exact zero_add _
      rw [hA₀,hw₀]
      exact ⟨le_add_of_nonneg_right zero_le_one,le_rfl⟩
    · change (gridIndex a 1 : ℝ) ≤ (3:ℝ)^m*w.val 1 ∧ (3:ℝ)^m*w.val 1 ≤ (gridIndex a 1 : ℝ)+1
      simpa only [show gridIndex b 1 = gridIndex a 1 from hB₁.trans hA₁.symm] using hw (1 : Fin 2)
  refine ⟨m,i,j,rfl,?_,?_⟩
  · intro x hx
    refine hball (Metric.mem_ball.mpr ?_)
    have h := dist_le_two_mul_gridSide_of_mem_cells hx htA
    linarith only [h,hεm,show 0 ≤ ((3:ℝ)^m)⁻¹ by positivity]
  · intro x hx
    refine hball (Metric.mem_ball.mpr ?_)
    have h₀ := dist_le_two_mul_gridSide_of_mem_cells hx hwB
    have h₁' := dist_le_two_mul_gridSide_of_mem_cells hwA htA
    have htri := dist_triangle x w (modelBottom t)
    linarith only [h₀,h₁',htri,hεm]

theorem exists_adjacent_top_bank_cells {d : ℕ} (a : Vertex d) (t : UnitInterval) (ht : t.val < 1)
    {V : Set Carpet} (hV : IsOpen V) (htV : gridMapOnCarpet (topMiddleChild a) (modelBottom t) ∈ V) :
    ∃ (n : ℕ) (hd : d+1 ≤ n) (u v : Vertex n),
      (MissingBlock.center a.val).TopBankCell hd u ∧ (MissingBlock.center a.val).TopBankCell hd v ∧
      gridIndex v 0 = gridIndex u 0+1 ∧ gridIndex v 1 = gridIndex u 1 ∧
      gridCellInCarpet u ⊆ V ∧ gridCellInCarpet v ⊆ V := by
  let a' := topMiddleChild a
  obtain ⟨m,i,j,hij,hi,hj⟩ := exists_adjacent_bottom_cells_in_nhds t ht
    (hV.preimage (continuous_gridMapOnCarpet a')) htV
  let u := SquareSide.bottom.portVertex m i
  let v := SquareSide.bottom.portVertex m j
  have hu : gridIndex u 1 = 0 := rfl
  have hv : gridIndex v 1 = 0 := rfl
  refine ⟨d+1+m,Nat.le_add_right _ _,subcellVertex a' u,subcellVertex a' v,
    (topMiddleChild_bank a).subcell u hu,(topMiddleChild_bank a).subcell v hv,?_,?_,?_,?_⟩
  · rw [gridIndex_subcellVertex,gridIndex_subcellVertex]
    change 3^m*gridIndex a' 0+j.val = 3^m*gridIndex a' 0+i.val+1
    omega
  · rw [gridIndex_subcellVertex,gridIndex_subcellVertex,hu,hv]
  · rw [← range_gridMapOnCarpet]
    rintro _ ⟨x,rfl⟩
    rw [gridMapOnCarpet_subcellVertex]
    exact hi (range_gridMapOnCarpet u ▸ mem_range_self x)
  · rw [← range_gridMapOnCarpet]
    rintro _ ⟨x,rfl⟩
    rw [gridMapOnCarpet_subcellVertex]
    exact hj (range_gridMapOnCarpet v ▸ mem_range_self x)

end AttainmentCarpet
