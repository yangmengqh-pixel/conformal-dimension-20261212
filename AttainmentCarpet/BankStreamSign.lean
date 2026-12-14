module

public import AttainmentCarpet.AdjacentBankCells
public import AttainmentCarpet.OpenCellConnected

/-!
# The sign of a stream on two adjacent bank cells

The bottom is the part of the peripheral circle in each cell.
The rest contains the connected open model and lies in its closure.
The shared vertical seam forces both cells to have the same sign.
-/

public section

open Set Filter

namespace AttainmentCarpet

namespace MissingBlock

theorem TopBankCell.image_bottom_subset_perimeter {d n : ℕ} {B : MissingBlock d} {hd : d ≤ n}
    {a : Vertex n} (ha : B.TopBankCell hd a) (x : Carpet) (hx : x.val 1 = 0) :
    gridMapOnCarpet a x ∈ B.perimeter := by
  let D := B.refineTo hd
  rw [← B.refineTo_perimeter hd]
  have hD₀ : (0:ℝ) < 3^n := by positivity
  have ha₀ : (D.bounds.x:ℝ) ≤ gridIndex a 0 := by exact_mod_cast ha.1
  have ha₁ : (gridIndex a 0 : ℝ)+1 ≤ (D.bounds.x:ℝ)+D.bounds.width := by exact_mod_cast ha.2.1
  have ha₂ : (gridIndex a 1 : ℝ) = (D.bounds.y:ℝ)+D.bounds.width := by exact_mod_cast ha.2.2
  have ht := (iInter_subset stage 0 x.property) (0 : Fin 2)
  change x.val 0 ∈ Icc (0:ℝ) 1 at ht
  change (D.bounds.x:ℝ) ≤ (3:ℝ)^n*gridMap a x.val 0 ∧
    (3:ℝ)^n*gridMap a x.val 0 ≤ (D.bounds.x:ℝ)+D.bounds.width ∧
    (D.bounds.y:ℝ) ≤ (3:ℝ)^n*gridMap a x.val 1 ∧
    (3:ℝ)^n*gridMap a x.val 1 ≤ (D.bounds.y:ℝ)+D.bounds.width ∧ _
  simp only [gridMap_apply,mul_div_cancel₀ _ hD₀.ne',hx,zero_add,ha₂]
  exact ⟨by linarith only [ht.1,ha₀],by linarith only [ht.2,ha₁],
    le_add_of_nonneg_right (Nat.cast_nonneg _),le_rfl,Or.inr (Or.inr (Or.inr (by
      change (3:ℝ)^n*gridMap a x.val 1 = (D.bounds.y:ℝ)+D.bounds.width
      rw [gridMap_apply,mul_div_cancel₀ _ hD₀.ne',hx,zero_add,ha₂])))⟩

theorem TopBankCell.upper_height_of_mem_perimeter {d n : ℕ} {B : MissingBlock d} {hd : d ≤ n}
    {a : Vertex n} (ha : B.TopBankCell hd a) {x : Carpet} (hx : x ∈ B.perimeter) :
    (3:ℝ)^n*x.val 1 ≤ (gridIndex a 1 : ℝ) := by
  have hh : x ∈ (B.refineTo hd).perimeter := (B.refineTo_perimeter hd).symm ▸ hx
  have he : (gridIndex a 1 : ℝ) = ((B.refineTo hd).bounds.y:ℝ)+(B.refineTo hd).bounds.width := by
    exact_mod_cast ha.2.2
  exact hh.2.2.2.1.trans_eq he.symm

theorem TopBankCell.preimage_perimeter {d n : ℕ} {B : MissingBlock d} {hd : d ≤ n}
    {a : Vertex n} (ha : B.TopBankCell hd a) (x : Carpet) :
    gridMapOnCarpet a x ∈ B.perimeter ↔ x.val 1 = 0 := by
  refine ⟨fun hx ↦ ?_,ha.image_bottom_subset_perimeter x⟩
  have h := ha.upper_height_of_mem_perimeter hx
  change (3:ℝ)^n*gridMap a x.val 1 ≤ _ at h
  rw [gridMap_apply,mul_div_cancel₀ _ (show (3:ℝ)^n ≠ 0 by positivity)] at h
  have h₀ : 0 ≤ x.val 1 := ((iInter_subset stage 0 x.property) (1 : Fin 2)).1
  exact le_antisymm (by linarith only [h]) h₀

theorem TopBankCell.preconnected_off_perimeter {d n : ℕ} {B : MissingBlock d} {hd : d ≤ n}
    {a : Vertex n} (ha : B.TopBankCell hd a) :
    IsPreconnected (gridCellInCarpet a \ B.perimeter) := by
  have hO := isPreconnected_gridCellInterior a
  apply hO.subset_closure (s := gridCellInterior a)
  · intro x hx
    refine ⟨gridCellInterior_subset _ hx,fun hxP ↦ ?_⟩
    exact (hx 1).1.not_ge (ha.upper_height_of_mem_perimeter hxP)
  · exact sdiff_subset.trans (gridCellInCarpet_subset_closure_gridCellInterior a)

end MissingBlock

theorem exists_sign_on_adjacent_top_bank_cells {d n : ℕ} {B : MissingBlock d} {hd : d ≤ n}
    {u v : Vertex n} (hu : B.TopBankCell hd u) (hv : B.TopBankCell hd v)
    (hx : gridIndex v 0 = gridIndex u 0+1) (hy : gridIndex v 1 = gridIndex u 1)
    (S : Carpet → ℝ) (s : ℝ)
    (hS : ContinuousOn S (gridCellInCarpet u ∪ gridCellInCarpet v))
    (hne : ∀ x ∈ (gridCellInCarpet u ∪ gridCellInCarpet v) \ B.perimeter, S x ≠ s) :
    ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ x ∈ (gridCellInCarpet u ∪ gridCellInCarpet v) \ B.perimeter, 0 < ε*(S x-s) := by
  let w := modelLeft ⟨1,⟨zero_le_one,le_rfl⟩⟩
  let z := gridMapOnCarpet v w
  have hzV : z ∈ gridCellInCarpet v := range_gridMapOnCarpet v ▸ mem_range_self w
  have hzU : z ∈ gridCellInCarpet u := by
    change gridMapOnCarpet v (modelLeft ⟨1,⟨zero_le_one,le_rfl⟩⟩) ∈ gridCellInCarpet u
    rw [adjacent_cells_reflected_seam u v hx hy]
    exact range_gridMapOnCarpet u ▸ mem_range_self _
  have hzP : z ∉ B.perimeter := fun hh ↦ one_ne_zero ((hv.preimage_perimeter w).mp hh)
  have hc : IsPreconnected ((gridCellInCarpet u ∪ gridCellInCarpet v) \ B.perimeter) := by
    rw [union_sdiff_distrib]
    exact IsPreconnected.union z ⟨hzU,hzP⟩ ⟨hzV,hzP⟩ hu.preconnected_off_perimeter hv.preconnected_off_perimeter
  let E := (gridCellInCarpet u ∪ gridCellInCarpet v) \ B.perimeter
  have hImg : IsPreconnected (S '' E) := hc.image _ (hS.mono sdiff_subset)
  have hcover : S '' E ⊆ Iio s ∪ Ioi s := by
    rintro _ ⟨x,hx,rfl⟩
    exact lt_or_gt_of_ne (hne x hx)
  have hdis : Disjoint (Iio s) (Ioi s) := Set.disjoint_left.mpr fun _ hl hh ↦ lt_asymm hl hh
  rcases hImg.subset_or_subset isOpen_Iio isOpen_Ioi hdis hcover with h | h
  · exact ⟨-1,Or.inr rfl,fun x hx ↦ by have hh : S x < s := h (mem_image_of_mem S hx); linarith only [hh]⟩
  · exact ⟨1,Or.inl rfl,fun x hx ↦ by rw [one_mul]; exact sub_pos.mpr (h (mem_image_of_mem S hx))⟩

end AttainmentCarpet
