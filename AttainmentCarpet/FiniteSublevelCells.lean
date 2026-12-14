module

public import AttainmentCarpet.FaceCellSupport
public import AttainmentCarpet.CellBoundaries
public import AttainmentCarpet.GridBallCounting

/-!
# Physical continua from finite dual sublevels

A chain of faces gives a union of connected cell supports. Successive
supports intersect in a cell, and a boundary face meets the perimeter.
-/

public section

open Set Relation

namespace AttainmentCarpet

theorem gridCell_subset_faceCellSupport {n : ℕ} {a : Vertex n} {f : GridFace n}
    (h : CellTouchesFace a f) : gridCellInCarpet a ⊆ faceCellSupport f :=
  fun _ hx ↦ mem_iUnion.mpr ⟨⟨a,h⟩,hx⟩

theorem faceCellSupport_inter_nonempty_of_adj {n : ℕ} {f g : GridFace n}
    (h : (dualFaceGraph n).Adj f g) : (faceCellSupport f ∩ faceCellSupport g).Nonempty := by
  obtain ⟨e,he,hfg⟩ := h
  have ⟨hL,_,hR,_⟩ := cellTouchesFace_left_right ⟨e,he⟩
  have ht : CellTouchesFace e.1 f ∧ CellTouchesFace e.1 g := by
    rcases hfg with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact ⟨(show leftFace e = f from hl) ▸ hL,(show rightFace e = g from hr) ▸ hR⟩
    · exact ⟨(show rightFace e = f from hr) ▸ hR,(show leftFace e = g from hl) ▸ hL⟩
  let x := edgeMidpointInCarpet ⟨e,he⟩
  have hx : x ∈ gridCellInCarpet e.1 := (edgeMidpointInCarpet_mem_cells ⟨e,he⟩).1
  exact ⟨x,gridCell_subset_faceCellSupport ht.1 hx,gridCell_subset_faceCellSupport ht.2 hx⟩

theorem faceCellSupport_inter_perimeter_nonempty {n : ℕ} {f : GridFace n} (hf : f ∈ boundaryFaces n) :
    (faceCellSupport f ∩ gridPerimeterInCarpet (cornerVertex 0)).Nonempty := by
  obtain ⟨z,hz,rfl⟩ := hf
  let w : Plane := WithLp.toLp 2 ![(z.val.1 : ℝ)/(3:ℝ)^n,(z.val.2 : ℝ)/(3:ℝ)^n]
  have hD : 0 < (3 : ℝ)^n := by positivity
  have hX : (3:ℝ)^n*w 0 = z.val.1 := mul_div_cancel₀ _ hD.ne'
  have hY : (3:ℝ)^n*w 1 = z.val.2 := mul_div_cancel₀ _ hD.ne'
  have hside : ∃ j : Fin 2, w j = 0 ∨ w j = 1 := by
    rcases hz with h | h | h | h
    · exact ⟨0,Or.inl (mul_left_cancel₀ hD.ne' (by rw [hX,h,Nat.cast_zero,mul_zero]))⟩
    · exact ⟨0,Or.inr (mul_left_cancel₀ hD.ne' (by rw [hX,h,Nat.cast_pow,Nat.cast_ofNat,mul_one]))⟩
    · exact ⟨1,Or.inl (mul_left_cancel₀ hD.ne' (by rw [hY,h,Nat.cast_zero,mul_zero]))⟩
    · exact ⟨1,Or.inr (mul_left_cancel₀ hD.ne' (by rw [hY,h,Nat.cast_pow,Nat.cast_ofNat,mul_one]))⟩
  have hw : w ∈ outerPerimeter := by
    refine ⟨fun j ↦ ?_,hside⟩
    fin_cases j
    · exact ⟨div_nonneg (Nat.cast_nonneg _) hD.le,(div_le_one hD).mpr (by exact_mod_cast z.property.1)⟩
    · exact ⟨div_nonneg (Nat.cast_nonneg _) hD.le,(div_le_one hD).mpr (by exact_mod_cast z.property.2)⟩
  let x : Carpet := ⟨w,outerPerimeter_subset_carpet hw⟩
  obtain ⟨a,ha⟩ := exists_gridCellInCarpet_mem n x
  have hQ := gridCell_subset_gridSquare a ha
  have hx := mem_gridSquare_iff.mp hQ 0
  have hy := mem_gridSquare_iff.mp hQ 1
  change (gridIndex a 0 : ℝ) ≤ (3:ℝ)^n*w 0 ∧ (3:ℝ)^n*w 0 ≤ (gridIndex a 0 : ℝ)+1 at hx
  change (gridIndex a 1 : ℝ) ≤ (3:ℝ)^n*w 1 ∧ (3:ℝ)^n*w 1 ≤ (gridIndex a 1 : ℝ)+1 at hy
  rw [hX] at hx
  rw [hY] at hy
  have ht : CellTouchesCorner a z :=
    ⟨by exact_mod_cast hx.1,by exact_mod_cast hx.2,by exact_mod_cast hy.1,by exact_mod_cast hy.2⟩
  refine ⟨x,gridCell_subset_faceCellSupport ⟨z,ht,rfl⟩ ha,?_⟩
  change w ∈ gridPerimeter (cornerVertex 0)
  rw [gridPerimeter,gridMap_depth_zero,image_id]
  exact hw

theorem exists_preconnected_union_of_sublevelReachable {n : ℕ} {g : GridFace n → ℝ}
    {a b : GridFace n} (h : (dualFaceGraph n).SublevelReachable g a b) :
    ∃ C : Set Carpet, IsCompact C ∧ IsPreconnected C ∧ faceCellSupport a ⊆ C ∧ faceCellSupport b ⊆ C ∧
      ∀ x ∈ C, ∃ f : GridFace n, g f ≤ g a ∧ x ∈ faceCellSupport f := by
  unfold FaceGraph.SublevelReachable at h
  induction h with
  | refl => exact ⟨faceCellSupport a,isCompact_faceCellSupport a,isPreconnected_faceCellSupport a,
      Subset.rfl,Subset.rfl,fun x hx ↦ ⟨a,le_rfl,hx⟩⟩
  | @tail u v _ huv ih =>
    obtain ⟨C,hC,hConn,ha,hu,hlevel⟩ := ih
    have hmeet : (C ∩ faceCellSupport v).Nonempty := by
      obtain ⟨x,hx,hx'⟩ := faceCellSupport_inter_nonempty_of_adj huv.1
      exact ⟨x,hu hx,hx'⟩
    refine ⟨C ∪ faceCellSupport v,hC.union (isCompact_faceCellSupport v),
      hConn.union' hmeet (isPreconnected_faceCellSupport v),ha.trans subset_union_left,subset_union_right,?_⟩
    rintro x (hx | hx)
    · exact hlevel x hx
    · exact ⟨v,huv.2,hx⟩

theorem exists_finite_sublevel_cells {n : ℕ} {g : GridFace n → ℝ} {a b : GridFace n}
    (hb : b ∈ boundaryFaces n) (h : (dualFaceGraph n).SublevelReachable g a b) :
    ∃ C : Set Carpet, IsCompact C ∧ IsPreconnected C ∧ faceCellSupport a ⊆ C ∧
      (C ∩ gridPerimeterInCarpet (cornerVertex 0)).Nonempty ∧
      ∀ x ∈ C, ∃ f : GridFace n, g f ≤ g a ∧ x ∈ faceCellSupport f := by
  obtain ⟨C,hC,hConn,ha,hbc,hlevel⟩ := exists_preconnected_union_of_sublevelReachable h
  obtain ⟨x,hx,hp⟩ := faceCellSupport_inter_perimeter_nonempty hb
  exact ⟨C,hC,hConn,ha,⟨x,hbc hx,hp⟩,hlevel⟩

end AttainmentCarpet
