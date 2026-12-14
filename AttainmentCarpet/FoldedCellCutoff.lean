module

public import AttainmentCarpet.FoldedFineEdges
public import AttainmentCarpet.WeightedCellSelection

/-!
# A folded voltage cutoff on a cluster of nine blocks

The cutoff equals zero in the middle block and one outside its neighbors.
A horizontal and a vertical cutoff are combined by the maximum. Across
coarse boundaries the side values match exactly.
-/

public section

open Set

namespace AttainmentCarpet

/-- Use the horizontal electrode voltage along the indicated axis. -/
@[expose] def axisVoltage {m : ℕ} (H : Vertex m → ℝ) (i : Fin 2) (u : Vertex m) : ℝ :=
  if i = 0 then H u else H (diagonalReflection u)

theorem axisVoltage_range {m : ℕ} {H : Vertex m → ℝ}
    (hH : ∀ u, H u ∈ Icc (0:ℝ) 1) (i : Fin 2) (u : Vertex m) :
    axisVoltage H i u ∈ Icc (0:ℝ) 1 := by
  by_cases h : i = 0
  · simpa only [axisVoltage, ite_eq_left h] using hH u
  · simpa only [axisVoltage, ite_eq_right h] using hH (diagonalReflection u)

theorem axisVoltage_zero {m : ℕ} {H : Vertex m → ℝ} (hH : HasElectrodeValues H)
    (i : Fin 2) (u : Vertex m) (hu : gridIndex u i = 0) : axisVoltage H i u = 0 := by
  fin_cases i
  · exact hH.1 u hu
  · exact hH.1 (diagonalReflection u) hu

theorem axisVoltage_one {m : ℕ} {H : Vertex m → ℝ} (hH : HasElectrodeValues H)
    (i : Fin 2) (u : Vertex m) (hu : gridIndex u i+1 = 3^m) : axisVoltage H i u = 1 := by
  fin_cases i
  · exact hH.2 u hu
  · exact hH.2 (diagonalReflection u) hu

/-- The electrode voltage in the original coordinate direction within a block. -/
@[expose] noncomputable def forwardFineVoltage {k m : ℕ} (H : Vertex m → ℝ) (i : Fin 2)
    (u : Vertex (k+m)) : ℝ :=
  let v := axisVoltage H i (foldedFineVertex u)
  if gridIndex (fineBlockPrefix u) i % 2 = 0 then v else 1-v

theorem forwardFineVoltage_range {k m : ℕ} {H : Vertex m → ℝ}
    (hH : ∀ u, H u ∈ Icc (0:ℝ) 1) (i : Fin 2) (u : Vertex (k+m)) :
    forwardFineVoltage H i u ∈ Icc (0:ℝ) 1 := by
  have hh := axisVoltage_range hH i (foldedFineVertex u)
  unfold forwardFineVoltage
  split
  · exact hh
  · exact ⟨sub_nonneg.mpr hh.2, sub_le_self _ hh.1⟩

theorem forwardFineVoltage_zero {k m : ℕ} {H : Vertex m → ℝ} (hH : HasElectrodeValues H)
    (i : Fin 2) (u : Vertex (k+m)) (hu : gridIndex (fineBlockSuffix u) i = 0) :
    forwardFineVoltage H i u = 0 := by
  by_cases he : gridIndex (fineBlockPrefix u) i % 2 = 0
  · rw [forwardFineVoltage,ite_eq_left he]
    apply axisVoltage_zero hH
    rw [gridIndex_foldedFineVertex,alternatingIndex,ite_eq_left he]
    exact hu
  · rw [forwardFineVoltage,ite_eq_right he]
    have h : gridIndex (foldedFineVertex u) i+1 = 3^m := by
      rw [gridIndex_foldedFineVertex,alternatingIndex,ite_eq_right he,Fin.val_rev]
      change 3^m-(gridIndex (fineBlockSuffix u) i+1)+1 = _
      rw [hu]
      have hp := grid_width_pos m
      omega
    rw [axisVoltage_one hH i _ h, sub_self]

theorem forwardFineVoltage_one {k m : ℕ} {H : Vertex m → ℝ} (hH : HasElectrodeValues H)
    (i : Fin 2) (u : Vertex (k+m)) (hu : gridIndex (fineBlockSuffix u) i+1 = 3^m) :
    forwardFineVoltage H i u = 1 := by
  by_cases he : gridIndex (fineBlockPrefix u) i % 2 = 0
  · rw [forwardFineVoltage,ite_eq_left he]
    apply axisVoltage_one hH
    rw [gridIndex_foldedFineVertex,alternatingIndex,ite_eq_left he]
    exact hu
  · rw [forwardFineVoltage,ite_eq_right he]
    have h : gridIndex (foldedFineVertex u) i = 0 := by
      rw [gridIndex_foldedFineVertex,alternatingIndex,ite_eq_right he,Fin.val_rev]
      change 3^m-(gridIndex (fineBlockSuffix u) i+1) = _
      rw [hu,Nat.sub_self]
    rw [axisVoltage_zero hH i _ h,sub_zero]

/-- One coordinate of the cutoff. The fine electrode voltage runs from
zero at the middle block to one at the outer edge of each adjacent block. -/
@[expose] noncomputable def foldedAxisCutoff {k m : ℕ} (H : Vertex m → ℝ) (a : Vertex k)
    (i : Fin 2) (u : Vertex (k+m)) : ℝ :=
  let b := gridIndex (fineBlockPrefix u) i
  let c := gridIndex a i
  if b = c then 0
  else if b+1 = c then 1-forwardFineVoltage H i u
  else if c+1 = b then forwardFineVoltage H i u
  else 1

theorem foldedAxisCutoff_range {k m : ℕ} {H : Vertex m → ℝ}
    (hH : ∀ u, H u ∈ Icc (0:ℝ) 1) (a : Vertex k) (i : Fin 2) (u : Vertex (k+m)) :
    foldedAxisCutoff H a i u ∈ Icc (0:ℝ) 1 := by
  have hh := forwardFineVoltage_range hH i u
  dsimp only [foldedAxisCutoff]
  split
  · exact ⟨le_rfl,zero_le_one⟩
  · split
    · exact ⟨sub_nonneg.mpr hh.2, sub_le_self _ hh.1⟩
    · split
      · exact hh
      · exact ⟨zero_le_one,le_rfl⟩

theorem foldedAxisCutoff_low {k m : ℕ} {H : Vertex m → ℝ} (hH : HasElectrodeValues H)
    (a : Vertex k) (i : Fin 2) (u : Vertex (k+m)) (hu : gridIndex (fineBlockSuffix u) i = 0) :
    foldedAxisCutoff H a i u =
      if gridIndex (fineBlockPrefix u) i = gridIndex a i ∨
        gridIndex (fineBlockPrefix u) i = gridIndex a i+1 then 0 else 1 := by
  dsimp only [foldedAxisCutoff]
  rw [forwardFineVoltage_zero hH i u hu,sub_zero]
  split <;> rename_i h
  · simp [h]
  · split <;> rename_i hh
    · have h' : gridIndex (fineBlockPrefix u) i ≠ gridIndex a i+1 := by omega
      simp [h,h']
    · by_cases h' : gridIndex a i+1 = gridIndex (fineBlockPrefix u) i
      · simp [h',h]
      · simp [h,h',Ne.symm h']

theorem foldedAxisCutoff_high {k m : ℕ} {H : Vertex m → ℝ} (hH : HasElectrodeValues H)
    (a : Vertex k) (i : Fin 2) (u : Vertex (k+m)) (hu : gridIndex (fineBlockSuffix u) i+1 = 3^m) :
    foldedAxisCutoff H a i u =
      if gridIndex (fineBlockPrefix u) i = gridIndex a i ∨
        gridIndex (fineBlockPrefix u) i+1 = gridIndex a i then 0 else 1 := by
  dsimp only [foldedAxisCutoff]
  rw [forwardFineVoltage_one hH i u hu,sub_self]
  by_cases h : gridIndex (fineBlockPrefix u) i = gridIndex a i
  · simp [h]
  · by_cases h' : gridIndex (fineBlockPrefix u) i+1 = gridIndex a i <;> simp [h,h']

theorem foldedAxisCutoff_eq_of_fold_eq {k m : ℕ} {H : Vertex m → ℝ}
    (a : Vertex k) (i : Fin 2) {u v : Vertex (k+m)}
    (h : gridIndex (fineBlockPrefix u) i = gridIndex (fineBlockPrefix v) i)
    (hf : foldedFineVertex u = foldedFineVertex v) :
    foldedAxisCutoff H a i u = foldedAxisCutoff H a i v := by
  rw [foldedAxisCutoff, foldedAxisCutoff, forwardFineVoltage, forwardFineVoltage, h, hf]

theorem foldedAxisCutoff_abs_sub_le {k m : ℕ} {H : Vertex m → ℝ}
    (a : Vertex k) (i : Fin 2) {u v : Vertex (k+m)}
    (h : fineBlockPrefix v = fineBlockPrefix u) :
    |foldedAxisCutoff H a i v-foldedAxisCutoff H a i u| ≤
      |axisVoltage H i (foldedFineVertex v)-axisVoltage H i (foldedFineVertex u)| := by
  dsimp only [foldedAxisCutoff,forwardFineVoltage]
  rw [h]
  split
  · simp
  · split
    · rw [sub_sub_sub_cancel_left]
      split
      · rw [abs_sub_comm]
      · rw [sub_sub_sub_cancel_left]
    · split
      · split
        · exact le_rfl
        · rw [sub_sub_sub_cancel_left,abs_sub_comm]
      · simp

/-- A voltage equal to zero on the target block and one beyond the adjacent blocks. -/
@[expose] noncomputable def foldedCellCutoff {k m : ℕ} (H : Vertex m → ℝ)
    (a : Vertex k) (u : Vertex (k+m)) : ℝ :=
  max (foldedAxisCutoff H a 0 u) (foldedAxisCutoff H a 1 u)

theorem foldedCellCutoff_center {k m : ℕ} (H : Vertex m → ℝ) (a : Vertex k) (u : Vertex (k+m))
    (hu : fineBlockPrefix u = a) : foldedCellCutoff H a u = 0 := by
  simp only [foldedCellCutoff,foldedAxisCutoff,hu,ite_true,max_self]

theorem foldedCellCutoff_exterior {k m : ℕ} {H : Vertex m → ℝ}
    (hH : ∀ u, H u ∈ Icc (0:ℝ) 1) (a : Vertex k) (u : Vertex (k+m))
    (hu : fineBlockPrefix u ∉ closeGridCells a) : foldedCellCutoff H a u = 1 := by
  rw [mem_closeGridCells] at hu
  push Not at hu
  obtain ⟨i,hi⟩ := hu
  have he : foldedAxisCutoff H a i u = 1 := by
    have h₀ : gridIndex (fineBlockPrefix u) i ≠ gridIndex a i := by omega
    have h₁ : gridIndex (fineBlockPrefix u) i+1 ≠ gridIndex a i := by omega
    have h₂ : gridIndex a i+1 ≠ gridIndex (fineBlockPrefix u) i := by omega
    simp only [foldedAxisCutoff, ite_eq_right h₀, ite_eq_right h₁, ite_eq_right h₂]
  fin_cases i
  · change foldedAxisCutoff H a 0 u = 1 at he
    rw [foldedCellCutoff,he,max_eq_left (foldedAxisCutoff_range hH a 1 u).2]
  · change foldedAxisCutoff H a 1 u = 1 at he
    rw [foldedCellCutoff,he,max_eq_right (foldedAxisCutoff_range hH a 0 u).2]

theorem foldedCellCutoff_eq_across_block_boundary {k m : ℕ} {H : Vertex m → ℝ}
    (hH : HasElectrodeValues H) (a : Vertex k) {u v : Vertex (k+m)} (i : Fin 2)
    (hstep : gridIndex (fineBlockPrefix v) i = gridIndex (fineBlockPrefix u) i+1)
    (hother : ∀ j, j ≠ i → gridIndex (fineBlockPrefix v) j = gridIndex (fineBlockPrefix u) j)
    (hu : gridIndex (fineBlockSuffix u) i+1 = 3^m)
    (hv : gridIndex (fineBlockSuffix v) i = 0)
    (hf : foldedFineVertex u = foldedFineVertex v) : foldedCellCutoff H a v = foldedCellCutoff H a u := by
  have hAxis (j : Fin 2) : foldedAxisCutoff H a j v = foldedAxisCutoff H a j u := by
    by_cases hj : j = i
    · subst j
      rw [foldedAxisCutoff_high hH a i u hu, foldedAxisCutoff_low hH a i v hv,hstep]
      have he : (gridIndex (fineBlockPrefix u) i+1 = gridIndex a i ∨
          gridIndex (fineBlockPrefix u) i+1 = gridIndex a i+1) =
          (gridIndex (fineBlockPrefix u) i = gridIndex a i ∨
           gridIndex (fineBlockPrefix u) i+1 = gridIndex a i) := by
        apply propext
        omega
      simp only [he]
    · exact foldedAxisCutoff_eq_of_fold_eq a j (hother j hj) hf.symm
  simp only [foldedCellCutoff,hAxis]

end AttainmentCarpet
