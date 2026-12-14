module

public import AttainmentCarpet.FineGridFolding
public import AttainmentCarpet.VertexModulus

/-!
# Effect of folding on a fine side edge
-/

public section

open Function

namespace AttainmentCarpet

theorem gridIndex_lt_pow {n : ℕ} (a : Vertex n) (i : Fin 2) : gridIndex a i < 3 ^ n := by
  fin_cases i
  · exact a.val.1.isLt
  · exact a.val.2.isLt

theorem eq_of_all_gridIndex_eq {n : ℕ} {a b : Vertex n}
    (h : ∀ i, gridIndex a i = gridIndex b i) : a = b :=
  Subtype.ext (Prod.ext (Fin.ext (h 0)) (Fin.ext (h 1)))

theorem exists_step_axis {n : ℕ} {u v : Vertex n} (h : IsSideEdge u v) :
    ∃ i : Fin 2, gridIndex v i = gridIndex u i + 1 ∧
      ∀ j : Fin 2, j ≠ i → gridIndex v j = gridIndex u j := by
  rcases h with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · refine ⟨0,hx,fun j hj ↦ ?_⟩
    fin_cases j
    · exact (hj rfl).elim
    · exact congrArg Fin.val hy
  · refine ⟨1,hy,fun j hj ↦ ?_⟩
    fin_cases j
    · exact congrArg Fin.val hx
    · exact (hj rfl).elim

theorem isSideEdge_of_axis_step {n : ℕ} {u v : Vertex n} (i : Fin 2)
    (h : gridIndex v i = gridIndex u i + 1)
    (h' : ∀ j : Fin 2, j ≠ i → gridIndex v j = gridIndex u j) :
    IsSideEdge u v := by
  fin_cases i
  · exact Or.inl ⟨h,Fin.ext (h' 1 (by decide))⟩
  · exact Or.inr ⟨h,Fin.ext (h' 0 (by decide))⟩

@[expose] def coordFin {n : ℕ} (a : Vertex n) (i : Fin 2) : Fin (3^n) :=
  ⟨gridIndex a i,gridIndex_lt_pow a i⟩

theorem gridIndex_foldedFineVertex {k m : ℕ} (u : Vertex (k+m)) (i : Fin 2) :
    gridIndex (foldedFineVertex u) i =
      (alternatingIndex (gridIndex (fineBlockPrefix u) i) (coordFin (fineBlockSuffix u) i)).val := by
  fin_cases i <;> rfl

theorem fineSideEdge_fold {k m : ℕ} {u v : Vertex (k+m)} (h : IsSideEdge u v) :
    (fineBlockPrefix v = fineBlockPrefix u ∧ (sideGraph m).Adj (foldedFineVertex u) (foldedFineVertex v)) ∨
    (∃ i : Fin 2,
      gridIndex (fineBlockPrefix v) i = gridIndex (fineBlockPrefix u) i + 1 ∧
      (∀ j, j ≠ i → gridIndex (fineBlockPrefix v) j = gridIndex (fineBlockPrefix u) j) ∧
      gridIndex (fineBlockSuffix u) i + 1 = 3 ^ m ∧ gridIndex (fineBlockSuffix v) i = 0 ∧
      foldedFineVertex u = foldedFineVertex v) := by
  obtain ⟨i,hi,hj⟩ := exists_step_axis h
  have hp (j : Fin 2) (hj' : j ≠ i) :
      gridIndex (fineBlockPrefix v) j = gridIndex (fineBlockPrefix u) j := by
    rw [gridIndex_fineBlockPrefix,gridIndex_fineBlockPrefix,hj j hj']
  have hs (j : Fin 2) (hj' : j ≠ i) :
      gridIndex (fineBlockSuffix v) j = gridIndex (fineBlockSuffix u) j := by
    rw [gridIndex_fineBlockSuffix,gridIndex_fineBlockSuffix,hj j hj']
  have he (j : Fin 2) (hj' : j ≠ i) :
      gridIndex (foldedFineVertex v) j = gridIndex (foldedFineVertex u) j := by
    have hh : coordFin (fineBlockSuffix v) j = coordFin (fineBlockSuffix u) j :=
      Fin.ext (hs j hj')
    rw [gridIndex_foldedFineVertex,gridIndex_foldedFineVertex,hp j hj',hh]
  rcases fineIndex_succ_cases (grid_width_pos m) (gridIndex_lt_pow (fineBlockSuffix u) i)
    (gridIndex_lt_pow (fineBlockSuffix v) i) (gridIndex_fineBlockSplit u i)
    (gridIndex_fineBlockSplit v i) hi with ⟨hpi,hsi⟩ | ⟨hpi,hu,hv⟩
  · have hpe : fineBlockPrefix v = fineBlockPrefix u := eq_of_all_gridIndex_eq fun j ↦ by
      by_cases hj : j = i
      · simpa only [hj] using hpi
      · exact hp j hj
    refine Or.inl ⟨hpe,?_⟩
    have hs' : (coordFin (fineBlockSuffix v) i).val = (coordFin (fineBlockSuffix u) i).val+1 := hsi
    have hh := alternatingIndex_succ_step (gridIndex (fineBlockPrefix u) i) _ _ hs'
    rw [← hpe,← gridIndex_foldedFineVertex] at hh
    have hg : (alternatingIndex (gridIndex (fineBlockPrefix v) i)
        (coordFin (fineBlockSuffix u) i)).val = gridIndex (foldedFineVertex u) i := by
      rw [hpe,gridIndex_foldedFineVertex]
    rw [hg] at hh
    exact hh.imp (fun h ↦ isSideEdge_of_axis_step i h he)
      (fun h ↦ isSideEdge_of_axis_step i h (fun j hj ↦ (he j hj).symm))
  · right
    refine ⟨i,hpi,hp,hu,hv,eq_of_all_gridIndex_eq (fun j ↦ ?_)⟩
    by_cases hj : j = i
    · subst j
      rw [gridIndex_foldedFineVertex,gridIndex_foldedFineVertex,hpi]
      exact congrArg Fin.val (alternatingIndex_boundary (gridIndex (fineBlockPrefix u) i)
        (coordFin (fineBlockSuffix u) i) (coordFin (fineBlockSuffix v) i) hu hv)
    · exact (he j hj).symm

end AttainmentCarpet
