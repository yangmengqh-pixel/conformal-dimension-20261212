module

public import AttainmentCarpet.CornerExtensionAgreement
public import AttainmentCarpet.BlockAddresses

/-!
# Ranges of iterated corner values

Extending the corner assignment preserves every parent interval. In a
descendant the width is bounded by the parent's width multiplied by the
product of the child weights along its suffix.
-/

public section

open Set

namespace AttainmentCarpet

/-- The least of the four supplied corner values. -/
noncomputable def cornerMinimum (c : Fin 2 → Fin 2 → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun z : Fin 2 × Fin 2 ↦ c z.1 z.2)

/-- The greatest of the four supplied corner values. -/
noncomputable def cornerMaximum (c : Fin 2 → Fin 2 → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun z : Fin 2 × Fin 2 ↦ c z.1 z.2)

/-- The closed interval spanned by the four supplied corner values. -/
@[expose] noncomputable def cornerRange (c : Fin 2 → Fin 2 → ℝ) : Set ℝ :=
  Icc (cornerMinimum c) (cornerMaximum c)

theorem mem_cornerRange (c : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) : c i j ∈ cornerRange c :=
  ⟨Finset.inf'_le (fun z : Fin 2 × Fin 2 ↦ c z.1 z.2) (Finset.mem_univ (i,j)),
    Finset.le_sup' (fun z : Fin 2 × Fin 2 ↦ c z.1 z.2) (Finset.mem_univ (i,j))⟩

theorem cornerRange_width_nonneg (c : Fin 2 → Fin 2 → ℝ) : 0 ≤ cornerMaximum c - cornerMinimum c :=
  sub_nonneg.mpr ((mem_cornerRange c 0 0).1.trans (mem_cornerRange c 0 0).2)

theorem cornerRange_subset_Icc {c : Fin 2 → Fin 2 → ℝ} {a b : ℝ}
    (h : ∀ i j, c i j ∈ Icc a b) : cornerRange c ⊆ Icc a b :=
  Icc_subset_Icc (Finset.le_inf' Finset.univ_nonempty _ fun z _ ↦ (h z.1 z.2).1)
    (Finset.sup'_le Finset.univ_nonempty _ fun z _ ↦ (h z.1 z.2).2)

theorem cornerRange_width_le {c : Fin 2 → Fin 2 → ℝ} {R : ℝ}
    (h : ∀ i j u v, |c i j - c u v| ≤ R) : cornerMaximum c - cornerMinimum c ≤ R := by
  apply sub_le_iff_le_add.mpr
  apply Finset.sup'_le Finset.univ_nonempty
  intro z _
  have hl : c z.1 z.2 - R ≤ cornerMinimum c := by
    apply Finset.le_inf' Finset.univ_nonempty
    intro w _
    have hw := (le_abs_self (c z.1 z.2 - c w.1 w.2)).trans (h z.1 z.2 w.1 w.2)
    linarith only [hw]
  linarith only [hl]

theorem abs_sub_le_cornerRange_width {c : Fin 2 → Fin 2 → ℝ} {x y : ℝ}
    (hx : x ∈ cornerRange c) (hy : y ∈ cornerRange c) :
    |x - y| ≤ cornerMaximum c - cornerMinimum c :=
  abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩

theorem cornerRange_endpoint_bounds {c : Fin 2 → Fin 2 → ℝ} {a b : ℝ}
    (h : cornerRange c ⊆ Icc a b) : a ≤ cornerMinimum c ∧ cornerMaximum c ≤ b := by
  have hc := (mem_cornerRange c 0 0).1.trans (mem_cornerRange c 0 0).2
  exact ⟨(h ⟨le_rfl,hc⟩).1,(h ⟨hc,le_rfl⟩).2⟩

/-- Iterate the extension beginning at the chosen block depth. -/
@[expose] noncomputable def iteratedCornerValues {n : ℕ} (H : Vertex n → ℝ) (k : ℕ)
    (G : (Fin 2 → ℕ) → ℝ) : ℕ → (Fin 2 → ℕ) → ℝ
  | 0 => G
  | j + 1 => extendBlockCornerValues (k+j) H (iteratedCornerValues H k G j)

theorem iteratedCornerRange_subset {n k : ℕ} {p : ℝ} (hp : 1 < p)
    {H : Vertex n → ℝ} (hH : HasElectrodeValues H) (hRange : ∀ i, H i ∈ Icc 0 1)
    (hmin : ∀ F : Vertex n → ℝ, HasElectrodeValues F → voltageEnergy p H ≤ voltageEnergy p F)
    (G : (Fin 2 → ℕ) → ℝ) (a : BlockVertex n k) (j : ℕ) (u : BlockVertex n j) :
    cornerRange (cellCornerValues (iteratedCornerValues H k G j) (blockConcatEquiv n k j (a,u))) ⊆
      cornerRange (cellCornerValues G a) := by
  induction j with
  | zero => rw [blockConcatEquiv_zero]; exact Subset.rfl
  | succ j ih =>
    obtain ⟨⟨u,i⟩,rfl⟩ := (blockChildEquiv n j).surjective u
    rw [blockConcatEquiv_child]
    have hsub :
        cornerRange (cellCornerValues (iteratedCornerValues H k G (j+1))
          (blockChildEquiv n (k+j) (blockConcatEquiv n k j (a,u),i))) ⊆
          cornerRange (cellCornerValues (iteratedCornerValues H k G j) (blockConcatEquiv n k j (a,u))) :=
      cornerRange_subset_Icc fun s t ↦
        child_cornerValues_mem_Icc hp hH hRange hmin _ _ i (mem_cornerRange _) s t
    exact hsub.trans (ih u)

theorem width_iteratedCornerRange_le {n k : ℕ} {p : ℝ} (hp : 1 < p)
    {H : Vertex n → ℝ} (hH : HasElectrodeValues H) (hRange : ∀ i, H i ∈ Icc 0 1)
    (hmin : ∀ F : Vertex n → ℝ, HasElectrodeValues F → voltageEnergy p H ≤ voltageEnergy p F)
    (r : Vertex n → ℝ) (hr : ∀ i, 0 ≤ r i)
    (hw : ∀ a z w, a ∈ cornerIncidentCells n z → a ∈ cornerIncidentCells n w →
      |(cornerParameter H z).1 - (cornerParameter H w).1| +
        |(cornerParameter H z).2 - (cornerParameter H w).2| ≤ r a)
    (G : (Fin 2 → ℕ) → ℝ) (a : BlockVertex n k) (j : ℕ) (u : BlockVertex n j) :
    let C := cellCornerValues (iteratedCornerValues H k G j) (blockConcatEquiv n k j (a,u))
    let P := cellCornerValues G a
    cornerMaximum C - cornerMinimum C ≤ (cornerMaximum P - cornerMinimum P) * blockWeight r j u := by
  induction j with
  | zero => simp only [blockConcatEquiv_zero,iteratedCornerValues,blockWeight,mul_one,le_refl]
  | succ j ih =>
    obtain ⟨⟨u,i⟩,rfl⟩ := (blockChildEquiv n j).surjective u
    let A := blockConcatEquiv n k j (a,u)
    let T := iteratedCornerValues H k G j
    let C := cellCornerValues T A
    let P := cellCornerValues G a
    have hR : cornerMaximum (cellCornerValues (extendBlockCornerValues (k+j) H T)
          (blockChildEquiv n (k+j) (A,i))) -
        cornerMinimum (cellCornerValues (extendBlockCornerValues (k+j) H T)
          (blockChildEquiv n (k+j) (A,i))) ≤ (cornerMaximum C - cornerMinimum C) * r i :=
      cornerRange_width_le (child_cornerValues_variation_le hp hH hRange hmin T A i
        (mem_cornerRange _) (hw i))
    have hI : cornerMaximum C - cornerMinimum C ≤
        (cornerMaximum P - cornerMinimum P) * blockWeight r j u := ih u
    dsimp only
    rw [blockConcatEquiv_child,blockWeight_child,← mul_assoc]
    exact hR.trans (mul_le_mul_of_nonneg_right hI (hr i))

theorem iteratedCornerValues_add {n : ℕ} (H : Vertex n → ℝ) (k j l : ℕ)
    (G : (Fin 2 → ℕ) → ℝ) :
    iteratedCornerValues H k G (j+l) =
      iteratedCornerValues H (k+j) (iteratedCornerValues H k G j) l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    change extendBlockCornerValues (k+(j+l)) H (iteratedCornerValues H k G (j+l)) =
      extendBlockCornerValues (k+j+l) H (iteratedCornerValues H (k+j) (iteratedCornerValues H k G j) l)
    rw [ih,Nat.add_assoc]

/-- Overlapping closed cells of equal depth share an integer grid corner. -/
theorem exists_cornerIncidentCells_of_overlap {n : ℕ} {a b : Vertex n}
    (h : (gridCellInCarpet a ∩ gridCellInCarpet b).Nonempty) :
    ∃ z, a ∈ cornerIncidentCells n z ∧ b ∈ cornerIncidentCells n z := by
  obtain ⟨x,hxa,hxb⟩ := h
  have hb := (gridSquare_inter_nonempty_iff a b).mp
    ⟨x.val,gridCell_subset_gridSquare a hxa,gridCell_subset_gridSquare b hxb⟩
  let z (j : Fin 2) := max (gridIndex a j) (gridIndex b j)
  exact ⟨z,mem_cornerIncidentCells.mpr fun j ↦ ⟨le_max_left _ _,max_le (Nat.le_succ _) (hb j).2⟩,
    mem_cornerIncidentCells.mpr fun j ↦ ⟨le_max_right _ _,max_le (hb j).1 (Nat.le_succ _)⟩⟩

/-- Conversely, sharing a grid corner gives a point in both retained cells. -/
theorem exists_overlap_of_cornerIncidentCells {n : ℕ} {a b : Vertex n} {z : Fin 2 → ℕ}
    (ha : a ∈ cornerIncidentCells n z) (hb : b ∈ cornerIncidentCells n z) :
    (gridCellInCarpet a ∩ gridCellInCarpet b).Nonempty := by
  by_cases he : a = b
  · subst b
    let : Nonempty Carpet :=
      ⟨⟨0,outerPerimeter_subset_carpet ⟨by simp [stage],0,Or.inl rfl⟩⟩⟩
    have h : (gridCellInCarpet a).Nonempty := by rw [← range_gridMapOnCarpet]; exact range_nonempty _
    obtain ⟨x,hx⟩ := h
    exact ⟨x,hx,hx⟩
  have hclose (j : Fin 2) : gridIndex a j ≤ gridIndex b j + 1 ∧ gridIndex b j ≤ gridIndex a j + 1 := by
    have h₁ := mem_cornerIncidentCells.mp ha j
    have h₂ := mem_cornerIncidentCells.mp hb j
    omega
  have h := (gridSquare_inter_nonempty_iff a b).mpr hclose
  rw [← gridCell_inter_eq_gridSquare_inter he] at h
  obtain ⟨x,hx₁,hx₂⟩ := h
  have hx : x ∈ carpet := ((gridCell_eq_carpet_inter_gridSquare a) ▸ hx₁).1
  exact ⟨⟨x,hx⟩,hx₁,hx₂⟩

theorem exists_cellCornerIndex_of_incidence {n : ℕ} {a : Vertex n} {z : Fin 2 → ℕ}
    (h : a ∈ cornerIncidentCells n z) : ∃ i j : Fin 2, cellCornerIndex a i j = z := by
  let t (j : Fin 2) := z j - gridIndex a j
  have ht (j : Fin 2) : t j < 2 := by
    have hh := mem_cornerIncidentCells.mp h j
    change z j - gridIndex a j < 2
    omega
  refine ⟨⟨t 0,ht 0⟩,⟨t 1,ht 1⟩,?_⟩
  funext j
  fin_cases j
  · change gridIndex a 0 + (z 0 - gridIndex a 0) = z 0
    exact Nat.add_sub_of_le (mem_cornerIncidentCells.mp h 0).1
  · change gridIndex a 1 + (z 1 - gridIndex a 1) = z 1
    exact Nat.add_sub_of_le (mem_cornerIncidentCells.mp h 1).1

end AttainmentCarpet
