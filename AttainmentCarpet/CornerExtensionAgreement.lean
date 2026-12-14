module

public import AttainmentCarpet.RefinedCornerGeometry
public import AttainmentCarpet.BilinearCorners

/-!
# Extending a corner assignment across a block subdivision

The bilinear values composed with the corner parameter agree wherever
two parent cells meet. Each child inherits the interval of its parent's
corner values, with range contracted by its letter weight.
-/

public section

open Set

namespace AttainmentCarpet

/-- The integer grid point at a chosen corner of a retained square. -/
@[expose] def cellCornerIndex {n : ℕ} (a : Vertex n) (i j : Fin 2) : Fin 2 → ℕ :=
  ![gridIndex a 0 + i.val,gridIndex a 1 + j.val]

theorem mem_cornerIncidentCells_cellCornerIndex {n : ℕ} (a : Vertex n) (i j : Fin 2) :
    a ∈ cornerIncidentCells n (cellCornerIndex a i j) := by
  apply mem_cornerIncidentCells.mpr
  intro l
  fin_cases l
  · change gridIndex a 0 ≤ gridIndex a 0 + i.val ∧ gridIndex a 0 + i.val ≤ gridIndex a 0 + 1
    have hi := i.isLt
    omega
  · change gridIndex a 1 ≤ gridIndex a 1 + j.val ∧ gridIndex a 1 + j.val ≤ gridIndex a 1 + 1
    have hj := j.isLt
    omega

/-- Restrict a global corner assignment to the four corners of a cell. -/
@[expose] def cellCornerValues {n : ℕ} (G : (Fin 2 → ℕ) → ℝ) (a : Vertex n) (i j : Fin 2) : ℝ :=
  G (cellCornerIndex a i j)

private theorem eq_corner_pair (z : Fin 2 → ℕ) (u v : ℕ) (h₀ : z 0 = u) (h₁ : z 1 = v) :
    z = ![u,v] := by
  funext j
  fin_cases j
  · exact h₀
  · exact h₁

/-- The extension computed within one parent square. -/
@[expose] noncomputable def evaluateBlockCorner {n k : ℕ} (H : Vertex n → ℝ)
    (G : (Fin 2 → ℕ) → ℝ) (a : BlockVertex n k) (z : Fin 2 → ℕ) : ℝ :=
  let t := cornerParameter H (blockLocalCorner a z)
  bilinearCorners (cellCornerValues G a) t.1 t.2

private theorem evaluateBlockCorner_common_vertical_side {n k : ℕ} {p : ℝ} (hp : 1 < p)
    {H : Vertex n → ℝ} (hH : HasElectrodeValues H)
    (hmin : ∀ F : Vertex n → ℝ, HasElectrodeValues F → voltageEnergy p H ≤ voltageEnergy p F)
    (G : (Fin 2 → ℕ) → ℝ) {a b : BlockVertex n k} {z : Fin 2 → ℕ} (ha : cornerInBlockParent a z)
    (ht : gridIndex a 0 + 1 = gridIndex b 0 ∧ blockLocalCorner a z 0 = 3 ^ n ∧ blockLocalCorner b z 0 = 0)
    (hs : gridIndex a 1 = gridIndex b 1 ∧ blockLocalCorner a z 1 = blockLocalCorner b z 1) :
    evaluateBlockCorner H G a z = evaluateBlockCorner H G b z := by
  let i := blockLocalCorner a z 1
  have hia : blockLocalCorner a z = ![3 ^ n,i] := eq_corner_pair _ _ _ ht.2.1 rfl
  have hib : blockLocalCorner b z = ![0,i] := eq_corner_pair _ _ _ ht.2.2 hs.2.symm
  have hi := cornerParameter_side_values hH (blockLocalCorner_le_width ha 1)
  have he (j : Fin 2) : cellCornerValues G a 1 j = cellCornerValues G b 0 j := by
    apply congrArg G
    funext l
    fin_cases l
    · change gridIndex a 0 + 1 = gridIndex b 0 + 0
      simpa only [add_zero] using ht.1
    · change gridIndex a 1 + j.val = gridIndex b 1 + j.val
      rw [hs.1]
  dsimp only [evaluateBlockCorner]
  rw [hia,hib,hi.1,hi.2.1,cornerParameter_snd_opposite_sides hp hH hmin i,
    bilinearCorners_right,bilinearCorners_left,he 0,he 1]

private theorem evaluateBlockCorner_common_horizontal_side {n k : ℕ} {p : ℝ} (hp : 1 < p)
    {H : Vertex n → ℝ} (hH : HasElectrodeValues H)
    (hmin : ∀ F : Vertex n → ℝ, HasElectrodeValues F → voltageEnergy p H ≤ voltageEnergy p F)
    (G : (Fin 2 → ℕ) → ℝ) {a b : BlockVertex n k} {z : Fin 2 → ℕ} (ha : cornerInBlockParent a z)
    (hs : gridIndex a 0 = gridIndex b 0 ∧ blockLocalCorner a z 0 = blockLocalCorner b z 0)
    (ht : gridIndex a 1 + 1 = gridIndex b 1 ∧ blockLocalCorner a z 1 = 3 ^ n ∧ blockLocalCorner b z 1 = 0) :
    evaluateBlockCorner H G a z = evaluateBlockCorner H G b z := by
  let i := blockLocalCorner a z 0
  have hia : blockLocalCorner a z = ![i,3 ^ n] := eq_corner_pair _ _ _ rfl ht.2.1
  have hib : blockLocalCorner b z = ![i,0] := eq_corner_pair _ _ _ hs.2.symm ht.2.2
  have hi := cornerParameter_side_values hH (blockLocalCorner_le_width ha 0)
  have he (j : Fin 2) : cellCornerValues G a j 1 = cellCornerValues G b j 0 := by
    apply congrArg G
    funext l
    fin_cases l
    · change gridIndex a 0 + j.val = gridIndex b 0 + j.val
      rw [hs.1]
    · change gridIndex a 1 + 1 = gridIndex b 1 + 0
      simpa only [add_zero] using ht.1
  dsimp only [evaluateBlockCorner]
  rw [hia,hib,hi.2.2.1,hi.2.2.2,cornerParameter_fst_opposite_sides hp hH hmin i,
    bilinearCorners_top,bilinearCorners_bottom,he 0,he 1]

theorem evaluateBlockCorner_at_old_corner {n k : ℕ} {H : Vertex n → ℝ}
    (hH : HasElectrodeValues H) (G : (Fin 2 → ℕ) → ℝ) (a : BlockVertex n k)
    {z : Fin 2 → ℕ} (i j : Fin 2)
    (h₀ : blockLocalCorner a z 0 = i.val * 3 ^ n)
    (h₁ : blockLocalCorner a z 1 = j.val * 3 ^ n) :
    evaluateBlockCorner H G a z = cellCornerValues G a i j := by
  have he := eq_corner_pair (blockLocalCorner a z) _ _ h₀ h₁
  have ht : cornerParameter H ![i.val * 3 ^ n,j.val * 3 ^ n] = ((i.val : ℝ),(j.val : ℝ)) := by
    apply Prod.ext
    · have hJ : j.val * 3 ^ n ≤ 3 ^ n := by
        have hj := j.isLt
        exact (Nat.mul_le_mul_right _ (show j.val ≤ 1 by omega)).trans_eq (Nat.one_mul _)
      obtain ⟨hl,hr,_,_⟩ := cornerParameter_side_values hH hJ
      fin_cases i
      · simpa only [Fin.val_zero,Nat.zero_mul,Nat.cast_zero] using hl
      · simpa only [Fin.val_one,Nat.one_mul,Nat.cast_one] using hr
    · have hI : i.val * 3 ^ n ≤ 3 ^ n := by
        have hi := i.isLt
        exact (Nat.mul_le_mul_right _ (show i.val ≤ 1 by omega)).trans_eq (Nat.one_mul _)
      obtain ⟨_,_,hl,hr⟩ := cornerParameter_side_values hH hI
      fin_cases j
      · simpa only [Fin.val_zero,Nat.zero_mul,Nat.cast_zero] using hl
      · simpa only [Fin.val_one,Nat.one_mul,Nat.cast_one] using hr
  unfold evaluateBlockCorner
  rw [he,ht]
  exact bilinearCorners_corner _ i j

private theorem old_corner_indices_of_different_parents {n k : ℕ} {a b : BlockVertex n k}
    {z : Fin 2 → ℕ} {l : Fin 2}
    (h : (gridIndex a l + 1 = gridIndex b l ∧ blockLocalCorner a z l = 3 ^ n ∧ blockLocalCorner b z l = 0) ∨
      (gridIndex b l + 1 = gridIndex a l ∧ blockLocalCorner b z l = 3 ^ n ∧ blockLocalCorner a z l = 0)) :
    ∃ i j : Fin 2, blockLocalCorner a z l = i.val * 3 ^ n ∧
      blockLocalCorner b z l = j.val * 3 ^ n ∧ gridIndex a l + i.val = gridIndex b l + j.val := by
  rcases h with ⟨h₀,h₁,h₂⟩ | ⟨h₀,h₁,h₂⟩
  · exact ⟨1,0,by simpa using h₁,by simpa using h₂,by simpa using h₀⟩
  · exact ⟨0,1,by simpa using h₂,by simpa using h₁,by simpa using h₀.symm⟩

theorem evaluateBlockCorner_eq_of_common {n k : ℕ} {p : ℝ} (hp : 1 < p)
    {H : Vertex n → ℝ} (hH : HasElectrodeValues H)
    (hmin : ∀ F : Vertex n → ℝ, HasElectrodeValues F → voltageEnergy p H ≤ voltageEnergy p F)
    (G : (Fin 2 → ℕ) → ℝ) {a b : BlockVertex n k} {z : Fin 2 → ℕ}
    (ha : cornerInBlockParent a z) (hb : cornerInBlockParent b z) :
    evaluateBlockCorner H G a z = evaluateBlockCorner H G b z := by
  rcases blockLocalCorner_same_or_endpoints ha hb 0 with h₀ | h₀
  · rcases blockLocalCorner_same_or_endpoints ha hb 1 with h₁ | (h₁ | h₁)
    · have he : a = b := Subtype.ext (Prod.ext (Fin.ext h₀.1) (Fin.ext h₁.1))
      rw [he]
    · exact evaluateBlockCorner_common_horizontal_side hp hH hmin G ha h₀ h₁
    · exact (evaluateBlockCorner_common_horizontal_side hp hH hmin G hb ⟨h₀.1.symm,h₀.2.symm⟩ h₁).symm
  · rcases blockLocalCorner_same_or_endpoints ha hb 1 with h₁ | h₁
    · rcases h₀ with h₀ | h₀
      · exact evaluateBlockCorner_common_vertical_side hp hH hmin G ha h₀ h₁
      · exact (evaluateBlockCorner_common_vertical_side hp hH hmin G hb h₀ ⟨h₁.1.symm,h₁.2.symm⟩).symm
    · obtain ⟨i,u,hi,hu,hx⟩ := old_corner_indices_of_different_parents h₀
      obtain ⟨j,v,hj,hv,hy⟩ := old_corner_indices_of_different_parents h₁
      rw [evaluateBlockCorner_at_old_corner hH G a i j hi hj,
        evaluateBlockCorner_at_old_corner hH G b u v hu hv]
      apply congrArg G
      funext l
      fin_cases l
      · exact hx
      · exact hy

/-- Extend values to the refined grid, using any containing parent. -/
@[expose] noncomputable def extendBlockCornerValues {n : ℕ} (k : ℕ)
    (H : Vertex n → ℝ) (G : (Fin 2 → ℕ) → ℝ) (z : Fin 2 → ℕ) : ℝ := by
  classical
  exact if h : ∃ a : BlockVertex n k, cornerInBlockParent a z then evaluateBlockCorner H G h.choose z else 0

theorem extendBlockCornerValues_eq {n k : ℕ} {p : ℝ} (hp : 1 < p)
    {H : Vertex n → ℝ} (hH : HasElectrodeValues H)
    (hmin : ∀ F : Vertex n → ℝ, HasElectrodeValues F → voltageEnergy p H ≤ voltageEnergy p F)
    (G : (Fin 2 → ℕ) → ℝ) {a : BlockVertex n k} {z : Fin 2 → ℕ}
    (ha : cornerInBlockParent a z) :
    extendBlockCornerValues k H G z = evaluateBlockCorner H G a z := by
  let h : ∃ b : BlockVertex n k, cornerInBlockParent b z := ⟨a,ha⟩
  unfold extendBlockCornerValues
  rw [dite_eq_left h]
  exact evaluateBlockCorner_eq_of_common hp hH hmin G h.choose_spec ha

theorem child_cornerValues_mem_Icc {n k : ℕ} {p lo hi : ℝ} (hp : 1 < p)
    {H : Vertex n → ℝ} (hH : HasElectrodeValues H) (hRange : ∀ i, H i ∈ Icc 0 1)
    (hmin : ∀ F : Vertex n → ℝ, HasElectrodeValues F → voltageEnergy p H ≤ voltageEnergy p F)
    (G : (Fin 2 → ℕ) → ℝ) (a : BlockVertex n k) (b : Vertex n)
    (hG : ∀ i j, cellCornerValues G a i j ∈ Icc lo hi) (i j : Fin 2) :
    cellCornerValues (extendBlockCornerValues k H G) (blockChildEquiv n k (a,b)) i j ∈ Icc lo hi := by
  obtain ⟨hParent,_⟩ := blockParent_of_incident_child_corner
    (mem_cornerIncidentCells_cellCornerIndex (blockChildEquiv n k (a,b)) i j)
  unfold cellCornerValues
  rw [extendBlockCornerValues_eq hp hH hmin G hParent]
  have h := cornerParameter_mem_unit_square_of_range hRange
    (blockLocalCorner a (cellCornerIndex (blockChildEquiv n k (a,b)) i j))
  exact bilinearCorners_mem_Icc hG h.1 h.2

theorem child_cornerValues_variation_le {n k : ℕ} {p lo hi w : ℝ} (hp : 1 < p)
    {H : Vertex n → ℝ} (hH : HasElectrodeValues H) (hRange : ∀ i, H i ∈ Icc 0 1)
    (hmin : ∀ F : Vertex n → ℝ, HasElectrodeValues F → voltageEnergy p H ≤ voltageEnergy p F)
    (G : (Fin 2 → ℕ) → ℝ) (a : BlockVertex n k) (b : Vertex n)
    (hG : ∀ i j, cellCornerValues G a i j ∈ Icc lo hi)
    (hw : ∀ x y, b ∈ cornerIncidentCells n x → b ∈ cornerIncidentCells n y →
      |(cornerParameter H x).1 - (cornerParameter H y).1| +
        |(cornerParameter H x).2 - (cornerParameter H y).2| ≤ w) (i j i' j' : Fin 2) :
    |cellCornerValues (extendBlockCornerValues k H G) (blockChildEquiv n k (a,b)) i j -
      cellCornerValues (extendBlockCornerValues k H G) (blockChildEquiv n k (a,b)) i' j'| ≤ (hi - lo) * w := by
  let Z := blockChildEquiv n k (a,b)
  let x := cellCornerIndex Z i j
  let y := cellCornerIndex Z i' j'
  obtain ⟨hx,hx'⟩ := blockParent_of_incident_child_corner (mem_cornerIncidentCells_cellCornerIndex Z i j)
  obtain ⟨hy,hy'⟩ := blockParent_of_incident_child_corner (mem_cornerIncidentCells_cellCornerIndex Z i' j')
  let u := cornerParameter H (blockLocalCorner a x)
  let v := cornerParameter H (blockLocalCorner a y)
  have hu : u ∈ Icc 0 1 ×ˢ Icc 0 1 := cornerParameter_mem_unit_square_of_range hRange _
  have hv : v ∈ Icc 0 1 ×ˢ Icc 0 1 := cornerParameter_mem_unit_square_of_range hRange _
  have hn : 0 ≤ hi - lo := sub_nonneg.mpr ((hG 0 0).1.trans (hG 0 0).2)
  change |extendBlockCornerValues k H G x - extendBlockCornerValues k H G y| ≤ _
  rw [extendBlockCornerValues_eq hp hH hmin G hx,extendBlockCornerValues_eq hp hH hmin G hy]
  exact (abs_bilinearCorners_sub_le hG hv.1 hu.2).trans (mul_le_mul_of_nonneg_left (hw _ _ hx' hy') hn)

end AttainmentCarpet
