module

public import AttainmentCarpet.BlockBumps

/-!
# The supremum of weighted bump differences

The weighted bump functions define a bounded pseudometric. On each cell
its diameter is bounded by the cell's weight times the uniform comparison
factor for touching addresses.
-/

public section

open Set

namespace AttainmentCarpet

/-- All block bump functions with their support and oscillation properties. -/
structure BlockBumpSystem {n : ℕ} (r : Vertex n → ℝ) where
  value : ∀ k : ℕ, BlockVertex n k → Carpet → ℝ
  unit : ∀ k a x, value k a x ∈ Icc 0 1
  one : ∀ k (a : BlockVertex n k) x, x ∈ gridCellInCarpet a → value k a x = 1
  zero : ∀ k (a b : BlockVertex n k), Disjoint (gridCellInCarpet a) (gridCellInCarpet b) →
    ∀ x ∈ gridCellInCarpet b, value k a x = 0
  variation : ∀ k j (a : BlockVertex n k) (b : BlockVertex n j) (w : BlockVertex n k),
    ∀ x ∈ gridCellInCarpet (blockConcatEquiv n k j (a,b)),
      ∀ y ∈ gridCellInCarpet (blockConcatEquiv n k j (a,b)),
        |value k w x - value k w y| ≤ blockWeight r j b

theorem nonempty_blockBumpSystem {n : ℕ} {p : ℝ} (hp : 1 < p)
    {H : Vertex n → ℝ} (hH : HasElectrodeValues H) (hRange : ∀ i, H i ∈ Icc 0 1)
    (hmin : ∀ F : Vertex n → ℝ, HasElectrodeValues F → voltageEnergy p H ≤ voltageEnergy p F)
    (r : Vertex n → ℝ) (hr : ∀ i, 0 < r i ∧ r i < 1)
    (hw : ∀ a z w, a ∈ cornerIncidentCells n z → a ∈ cornerIncidentCells n w →
      |(cornerParameter H z).1 - (cornerParameter H w).1| +
        |(cornerParameter H z).2 - (cornerParameter H w).2| ≤ r a) :
    Nonempty (BlockBumpSystem r) := by
  choose F hF using fun k (A : BlockVertex n k) ↦ exists_block_bump hp hH hRange hmin r hr hw A
  exact ⟨⟨F,fun k a ↦ (hF k a).1,fun k a ↦ (hF k a).2.1,fun k a ↦ (hF k a).2.2.1,
    fun k j a b w ↦ (hF k w).2.2.2 j a b⟩⟩

theorem blockWeight_pos_le_one {n : ℕ} {r : Vertex n → ℝ} (hr : ∀ i, 0 < r i ∧ r i < 1)
    (k : ℕ) (u : BlockVertex n k) : 0 < blockWeight r k u ∧ blockWeight r k u ≤ 1 := by
  obtain ⟨a,b,ha,hab,hb,h⟩ := exists_cellWeight_bounds r hr
  have hh := blockWeight_bounds ha h k u
  exact ⟨(pow_pos ha _).trans_le hh.1,hh.2.trans (pow_le_one₀ (ha.le.trans hab) hb.le)⟩

theorem abs_bump_sub_le_one {n : ℕ} {r : Vertex n → ℝ} (F : BlockBumpSystem r)
    (k : ℕ) (a : BlockVertex n k) (x y : Carpet) : |F.value k a x - F.value k a y| ≤ 1 := by
  have hx := F.unit k a x
  have hy := F.unit k a y
  exact abs_le.mpr ⟨by linarith only [hx.1,hy.2],by linarith only [hx.2,hy.1]⟩

/-- Weighted absolute difference for a single bump. -/
@[expose] noncomputable def weightedBumpTerm {n : ℕ} {r : Vertex n → ℝ} (F : BlockBumpSystem r)
    (x y : Carpet) (w : Σ k : ℕ, BlockVertex n k) : ℝ :=
  blockWeight r w.1 w.2 * |F.value w.1 w.2 x - F.value w.1 w.2 y|

/-- The supremum distance defined by the bump system. -/
@[expose] noncomputable def weightedDistance {n : ℕ} {r : Vertex n → ℝ} (F : BlockBumpSystem r)
    (x y : Carpet) : ℝ := ⨆ w, weightedBumpTerm F x y w

theorem weightedBumpTerm_le_weightedDistance {n : ℕ} {r : Vertex n → ℝ} (F : BlockBumpSystem r)
    (hr : ∀ i, 0 < r i ∧ r i < 1) (x y : Carpet) (w : Σ k : ℕ, BlockVertex n k) :
    weightedBumpTerm F x y w ≤ weightedDistance F x y := by
  have h : BddAbove (range (weightedBumpTerm F x y)) := ⟨1,by
    rintro _ ⟨u,rfl⟩
    exact (mul_le_of_le_one_right (blockWeight_pos_le_one hr _ _).1.le
      (abs_bump_sub_le_one F _ _ _ _)).trans (blockWeight_pos_le_one hr _ _).2⟩
  exact le_ciSup h w

theorem weightedDistance_le_of_forall_term_le {n : ℕ} {r : Vertex n → ℝ} (F : BlockBumpSystem r)
    (x y : Carpet) {c : ℝ} (h : ∀ w, weightedBumpTerm F x y w ≤ c) :
    weightedDistance F x y ≤ c := by
  let : Nonempty (Σ k : ℕ, BlockVertex n k) := ⟨⟨0,cornerVertex (0*n)⟩⟩
  exact ciSup_le h

theorem weightedDistance_le_one {n : ℕ} {r : Vertex n → ℝ} (F : BlockBumpSystem r)
    (hr : ∀ i, 0 < r i ∧ r i < 1) (x y : Carpet) : weightedDistance F x y ≤ 1 :=
  weightedDistance_le_of_forall_term_le F x y fun _w ↦
    (mul_le_of_le_one_right (blockWeight_pos_le_one hr _ _).1.le
      (abs_bump_sub_le_one F _ _ _ _)).trans (blockWeight_pos_le_one hr _ _).2

theorem weightedDistance_self {n : ℕ} {r : Vertex n → ℝ} (F : BlockBumpSystem r)
    (x : Carpet) : weightedDistance F x x = 0 := by
  let : Nonempty (Σ k : ℕ, BlockVertex n k) := ⟨⟨0,cornerVertex (0*n)⟩⟩
  simp only [weightedDistance,weightedBumpTerm,sub_self,abs_zero,mul_zero,ciSup_const]

theorem weightedDistance_comm {n : ℕ} {r : Vertex n → ℝ} (F : BlockBumpSystem r)
    (x y : Carpet) : weightedDistance F x y = weightedDistance F y x := by
  unfold weightedDistance weightedBumpTerm
  congr 1
  funext w
  rw [abs_sub_comm]

theorem weightedDistance_triangle {n : ℕ} {r : Vertex n → ℝ} (F : BlockBumpSystem r)
    (hr : ∀ i, 0 < r i ∧ r i < 1) (x y z : Carpet) :
    weightedDistance F x z ≤ weightedDistance F x y + weightedDistance F y z := by
  apply weightedDistance_le_of_forall_term_le F x z
  intro w
  refine le_trans ?_
    (add_le_add (weightedBumpTerm_le_weightedDistance F hr x y w) (weightedBumpTerm_le_weightedDistance F hr y z w))
  unfold weightedBumpTerm
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (abs_sub_le _ _ _) (blockWeight_pos_le_one hr _ _).1.le

theorem blockWeight_le_of_overlap {n : ℕ} {r : Vertex n → ℝ} {a b : ℝ} (ha : 0 < a)
    (hr : ∀ i, a ≤ r i ∧ r i ≤ b) (hab : a ≤ b)
    (hH : ∀ i, r (horizontalMirror i) = r i) (hV : ∀ i, r (verticalMirror i) = r i)
    {k : ℕ} {u v : BlockVertex n k} (h : (gridCellInCarpet u ∩ gridCellInCarpet v).Nonempty) :
    blockWeight r k u ≤ (b / a)^2 * blockWeight r k v := by
  apply blockWeight_le_of_closeIndices ha hr hab hH hV
  obtain ⟨x,hxu,hxv⟩ := h
  exact (gridSquare_inter_nonempty_iff u v).mp
    ⟨x.val,gridCell_subset_gridSquare u hxu,gridCell_subset_gridSquare v hxv⟩

theorem weightedDistance_le_of_mem_cell {n : ℕ} {r : Vertex n → ℝ} (F : BlockBumpSystem r)
    (hr : ∀ i, 0 < r i ∧ r i < 1) {M : ℝ} (hM : 0 ≤ M)
    (hclose : ∀ j (a b : BlockVertex n j), (gridCellInCarpet a ∩ gridCellInCarpet b).Nonempty →
      blockWeight r j a ≤ M * blockWeight r j b)
    {k : ℕ} (u : BlockVertex n k) {x y : Carpet}
    (hx : x ∈ gridCellInCarpet u) (hy : y ∈ gridCellInCarpet u) :
    weightedDistance F x y ≤ M * blockWeight r k u := by
  apply weightedDistance_le_of_forall_term_le F x y
  intro w
  obtain ⟨j,w⟩ := w
  change blockWeight r j w * |F.value j w x - F.value j w y| ≤ M * blockWeight r k u
  by_cases h : j ≤ k
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    obtain ⟨⟨a,b⟩,rfl⟩ := (blockConcatEquiv n j l).surjective u
    by_cases hd : Disjoint (gridCellInCarpet w) (gridCellInCarpet a)
    · rw [F.zero j w a hd x (gridCell_blockConcat_subset a b hx),
        F.zero j w a hd y (gridCell_blockConcat_subset a b hy),sub_self,abs_zero,mul_zero]
      exact mul_nonneg hM (blockWeight_pos_le_one hr _ _).1.le
    · have hcmp := hclose j w a (Set.not_disjoint_iff_nonempty_inter.mp hd)
      rw [blockWeight_concat,← mul_assoc]
      exact mul_le_mul hcmp (F.variation j l a b w x hx y hy) (abs_nonneg _)
        (mul_nonneg hM (blockWeight_pos_le_one hr _ _).1.le)
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_ge h)
    obtain ⟨⟨a,b⟩,rfl⟩ := (blockConcatEquiv n k l).surjective w
    let W := blockConcatEquiv n k l (a,b)
    by_cases he : F.value (k+l) W x = F.value (k+l) W y
    · rw [he,sub_self,abs_zero,mul_zero]
      exact mul_nonneg hM (blockWeight_pos_le_one hr _ _).1.le
    have hz : ∃ z ∈ gridCellInCarpet u, F.value (k+l) W z ≠ 0 := by
      by_cases h₀ : F.value (k+l) W x = 0
      · exact ⟨y,hy,fun hh ↦ he (h₀.trans hh.symm)⟩
      · exact ⟨x,hx,h₀⟩
    obtain ⟨z,hzu,hz⟩ := hz
    obtain ⟨v,hzv⟩ := exists_blockDescendant_contains u hzu l
    have hd : ¬ Disjoint (gridCellInCarpet W) (gridCellInCarpet (blockConcatEquiv n k l (u,v))) :=
      fun hD ↦ hz (F.zero _ W _ hD z hzv)
    obtain ⟨t,htW,htu⟩ := Set.not_disjoint_iff_nonempty_inter.mp hd
    have hcmp := hclose k a u ⟨t,gridCell_blockConcat_subset a b htW,gridCell_blockConcat_subset u v htu⟩
    have hR : blockWeight r (k+l) W ≤ blockWeight r k a := by
      dsimp only [W]
      rw [blockWeight_concat]
      exact mul_le_of_le_one_right (blockWeight_pos_le_one hr _ _).1.le (blockWeight_pos_le_one hr _ _).2
    exact ((mul_le_of_le_one_right (blockWeight_pos_le_one hr _ _).1.le
      (abs_bump_sub_le_one F _ W x y)).trans hR).trans hcmp

end AttainmentCarpet
