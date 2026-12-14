module

public import AttainmentCarpet.CornerAverages
public import AttainmentCarpet.GridSymmetry
public import AttainmentCarpet.SidePorts

/-!
# Corner data on common sides

The horizontal minimizing voltage is unchanged by reflection across the
horizontal midline. Its corner averages therefore define the same
parameter on the top and bottom sides, and the transposed averages do the
same on the left and right sides.
-/

public section

open Finset Set
open scoped BigOperators

namespace AttainmentCarpet

theorem verticalMirror_involutive {n : ℕ} : Function.Involutive (@verticalMirror n) := by
  intro a
  exact Subtype.ext (Prod.ext rfl (Fin.rev_rev _))

theorem horizontalMirror_verticalMirror_comm {n : ℕ} (a : Vertex n) :
    horizontalMirror (verticalMirror a) = verticalMirror (horizontalMirror a) := rfl

theorem gridIndex_verticalMirror_zero {n : ℕ} (a : Vertex n) :
    gridIndex (verticalMirror a) 0 = gridIndex a 0 := rfl

theorem gridIndex_verticalMirror_one {n : ℕ} (a : Vertex n) :
    gridIndex (verticalMirror a) 1 = 3 ^ n - (gridIndex a 1 + 1) := by
  exact Fin.val_rev _

/-- Transpose the two coordinates of an integer grid corner. -/
@[expose] def transposeGridCorner (z : Fin 2 → ℕ) : Fin 2 → ℕ := ![z 1,z 0]

theorem diagonalReflection_mem_cornerIncidentCells {n : ℕ} {a : Vertex n} {z : Fin 2 → ℕ}
    (h : a ∈ cornerIncidentCells n z) :
    diagonalReflection a ∈ cornerIncidentCells n (transposeGridCorner z) := by
  apply mem_cornerIncidentCells.mpr
  intro j
  fin_cases j
  · exact mem_cornerIncidentCells.mp h 1
  · exact mem_cornerIncidentCells.mp h 0

/-- Reflect an integer corner in the horizontal midline. -/
@[expose] def verticalMirrorGridCorner (n : ℕ) (z : Fin 2 → ℕ) : Fin 2 → ℕ :=
  ![z 0,3 ^ n - z 1]

private theorem verticalMirrorGridCorner_involutive {n : ℕ} {z : Fin 2 → ℕ}
    (hz : z 1 ≤ 3 ^ n) : verticalMirrorGridCorner n (verticalMirrorGridCorner n z) = z := by
  ext j
  fin_cases j
  · rfl
  · change 3 ^ n - (3 ^ n - z 1) = z 1
    omega

private theorem verticalMirror_mem_cornerIncidentCells {n : ℕ} {a : Vertex n} {z : Fin 2 → ℕ}
    (ha : a ∈ cornerIncidentCells n z) :
    verticalMirror a ∈ cornerIncidentCells n (verticalMirrorGridCorner n z) := by
  apply mem_cornerIncidentCells.mpr
  intro j
  fin_cases j
  · exact mem_cornerIncidentCells.mp ha 0
  · change gridIndex (verticalMirror a) 1 ≤ 3 ^ n - z 1 ∧
      3 ^ n - z 1 ≤ gridIndex (verticalMirror a) 1 + 1
    rw [gridIndex_verticalMirror_one]
    have hn : gridIndex a 1 < 3 ^ n := a.val.2.isLt
    have h := mem_cornerIncidentCells.mp ha 1
    omega

theorem cornerAverage_verticalMirror {n : ℕ} (H : Vertex n → ℝ)
    (hH : ∀ a, H (verticalMirror a) = H a) {z : Fin 2 → ℕ} (hz : z 1 ≤ 3 ^ n) :
    cornerAverage H (verticalMirrorGridCorner n z) = cornerAverage H z := by
  classical
  let R : Equiv.Perm (Vertex n) := verticalMirror_involutive.toPerm
  have he : (cornerIncidentCells n z).map R.toEmbedding =
      cornerIncidentCells n (verticalMirrorGridCorner n z) := by
    ext a
    constructor
    · intro ha
      obtain ⟨b,hb,rfl⟩ := Finset.mem_map.mp ha
      exact verticalMirror_mem_cornerIncidentCells hb
    · intro ha
      have h := verticalMirror_mem_cornerIncidentCells ha
      rw [verticalMirrorGridCorner_involutive hz] at h
      exact Finset.mem_map.mpr ⟨verticalMirror a,h,verticalMirror_involutive a⟩
  rw [cornerAverage, cornerAverage, ← he, Finset.card_map, Finset.sum_map]
  apply congrArg (fun t : ℝ ↦ t / (cornerIncidentCells n z).card)
  exact Finset.sum_congr rfl fun a _ ↦ hH a

/-- The two corner coordinates used in the extension of a parent interpolant. -/
@[expose] noncomputable def cornerParameter {n : ℕ} (H : Vertex n → ℝ) (z : Fin 2 → ℕ) : ℝ × ℝ :=
  (cornerAverage H z, cornerAverage H (transposeGridCorner z))

theorem cornerParameter_mem_unit_square {n : ℕ} {H : Vertex n → ℝ}
    (hH : ∀ a, H a ∈ Set.Icc 0 1) {a : Vertex n} {z : Fin 2 → ℕ}
    (ha : a ∈ cornerIncidentCells n z) :
    cornerParameter H z ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 :=
  ⟨cornerAverage_mem_Icc ha (fun b _ ↦ hH b),
    cornerAverage_mem_Icc (diagonalReflection_mem_cornerIncidentCells ha) (fun b _ ↦ hH b)⟩

private theorem cornerAverage_eq_of_constant {n : ℕ} {a : Vertex n} {z : Fin 2 → ℕ}
    (ha : a ∈ cornerIncidentCells n z) {H : Vertex n → ℝ} {c : ℝ}
    (h : ∀ b ∈ cornerIncidentCells n z, H b = c) : cornerAverage H z = c := by
  have hh := cornerAverage_mem_Icc (H := H) ha (lo := c) (hi := c) fun b hb ↦ by
    simp only [h b hb, Set.mem_Icc, le_refl, and_self]
  exact le_antisymm hh.2 hh.1

theorem cornerParameter_fst_zero {n : ℕ} {a : Vertex n} {z : Fin 2 → ℕ}
    (ha : a ∈ cornerIncidentCells n z) {H : Vertex n → ℝ}
    (hH : HasElectrodeValues H) (hz : z 0 = 0) : (cornerParameter H z).1 = 0 := by
  apply cornerAverage_eq_of_constant ha
  intro b hb
  apply hH.1
  have h := (mem_cornerIncidentCells.mp hb 0).1
  change b.val.1.val ≤ z 0 at h
  omega

theorem cornerParameter_fst_one {n : ℕ} {a : Vertex n} {z : Fin 2 → ℕ}
    (ha : a ∈ cornerIncidentCells n z) {H : Vertex n → ℝ}
    (hH : HasElectrodeValues H) (hz : z 0 = 3 ^ n) : (cornerParameter H z).1 = 1 := by
  apply cornerAverage_eq_of_constant ha
  intro b hb
  apply hH.2
  have h := (mem_cornerIncidentCells.mp hb 0).2
  change z 0 ≤ b.val.1.val + 1 at h
  have hb' := b.val.1.isLt
  omega

theorem cornerParameter_snd_zero {n : ℕ} {a : Vertex n} {z : Fin 2 → ℕ}
    (ha : a ∈ cornerIncidentCells n z) {H : Vertex n → ℝ}
    (hH : HasElectrodeValues H) (hz : z 1 = 0) : (cornerParameter H z).2 = 0 :=
  cornerParameter_fst_zero (diagonalReflection_mem_cornerIncidentCells ha) hH hz

theorem cornerParameter_snd_one {n : ℕ} {a : Vertex n} {z : Fin 2 → ℕ}
    (ha : a ∈ cornerIncidentCells n z) {H : Vertex n → ℝ}
    (hH : HasElectrodeValues H) (hz : z 1 = 3 ^ n) : (cornerParameter H z).2 = 1 :=
  cornerParameter_fst_one (diagonalReflection_mem_cornerIncidentCells ha) hH hz

theorem cornerParameter_fst_opposite_sides {n : ℕ} {p : ℝ} (hp : 1 < p) {H : Vertex n → ℝ}
    (hH : HasElectrodeValues H)
    (hmin : ∀ G : Vertex n → ℝ, HasElectrodeValues G → voltageEnergy p H ≤ voltageEnergy p G) (i : ℕ) :
    (cornerParameter H ![i,3 ^ n]).1 = (cornerParameter H ![i,0]).1 := by
  simpa only [cornerParameter, verticalMirrorGridCorner, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.sub_zero]
    using cornerAverage_verticalMirror H (minimizing_voltage_verticalMirror hp hH hmin)
      (z := ![i,0]) (by simp)

theorem cornerParameter_snd_opposite_sides {n : ℕ} {p : ℝ} (hp : 1 < p) {H : Vertex n → ℝ}
    (hH : HasElectrodeValues H)
    (hmin : ∀ G : Vertex n → ℝ, HasElectrodeValues G → voltageEnergy p H ≤ voltageEnergy p G) (i : ℕ) :
    (cornerParameter H ![3 ^ n,i]).2 = (cornerParameter H ![0,i]).2 :=
  cornerParameter_fst_opposite_sides hp hH hmin i

theorem cornerParameter_mem_unit_square_of_range {n : ℕ} {H : Vertex n → ℝ}
    (hH : ∀ a, H a ∈ Set.Icc 0 1) (z : Fin 2 → ℕ) :
    cornerParameter H z ∈ Set.Icc 0 1 ×ˢ Set.Icc 0 1 := by
  have h (z : Fin 2 → ℕ) : cornerAverage H z ∈ Set.Icc 0 1 := by
    by_cases hz : (cornerIncidentCells n z).Nonempty
    · obtain ⟨a,ha⟩ := hz
      exact cornerAverage_mem_Icc ha fun b _ ↦ hH b
    · simp [cornerAverage, Finset.not_nonempty_iff_eq_empty.mp hz]
  exact ⟨h _, h _⟩

theorem exists_cornerIncidentCells_left_right (n : ℕ) {i : ℕ} (hi : i ≤ 3 ^ n) :
    (cornerIncidentCells n ![0,i]).Nonempty ∧ (cornerIncidentCells n ![3 ^ n,i]).Nonempty := by
  let j := min i (3 ^ n - 1)
  have hBn := grid_width_pos n
  have hj : j < 3 ^ n := (min_le_right _ _).trans_lt (by omega)
  have hji : j ≤ i ∧ i ≤ j + 1 := by
    unfold j
    omega
  let a := leftPortVertex n ⟨j,hj⟩
  constructor
  · refine ⟨a,mem_cornerIncidentCells.mpr fun l ↦ ?_⟩
    fin_cases l
    · change 0 ≤ 0 ∧ 0 ≤ 0 + 1
      omega
    · exact hji
  · refine ⟨horizontalMirror a,mem_cornerIncidentCells.mpr fun l ↦ ?_⟩
    fin_cases l
    · change a.val.1.rev.val ≤ 3 ^ n ∧ 3 ^ n ≤ a.val.1.rev.val + 1
      rw [Fin.val_rev]
      change 3 ^ n - (0 + 1) ≤ 3 ^ n ∧ 3 ^ n ≤ 3 ^ n - (0 + 1) + 1
      omega
    · exact hji

theorem cornerParameter_side_values {n : ℕ} {H : Vertex n → ℝ} (hH : HasElectrodeValues H)
    {i : ℕ} (hi : i ≤ 3 ^ n) :
    (cornerParameter H ![0,i]).1 = 0 ∧ (cornerParameter H ![3 ^ n,i]).1 = 1 ∧
      (cornerParameter H ![i,0]).2 = 0 ∧ (cornerParameter H ![i,3 ^ n]).2 = 1 := by
  obtain ⟨⟨a,ha⟩,⟨b,hb⟩⟩ := exists_cornerIncidentCells_left_right n hi
  exact ⟨cornerParameter_fst_zero ha hH rfl, cornerParameter_fst_one hb hH rfl,
    cornerParameter_fst_zero ha hH rfl, cornerParameter_fst_one hb hH rfl⟩

end AttainmentCarpet
