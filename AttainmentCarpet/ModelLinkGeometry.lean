module

public import AttainmentCarpet.ModelTileLinks
public import AttainmentCarpet.GridBallCounting

/-!
# Physical displacement across a link of model tiles

At a shared vertex or a singleton face the displacement is at most
four mesh units. At a deleted face both midpoints are within one fine
cell diameter of the same hole perimeter.
-/

public section

open Set

namespace AttainmentCarpet

private theorem euclidean_dist_le_of_coordinate_bound (x y : Carpet) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ j : Fin 2, |x.val j-y.val j| ≤ r) : dist x y ≤ 2*r := by
  have h₀ := (sq_le_sq₀ (abs_nonneg _) hr).mpr (h 0)
  have h₁ := (sq_le_sq₀ (abs_nonneg _) hr).mpr (h 1)
  change dist x.val y.val ≤ _
  apply (sq_le_sq₀ dist_nonneg (by positivity)).mp
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two,Real.dist_eq,sq_abs] at h₀ h₁ ⊢
  nlinarith only [h₀,h₁,sq_nonneg r]

private theorem dist_le_four_mul_gridSide_of_common_corner {n : ℕ} {a b : Vertex n} {u : GridCorner n}
    (ha : CellTouchesCorner a u) (hb : CellTouchesCorner b u) {x y : Carpet}
    (hx : x ∈ gridCellInCarpet a) (hy : y ∈ gridCellInCarpet b) :
    dist x y ≤ 4*((3 : ℝ)^n)⁻¹ := by
  have h₃ : (0 : ℝ) < 3^n := by positivity
  have castLe {i j : ℕ} (h : i ≤ j) : (i : ℝ) ≤ j := Nat.cast_le.mpr h
  have castLeSucc {i j : ℕ} (h : i ≤ j+1) : (i : ℝ) ≤ (j : ℝ)+1 := by exact_mod_cast h
  have bound (j : Fin 2) : |x.val j-y.val j| ≤ 2/((3:ℝ)^n) := by
    apply (le_div_iff₀ h₃).mpr
    rw [mul_comm,← abs_of_pos h₃,← abs_mul,mul_sub,abs_le]
    have hX := mem_gridSquare_iff.mp (gridCell_subset_gridSquare _ hx) j
    have hY := mem_gridSquare_iff.mp (gridCell_subset_gridSquare _ hy) j
    have ⟨ha₀,ha₁,ha₂,ha₃⟩ := ha
    have ⟨hb₀,hb₁,hb₂,hb₃⟩ := hb
    fin_cases j
    · change (a.val.1.val : ℝ) ≤ (3:ℝ)^n*x.val 0 ∧ (3:ℝ)^n*x.val 0 ≤ a.val.1.val+1 at hX
      change (b.val.1.val : ℝ) ≤ (3:ℝ)^n*y.val 0 ∧ (3:ℝ)^n*y.val 0 ≤ b.val.1.val+1 at hY
      change -(2 : ℝ) ≤ (3:ℝ)^n*x.val 0-(3:ℝ)^n*y.val 0 ∧
        (3:ℝ)^n*x.val 0-(3:ℝ)^n*y.val 0 ≤ 2
      constructor <;> linarith only [hX.1,hX.2,hY.1,hY.2,castLe ha₀,
        castLeSucc ha₁,castLe hb₀,castLeSucc hb₁]
    · change (a.val.2.val : ℝ) ≤ (3:ℝ)^n*x.val 1 ∧ (3:ℝ)^n*x.val 1 ≤ a.val.2.val+1 at hX
      change (b.val.2.val : ℝ) ≤ (3:ℝ)^n*y.val 1 ∧ (3:ℝ)^n*y.val 1 ≤ b.val.2.val+1 at hY
      change -(2 : ℝ) ≤ (3:ℝ)^n*x.val 1-(3:ℝ)^n*y.val 1 ∧
        (3:ℝ)^n*x.val 1-(3:ℝ)^n*y.val 1 ≤ 2
      constructor <;> linarith only [hX.1,hX.2,hY.1,hY.2,castLe ha₂,
        castLeSucc ha₃,castLe hb₂,castLeSucc hb₃]
  exact (euclidean_dist_le_of_coordinate_bound x y (by positivity) bound).trans_eq (by simp [div_eq_mul_inv]; ring)

theorem MissingBlock.dist_le_twice_physical_width {n : ℕ} (B : MissingBlock n) {x y : Carpet}
    (hx : x ∈ B.perimeter) (hy : y ∈ B.perimeter) :
    dist x y ≤ 2 * ((B.bounds.width : ℝ) / (3 : ℝ)^n) := by
  have h₃ : (0 : ℝ) < 3^n := by positivity
  apply euclidean_dist_le_of_coordinate_bound x y (by positivity)
  intro j
  apply (le_div_iff₀ h₃).mpr
  rw [mul_comm,← abs_of_pos h₃,← abs_mul,mul_sub,abs_le]
  obtain ⟨hx₀,hx₁,hx₂,hx₃,_⟩ := hx
  obtain ⟨hy₀,hy₁,hy₂,hy₃,_⟩ := hy
  fin_cases j
  · change -(B.bounds.width : ℝ) ≤ (3:ℝ)^n*x.val 0-(3:ℝ)^n*y.val 0 ∧
      (3:ℝ)^n*x.val 0-(3:ℝ)^n*y.val 0 ≤ B.bounds.width
    constructor <;> linarith only [hx₀,hx₁,hy₀,hy₁]
  · change -(B.bounds.width : ℝ) ≤ (3:ℝ)^n*x.val 1-(3:ℝ)^n*y.val 1 ∧
      (3:ℝ)^n*x.val 1-(3:ℝ)^n*y.val 1 ≤ B.bounds.width
    constructor <;> linarith only [hx₂,hx₃,hy₂,hy₃]

theorem TileEdgeLink.midpoints_close_or_peripheral {n : ℕ} (e g : ↥(edges n))
    (h : TileEdgeLink e.val g.val) :
    dist (edgeMidpointInCarpet e) (edgeMidpointInCarpet g) ≤ 4*((3 : ℝ)^n)⁻¹ ∨
      ∃ (B : MissingBlock n), B.Valid ∧
        ∃ x ∈ B.perimeter, ∃ y ∈ B.perimeter,
          dist (edgeMidpointInCarpet e) x ≤ 2*((3 : ℝ)^n)⁻¹ ∧
          dist (edgeMidpointInCarpet g) y ≤ 2*((3 : ℝ)^n)⁻¹ := by
  rcases h with ⟨v,hv,hv'⟩ | ⟨f,hf,hf'⟩
  · have hcell (s : ↥(edges n)) (h : v ∈ ({s.val.1,s.val.2} : Set _)) :
        edgeMidpointInCarpet s ∈ gridCellInCarpet v := by
      rcases mem_insert_iff.mp h with rfl | hv
      · exact (edgeMidpointInCarpet_mem_cells s).1
      · rw [mem_singleton_iff.mp hv]
        exact (edgeMidpointInCarpet_mem_cells s).2
    have h := dist_le_two_mul_gridSide_of_mem_cells (hcell e hv) (hcell g hv')
    exact Or.inl (h.trans (by gcongr; norm_num))
  · have hface (s : ↥(edges n)) (h : f ∈ ({leftFace s.val,rightFace s.val} : Set _)) :
        CellTouchesFace s.val.1 f := by
      rcases mem_insert_iff.mp h with rfl | hf
      · exact (cellTouchesFace_left_right s).1
      · rw [mem_singleton_iff.mp hf]
        exact (cellTouchesFace_left_right s).2.2.1
    obtain ⟨u,hu,huq⟩ := hface e hf
    obtain ⟨v,hv,hvq⟩ := hface g hf'
    rcases gridFace_eq_imp_common_block (huq.trans hvq.symm) with rfl | ⟨B,hB,hBu,hBv⟩
    · exact Or.inl (dist_le_four_mul_gridSide_of_common_corner hu hv
        (edgeMidpointInCarpet_mem_cells e).1 (edgeMidpointInCarpet_mem_cells g).1)
    · have hring (a : Vertex n) {z : GridCorner n} (hz : B.ContainsCorner z) (ha : CellTouchesCorner a z) :
          B.OuterRing a.val := B.outerRing_of_containsCorner_of_vertex hB hz a
            ⟨ha.1,ha.2.1⟩ ⟨ha.2.2.1,ha.2.2.2⟩
      obtain ⟨x,hx,hxc⟩ := B.exists_perimeter_point_in_ring_cell (hring _ hBu hu)
      obtain ⟨y,hy,hyc⟩ := B.exists_perimeter_point_in_ring_cell (hring _ hBv hv)
      exact Or.inr ⟨B,hB,x,hx,y,hy,dist_le_two_mul_gridSide_of_mem_cells
        (edgeMidpointInCarpet_mem_cells e).1 hxc,dist_le_two_mul_gridSide_of_mem_cells
        (edgeMidpointInCarpet_mem_cells g).1 hyc⟩

end AttainmentCarpet
