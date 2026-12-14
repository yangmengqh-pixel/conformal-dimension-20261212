module

public import AttainmentCarpet.BufferedVoltage
public import AttainmentCarpet.MetricWindows

/-!
# Fine cells and edges contained in coarse grid windows

The endpoint cells of a side edge are within two fine mesh steps.
Windows of fixed coarse radius contain the full voltage and stream
buffers, including their edge midpoints.
-/

public section

open Set

namespace AttainmentCarpet

theorem coarse_scaled_cell_coordinate_bounds {k m : ℕ} {a : Vertex (k + m)} {z : Carpet}
    (hz : z ∈ gridCellInCarpet a) (j : Fin 2) :
    (gridIndex a j : ℝ) ≤ (3 : ℝ) ^ m * ((3 : ℝ) ^ k * z.val j) ∧
    (3 : ℝ) ^ m * ((3 : ℝ) ^ k * z.val j) ≤ gridIndex a j + 1 := by
  simpa only [pow_add, mul_assoc, mul_comm ((3 : ℝ) ^ k) ((3 : ℝ) ^ m)] using
    mem_gridSquare_iff.mp (gridCell_subset_gridSquare a hz) j

theorem gridIndices_side_adj_close {n : ℕ} {a b : Vertex n} (h : (sideGraph n).Adj a b) (j : Fin 2) :
    gridIndex a j ≤ gridIndex b j + 1 ∧ gridIndex b j ≤ gridIndex a j + 1 := by
  have hedge {a b : Vertex n} (h : IsSideEdge a b) (j : Fin 2) :
      gridIndex a j ≤ gridIndex b j + 1 ∧ gridIndex b j ≤ gridIndex a j + 1 := by
    rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · have h₀ : gridIndex b 0 = gridIndex a 0 + 1 := hx
      have h₁ : gridIndex b 1 = gridIndex a 1 := congrArg Fin.val hy
      fin_cases j
      · change gridIndex a 0 ≤ gridIndex b 0 + 1 ∧ gridIndex b 0 ≤ gridIndex a 0 + 1
        omega
      · change gridIndex a 1 ≤ gridIndex b 1 + 1 ∧ gridIndex b 1 ≤ gridIndex a 1 + 1
        omega
    · have h₀ : gridIndex b 0 = gridIndex a 0 := congrArg Fin.val hx
      have h₁ : gridIndex b 1 = gridIndex a 1 + 1 := hy
      fin_cases j
      · change gridIndex a 0 ≤ gridIndex b 0 + 1 ∧ gridIndex b 0 ≤ gridIndex a 0 + 1
        omega
      · change gridIndex a 1 ≤ gridIndex b 1 + 1 ∧ gridIndex b 1 ≤ gridIndex a 1 + 1
        omega
  exact h.elim (fun h ↦ hedge h j) (fun h ↦ (hedge h j).symm)

theorem coarse_cell_sample_coord_abs_sub_le_two {k m : ℕ} {a b : Vertex (k + m)}
    (hab : ∀ j, gridIndex a j ≤ gridIndex b j + 1 ∧ gridIndex b j ≤ gridIndex a j + 1)
    {w z : Carpet} (hw : w ∈ gridCellInCarpet a) (hz : z ∈ gridCellInCarpet b) (j : Fin 2) :
    |(3 : ℝ) ^ k * z.val j - (3 : ℝ) ^ k * w.val j| ≤ 2 := by
  have h₁ := coarse_scaled_cell_coordinate_bounds hw j
  have h₂ := coarse_scaled_cell_coordinate_bounds hz j
  have hh₁ : (gridIndex a j : ℝ) ≤ gridIndex b j + 1 := by exact_mod_cast (hab j).1
  have hh₂ : (gridIndex b j : ℝ) ≤ gridIndex a j + 1 := by exact_mod_cast (hab j).2
  have hM : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
  have hlo : -(2 : ℝ) ≤ (3 : ℝ) ^ m * ((3 : ℝ) ^ k * z.val j - (3 : ℝ) ^ k * w.val j) := by
    rw [mul_sub]
    linarith only [h₁.2, h₂.1, hh₁]
  have hhi : (3 : ℝ) ^ m * ((3 : ℝ) ^ k * z.val j - (3 : ℝ) ^ k * w.val j) ≤ 2 := by
    rw [mul_sub]
    linarith only [h₂.2, h₁.1, hh₂]
  apply abs_le.mpr
  constructor
  · apply le_of_not_gt
    intro hbad
    have hc := mul_lt_mul_of_pos_left hbad (by positivity : (0 : ℝ) < 3 ^ m)
    nlinarith only [hc, hlo, hM]
  · apply le_of_not_gt
    intro hbad
    have hc := mul_lt_mul_of_pos_left hbad (by positivity : (0 : ℝ) < 3 ^ m)
    nlinarith only [hc, hhi, hM]

theorem gridCell_subset_enlarged_gridWindow {k m : ℕ} {a : Vertex k} {u v : Vertex (k + m)}
    (huv : u = v ∨ (sideGraph (k + m)).Adj u v)
    {r : ℝ} {w : Carpet} (hw : w ∈ gridCellInCarpet u) (hwr : w ∈ GridWindow a r) :
    gridCellInCarpet v ⊆ GridWindow a (r + 2) := by
  have hclose (j : Fin 2) : gridIndex u j ≤ gridIndex v j + 1 ∧ gridIndex v j ≤ gridIndex u j + 1 :=
    huv.elim (fun h ↦ h ▸ ⟨Nat.le_succ _, Nat.le_succ _⟩) (fun h ↦ gridIndices_side_adj_close h j)
  intro z hz j
  have h := coarse_cell_sample_coord_abs_sub_le_two hclose hw hz j
  calc
    _ = |((3 : ℝ) ^ k * z.val j - (3 : ℝ) ^ k * w.val j) +
        ((3 : ℝ) ^ k * w.val j - gridIndex a j)| := by congr 1; ring
    _ ≤ 2 + r := (abs_add_le _ _).trans (add_le_add h (hwr j))
    _ = r + 2 := add_comm _ _

theorem gridCell_subset_inner_gridWindow_of_buffered {k m : ℕ} {a b : Vertex k}
    (hab : TouchingNeighborhood a b) {u v : Vertex (k + m)}
    (hu : InFineBlocks (fun c ↦ TouchingNeighborhood a c ∨ TouchingNeighborhood b c) u)
    (huv : u = v ∨ (sideGraph (k + m)).Adj u v) :
    gridCellInCarpet v ⊆ GridWindow a 4 := by
  obtain ⟨c, d, hc, rfl⟩ := hu
  intro z hz j
  have hclose := gridIndices_close_of_two_touchingNeighborhoods hab hc j
  have hM : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
  have hM' : (0 : ℝ) < 3 ^ m := by positivity
  have hd : (gridIndex d j : ℝ) < 3 ^ m := by fin_cases j <;> exact_mod_cast
    (show (gridIndex d _) < 3 ^ m from (by first | exact d.val.1.isLt | exact d.val.2.isLt))
  have hs : (gridIndex (subcellVertex c d) j : ℝ) = (3 : ℝ) ^ m * gridIndex c j + gridIndex d j := by
    exact_mod_cast gridIndex_subcellVertex c d j
  have h₁ : (gridIndex (subcellVertex c d) j : ℝ) ≤ (gridIndex v j : ℝ) + 1 ∧
      (gridIndex v j : ℝ) ≤ (gridIndex (subcellVertex c d) j : ℝ) + 1 := by
    have h := huv.elim (fun h ↦ h ▸ ⟨Nat.le_succ _, Nat.le_succ _⟩)
      (fun h ↦ gridIndices_side_adj_close h j)
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  have hz' := coarse_scaled_cell_coordinate_bounds hz j
  have hl : (gridIndex a j : ℝ) ≤ gridIndex c j + 2 := by exact_mod_cast hclose.1
  have hh : (gridIndex c j : ℝ) ≤ gridIndex a j + 2 := by exact_mod_cast hclose.2
  have hllo := mul_le_mul_of_nonneg_left hl hM'.le
  have hhhi := mul_le_mul_of_nonneg_left hh hM'.le
  have hdn : 0 ≤ (gridIndex d j : ℝ) := by positivity
  have hd' : (gridIndex d j : ℝ) + 1 ≤ 3 ^ m := by
    exact_mod_cast (show gridIndex d j + 1 ≤ 3 ^ m by exact_mod_cast hd)
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_right₀ hM').mp
    rw [mul_sub]
    nlinarith only [hz'.1, h₁.1, hs, hllo, hdn, hM]
  · apply (mul_le_mul_iff_right₀ hM').mp
    rw [mul_sub]
    nlinarith only [hz'.2, h₁.2, hs, hhhi, hd', hM]

/-- Edges both of whose associated cells are contained in the given window. -/
@[expose] noncomputable def gridWindowEdges {k : ℕ} (a : Vertex k) (m : ℕ) (r : ℝ) :
    Finset (Vertex (k + m) × Vertex (k + m)) := by
  classical
  exact (edges (k + m)).filter fun e ↦
    gridCellInCarpet e.1 ⊆ GridWindow a r ∧ gridCellInCarpet e.2 ⊆ GridWindow a r

theorem gridWindowEdges_subset {k : ℕ} (a : Vertex k) (m : ℕ) (r : ℝ) :
    gridWindowEdges a m r ⊆ edges (k + m) := by
  classical
  exact Finset.filter_subset _ _

theorem edgeMidpoint_mem_gridWindow_of_mem_gridWindowEdges {k m : ℕ} {a : Vertex k} {r : ℝ}
    (e : {e // e ∈ edges (k + m)}) (he : e.val ∈ gridWindowEdges a m r) :
    edgeMidpointInCarpet e ∈ GridWindow a r := by
  classical
  exact (Finset.mem_filter.mp he).2.1 (edgeMidpointInCarpet_mem_cells e).1

theorem gridCell_subset_gridWindow_of_annulus_endpoint {k m : ℕ} {a : Vertex (k + 2)}
    (hcorner : ∀ j, 0 < nearestAnnulusCorner (gridIndex a j))
    {u v : Vertex ((k + 2) + m)}
    (hu : InAnnulusSquare m (nearestAnnulusCorner (gridIndex a 0) - 1)
      (nearestAnnulusCorner (gridIndex a 1) - 1) u)
    (huv : u = v ∨ (sideGraph ((k + 2) + m)).Adj u v) :
    gridCellInCarpet v ⊆ GridWindow a 20 := by
  intro z hz j
  let c := nearestAnnulusCorner (gridIndex a j) - 1
  have hc : nearestAnnulusCorner (gridIndex a j) = c + 1 := (Nat.sub_add_cancel (hcorner j)).symm
  have hnear := nearestAnnulusCorner_bounds (gridIndex a j)
  rw [hc, Nat.mul_succ] at hnear
  have hmin : gridIndex a j ≤ 9 * c + 12 := by omega
  have hmax : 9 * c + 18 ≤ gridIndex a j + 14 := by omega
  have hbounds : 3 ^ m * (9 * c) ≤ gridIndex u j ∧ gridIndex u j < 3 ^ m * (9 * c + 18) := by
    fin_cases j
    · exact ⟨hu.1, hu.2.1⟩
    · exact ⟨hu.2.2.1, hu.2.2.2⟩
  have hlo : (3 : ℝ) ^ m * (9 * (c : ℝ)) ≤ gridIndex u j := by exact_mod_cast hbounds.1
  have hhi : (gridIndex u j : ℝ) + 1 ≤ (3 : ℝ) ^ m * (9 * (c : ℝ) + 18) := by
    exact_mod_cast hbounds.2
  have hmin' : (gridIndex a j : ℝ) ≤ 9 * (c : ℝ) + 12 := by exact_mod_cast hmin
  have hmax' : 9 * (c : ℝ) + 18 ≤ (gridIndex a j : ℝ) + 14 := by exact_mod_cast hmax
  have hv := huv.elim (fun h ↦ h ▸ ⟨Nat.le_succ (gridIndex u j), Nat.le_succ (gridIndex u j)⟩)
    (fun h ↦ gridIndices_side_adj_close h j)
  have hv₁ : (gridIndex u j : ℝ) ≤ gridIndex v j + 1 := by exact_mod_cast hv.1
  have hv₂ : (gridIndex v j : ℝ) ≤ gridIndex u j + 1 := by exact_mod_cast hv.2
  have hz' := coarse_scaled_cell_coordinate_bounds hz j
  have hM : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
  have hM' : (0 : ℝ) < 3 ^ m := by positivity
  have hmlo := mul_le_mul_of_nonneg_left hmin' hM'.le
  have hmhi := mul_le_mul_of_nonneg_left hmax' hM'.le
  apply abs_le.mpr
  constructor
  · apply (mul_le_mul_iff_right₀ hM').mp
    rw [mul_sub]
    nlinarith only [hz'.1, hv₁, hlo, hmlo, hM]
  · apply (mul_le_mul_iff_right₀ hM').mp
    rw [mul_sub]
    nlinarith only [hz'.2, hv₂, hhi, hmhi, hM]

theorem annulusSquareEdges_subset_gridWindowEdges {k m : ℕ} (a : Vertex (k + 2))
    (hcorner : ∀ j, 0 < nearestAnnulusCorner (gridIndex a j)) :
    annulusSquareEdges k m (nearestAnnulusCorner (gridIndex a 0) - 1)
      (nearestAnnulusCorner (gridIndex a 1) - 1) ⊆ gridWindowEdges a m 20 := by
  classical
  intro e he
  obtain ⟨hmem, hinside⟩ := Finset.mem_filter.mp he
  have hAdj : (sideGraph ((k + 2) + m)).Adj e.1 e.2 := Or.inl (Finset.mem_filter.mp hmem).2
  apply Finset.mem_filter.mpr
  refine ⟨hmem, ?_⟩
  rcases hinside with h | h
  · exact ⟨gridCell_subset_gridWindow_of_annulus_endpoint hcorner h (Or.inl rfl),
      gridCell_subset_gridWindow_of_annulus_endpoint hcorner h (Or.inr hAdj)⟩
  · exact ⟨gridCell_subset_gridWindow_of_annulus_endpoint hcorner h (Or.inr hAdj.symm),
      gridCell_subset_gridWindow_of_annulus_endpoint hcorner h (Or.inl rfl)⟩

end AttainmentCarpet
