module

public import AttainmentCarpet.ClosedAnnulusOscillation
public import AttainmentCarpet.CellCounting
public import AttainmentCarpet.PartialAnnulusGrid

/-!
# Place the four-quadrant buffer near a chosen small square

Rounding a cell center to the nearest grid corner at two fewer levels
places all touching neighbors in the interior of the fixed outer ring.
-/

public section

open Function Relation Set

namespace AttainmentCarpet

/-- In units of the small square, the coarse grid has spacing nine. -/
@[expose] def nearestAnnulusCorner (a : ℕ) : ℕ := (a + 5) / 9

theorem nearestAnnulusCorner_bounds (a : ℕ) :
    9 * nearestAnnulusCorner a ≤ a + 5 ∧ a ≤ 9 * nearestAnnulusCorner a + 3 := by
  unfold nearestAnnulusCorner
  omega

theorem nearestAnnulusCorner_strictly_inside {k a : ℕ}
    (ha : 25 ≤ a) (ha' : a + 25 < 3 ^ (k + 2)) :
    0 < nearestAnnulusCorner a ∧ nearestAnnulusCorner a < 3 ^ k := by
  unfold nearestAnnulusCorner
  rw [pow_add] at ha'
  change a + 25 < 3 ^ k * 9 at ha'
  omega

theorem gridIndices_close_of_touchingNeighborhood {n : ℕ} {a b : Vertex n}
    (h : TouchingNeighborhood a b) (j : Fin 2) :
    gridIndex a j ≤ gridIndex b j + 1 ∧ gridIndex b j ≤ gridIndex a j + 1 := by
  rcases h with rfl | ⟨hne, hmeet⟩
  · exact ⟨Nat.le_succ _, Nat.le_succ _⟩
  · rw [gridCell_inter_eq_gridSquare_inter hne] at hmeet
    exact (gridSquare_inter_nonempty_iff a b).mp hmeet j

theorem gridIndices_close_of_two_touchingNeighborhoods {n : ℕ} {a b c : Vertex n}
    (hab : TouchingNeighborhood a b)
    (hc : TouchingNeighborhood a c ∨ TouchingNeighborhood b c) (j : Fin 2) :
    gridIndex a j ≤ gridIndex c j + 2 ∧ gridIndex c j ≤ gridIndex a j + 2 := by
  rcases hc with hca | hcb
  · have h := gridIndices_close_of_touchingNeighborhood hca j
    omega
  · have h₁ := gridIndices_close_of_touchingNeighborhood hab j
    have h₂ := gridIndices_close_of_touchingNeighborhood hcb j
    omega

theorem annulusCore_of_subcell_of_two_touchingNeighborhoods {k m : ℕ} {a b c : Vertex (k + 2)}
    (hab : TouchingNeighborhood a b) (hc : TouchingNeighborhood a c ∨ TouchingNeighborhood b c)
    (hx : 0 < nearestAnnulusCorner (gridIndex a 0)) (hy : 0 < nearestAnnulusCorner (gridIndex a 1))
    (z : Vertex m) :
    AnnulusCore m (nearestAnnulusCorner (gridIndex a 0) - 1)
      (nearestAnnulusCorner (gridIndex a 1) - 1)
      (gridIndex (subcellVertex c z) 0) (gridIndex (subcellVertex c z) 1) := by
  have hdim (j : Fin 2) (hj : 0 < nearestAnnulusCorner (gridIndex a j)) :
      gridIndex (subcellVertex c z) j ∈
        Icc (3 ^ m * (9 * (nearestAnnulusCorner (gridIndex a j) - 1) + 1) + 1)
          (3 ^ m * (9 * (nearestAnnulusCorner (gridIndex a j) - 1) + 17) - 1) := by
    let d := nearestAnnulusCorner (gridIndex a j) - 1
    have hd : nearestAnnulusCorner (gridIndex a j) = d + 1 := (Nat.sub_add_cancel hj).symm
    have ha := nearestAnnulusCorner_bounds (gridIndex a j)
    have hclose := gridIndices_close_of_two_touchingNeighborhoods hab hc j
    rw [hd, Nat.mul_succ] at ha
    have hl : 9 * d + 2 ≤ gridIndex c j := by omega
    have hh : gridIndex c j + 1 ≤ 9 * d + 17 := by omega
    have hW := grid_width_pos m
    have hz : gridIndex z j < 3 ^ m := by
      fin_cases j
      · exact z.val.1.isLt
      · exact z.val.2.isLt
    have hl' := Nat.mul_le_mul_left (3 ^ m) hl
    have hh' := Nat.mul_le_mul_left (3 ^ m) hh
    rw [Nat.mul_add, Nat.mul_one] at hh'
    change 3 ^ m * (9 * d + 1) + 1 ≤ gridIndex (subcellVertex c z) j ∧
      gridIndex (subcellVertex c z) j ≤ 3 ^ m * (9 * d + 17) - 1
    rw [gridIndex_subcellVertex, Nat.mul_add, Nat.mul_one]
    rw [Nat.mul_add] at hl'
    omega
  exact ⟨hdim 0 hx, hdim 1 hy⟩

theorem exists_retained_nearest_quadrant {k : ℕ} (a : Vertex (k + 2))
    (hx₀ : 0 < nearestAnnulusCorner (gridIndex a 0))
    (hx : nearestAnnulusCorner (gridIndex a 0) < 3 ^ k)
    (hy₀ : 0 < nearestAnnulusCorner (gridIndex a 1))
    (hy : nearestAnnulusCorner (gridIndex a 1) < 3 ^ k) :
    ∃ q, IsRetained (quadrantGrid (nearestAnnulusCorner (gridIndex a 0))
      (nearestAnnulusCorner (gridIndex a 1)) hx₀ hx hy₀ hy q) := by
  obtain ⟨⟨b, c⟩, he⟩ := (bijective_subcellVertex_prod k 2).2 a
  have hpre (j : Fin 2) (hj : 0 < nearestAnnulusCorner (gridIndex a j)) :
      nearestAnnulusCorner (gridIndex a j) - 1 ≤ gridIndex b j ∧
        gridIndex b j ≤ nearestAnnulusCorner (gridIndex a j) := by
    have h := gridIndex_subcellVertex_div b c j
    change subcellVertex b c = a at he
    rw [he] at h
    change gridIndex a j / 9 = gridIndex b j at h
    rw [← h]
    unfold nearestAnnulusCorner
    omega
  let x := nearestAnnulusCorner (gridIndex a 0)
  let y := nearestAnnulusCorner (gridIndex a 1)
  have h₁ := hpre 0 hx₀
  have h₂ := hpre 1 hy₀
  change x - 1 ≤ gridIndex b 0 ∧ gridIndex b 0 ≤ x at h₁
  change y - 1 ≤ gridIndex b 1 ∧ gridIndex b 1 ≤ y at h₂
  let q : Fin 2 × Fin 2 := (⟨gridIndex b 0 - (x - 1), by omega⟩, ⟨gridIndex b 1 - (y - 1), by omega⟩)
  have hq : quadrantGrid x y hx₀ hx hy₀ hy q = b.val := by
    apply Prod.ext <;> apply Fin.ext
    · change x - 1 + (gridIndex b 0 - (x - 1)) = gridIndex b 0
      omega
    · change y - 1 + (gridIndex b 1 - (y - 1)) = gridIndex b 1
      omega
  exact ⟨q, hq.symm ▸ b.property⟩

end AttainmentCarpet
