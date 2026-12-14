module

public import AttainmentCarpet.MissingBlocks

/-!
# Missing quadrants at a coarse grid corner

All missing quadrant squares at one interior corner belong to the same
deleted block. Their pattern is a Cartesian rectangle in the two
coordinates of the quadrants.
-/

public section

namespace AttainmentCarpet

/-- The coarse square in one of the four quadrants at an interior corner. -/
@[expose] def quadrantGrid {n : ℕ} (x y : ℕ) (hx₀ : 0 < x) (hx : x < 3 ^ n)
    (hy₀ : 0 < y) (hy : y < 3 ^ n) (q : Fin 2 × Fin 2) : Grid n :=
  (⟨x - 1 + q.1.val, by have h := q.1.isLt; omega⟩,
   ⟨y - 1 + q.2.val, by have h := q.2.isLt; omega⟩)

theorem quadrantGrid_touch {n : ℕ} {x y : ℕ} (hx₀ : 0 < x) (hx : x < 3 ^ n)
    (hy₀ : 0 < y) (hy : y < 3 ^ n) (p q : Fin 2 × Fin 2) :
    GridIndicesTouch (quadrantGrid x y hx₀ hx hy₀ hy p) (quadrantGrid x y hx₀ hx hy₀ hy q) := by
  have hp₁ := p.1.isLt
  have hp₂ := p.2.isLt
  have hq₁ := q.1.isLt
  have hq₂ := q.2.isLt
  change (x - 1 + p.1.val ≤ x - 1 + q.1.val + 1) ∧
    (x - 1 + q.1.val ≤ x - 1 + p.1.val + 1) ∧
    (y - 1 + p.2.val ≤ y - 1 + q.2.val + 1) ∧
    (y - 1 + q.2.val ≤ y - 1 + p.2.val + 1)
  omega

theorem exists_block_for_missing_quadrants {n : ℕ} {x y : ℕ} (hx₀ : 0 < x) (hx : x < 3 ^ n)
    (hy₀ : 0 < y) (hy : y < 3 ^ n) (q₀ : Fin 2 × Fin 2)
    (h₀ : ¬ IsRetained (quadrantGrid x y hx₀ hx hy₀ hy q₀)) :
    ∃ B : MissingBlock n, B.Valid ∧
      ∀ q : Fin 2 × Fin 2, ¬ IsRetained (quadrantGrid x y hx₀ hx hy₀ hy q) ↔
        B.Contains (quadrantGrid x y hx₀ hx hy₀ hy q) := by
  let g := quadrantGrid x y hx₀ hx hy₀ hy
  have hlabel {a : Grid n} (h : ¬ IsRetained a) :
      ∃ B : MissingBlock n, missingBlockLabel a = some B := by
    cases hB : missingBlockLabel a with
    | none => exact (h ((missingBlockLabel_eq_none_iff a).mp hB)).elim
    | some B => exact ⟨B, rfl⟩
  obtain ⟨B, hB⟩ := hlabel h₀
  have hBvalid := ((missingBlockLabel_eq_some_iff (g q₀) B).mp hB).1
  refine ⟨B, hBvalid, fun q ↦ ⟨?_, ?_⟩⟩
  · intro hn
    obtain ⟨A, hA⟩ := hlabel hn
    have he := missingBlock_eq_of_indices_touch (quadrantGrid_touch hx₀ hx hy₀ hy q₀ q) hB hA
    exact he.symm ▸ ((missingBlockLabel_eq_some_iff (g q) A).mp hA).2
  · intro hA hret
    have hsome := (missingBlockLabel_eq_some_iff (g q) B).mpr ⟨hBvalid, hA⟩
    rw [(missingBlockLabel_eq_none_iff (g q)).mpr hret] at hsome
    contradiction

theorem all_quadrants_missing_of_opposite_missing {n : ℕ} {x y : ℕ}
    (hx₀ : 0 < x) (hx : x < 3 ^ n) (hy₀ : 0 < y) (hy : y < 3 ^ n)
    {a b : Fin 2 × Fin 2} (h₁ : a.1 ≠ b.1) (h₂ : a.2 ≠ b.2)
    (ha : ¬ IsRetained (quadrantGrid x y hx₀ hx hy₀ hy a))
    (hb : ¬ IsRetained (quadrantGrid x y hx₀ hx hy₀ hy b)) :
    ∀ q : Fin 2 × Fin 2, ¬ IsRetained (quadrantGrid x y hx₀ hx hy₀ hy q) := by
  obtain ⟨B, _, hB⟩ := exists_block_for_missing_quadrants hx₀ hx hy₀ hy a ha
  intro q
  apply (hB q).mpr
  have hBa := (hB a).mp ha
  have hBb := (hB b).mp hb
  have h₁' : a.1.val ≠ b.1.val := fun h ↦ h₁ (Fin.ext h)
  have h₂' : a.2.val ≠ b.2.val := fun h ↦ h₂ (Fin.ext h)
  have ha₁ := a.1.isLt
  have ha₂ := a.2.isLt
  have hb₁ := b.1.isLt
  have hb₂ := b.2.isLt
  have hq₁ := q.1.isLt
  have hq₂ := q.2.isLt
  simp only [MissingBlock.Contains, quadrantGrid] at hBa hBb ⊢
  omega

end AttainmentCarpet
