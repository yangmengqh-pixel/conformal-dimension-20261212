module

public import AttainmentCarpet.AnnulusOffsets
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.FinCases

/-!
# A missing quadrant or two adjacent missing quadrants leave one ring chain

The four quadrant portions of the outer ring have seventeen blocks
each. Rotating the starting point puts all retained portions first.
-/

public section

namespace AttainmentCarpet

/-- Quadrants in counterclockwise order, starting at lower right. -/
@[expose] def annulusAngularQuadrant (i : Fin 4) : Fin 2 × Fin 2 :=
  if i.val = 0 then (1, 0) else if i.val = 1 then (1, 1)
  else if i.val = 2 then (0, 1) else (0, 0)

theorem annulusAngularQuadrant_surjective : ∀ q : Fin 2 × Fin 2, ∃ i, annulusAngularQuadrant i = q := by
  decide

theorem annulusAngularQuadrant_opposite : ∀ i : Fin 4,
    (annulusAngularQuadrant i).1 ≠ (annulusAngularQuadrant (i + 2)).1 ∧
      (annulusAngularQuadrant i).2 ≠ (annulusAngularQuadrant (i + 2)).2 := by
  decide

@[expose] def annulusAngularIndex (i : Fin 68) : Fin 4 :=
  ⟨((i.val + 59) % 68) / 17, by have h := Nat.mod_lt (i.val + 59) (by decide : 0 < 68); omega⟩

theorem annulusAngularQuadrant_eq : ∀ i : Fin 68,
    annulusAngularQuadrant (annulusAngularIndex i) = annulusQuadrant i := by
  decide

/-- Start reading the ring at the first cell of the indicated quadrant. -/
@[expose] def annulusShift (start : Fin 4) (i : Fin 68) : Fin 68 :=
  ⟨(9 + 17 * start.val + i.val) % 68, Nat.mod_lt _ (by decide)⟩

theorem annulusShift_injective (start : Fin 4) : Function.Injective (annulusShift start) := by
  intro i j h
  apply Fin.ext
  have hd : 9 + 17 * start.val + i.val ≡ 9 + 17 * start.val + j.val [MOD 68] := congrArg Fin.val h
  have hval := hd.add_left_cancel' (9 + 17 * start.val)
  change i.val % 68 = j.val % 68 at hval
  rwa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] at hval

theorem annulusShift_succ : ∀ (start : Fin 4) (i : Fin 68),
    annulusShift start (annulusNext i) = annulusNext (annulusShift start i) := by
  decide

/-- Side neighbors of two integer positions. -/
@[expose] def OffsetNeighbors (a b : ℕ × ℕ) : Prop :=
  (b.1 = a.1 + 1 ∧ b.2 = a.2) ∨ (b.2 = a.2 + 1 ∧ b.1 = a.1) ∨
    (a.1 = b.1 + 1 ∧ a.2 = b.2) ∨ (a.2 = b.2 + 1 ∧ a.1 = b.1)

instance (a b : ℕ × ℕ) : Decidable (OffsetNeighbors a b) :=
  inferInstanceAs (Decidable ((b.1 = a.1 + 1 ∧ b.2 = a.2) ∨ (b.2 = a.2 + 1 ∧ b.1 = a.1) ∨
    (a.1 = b.1 + 1 ∧ a.2 = b.2) ∨ (a.2 = b.2 + 1 ∧ a.1 = b.1)))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem annulusOffset_neighbors_are_consecutive : ∀ i j : Fin 68,
    OffsetNeighbors (annulusOffset i) (annulusOffset j) →
      j = annulusNext i ∨ i = annulusNext j := by
  decide

theorem shifted_annulusOffset_neighbors_are_consecutive (start : Fin 4) {i j : Fin 68}
    (h : OffsetNeighbors (annulusOffset (annulusShift start i)) (annulusOffset (annulusShift start j))) :
    j = annulusNext i ∨ i = annulusNext j := by
  have h' := annulusOffset_neighbors_are_consecutive _ _ h
  rw [← annulusShift_succ start i, ← annulusShift_succ start j] at h'
  exact h'.elim (fun h ↦ Or.inl (annulusShift_injective start h))
    (fun h ↦ Or.inr (annulusShift_injective start h))

/-- Retaining two quadrants gives a length-thirty-four chain, and
retaining three gives a length-fifty-one chain. -/
@[expose] def partialAnnulusLength (two : Bool) : ℕ := if two then 34 else 51

theorem partialAnnulusLength_bounds (two : Bool) : 1 < partialAnnulusLength two ∧ partialAnnulusLength two < 68 := by
  cases two <;> decide

private theorem partialAnnulus_pattern_masks :
    ∀ (a b c d : Bool),
    let R : Fin 4 → Bool := ![a, b, c, d]
    (∃ i : Fin 4, R i = true) →
    (∃ i : Fin 4, R i = false) →
    (∀ i : Fin 4, R i = false → R (i + 2) = true) →
    ∃ (start : Fin 4) (two : Bool), ∀ i : Fin 68,
      R (annulusAngularIndex (annulusShift start i)) = true ↔ i.val < partialAnnulusLength two := by
  decide

theorem partialAnnulus_pattern {R : Fin 4 → Bool}
    (hex : ∃ i : Fin 4, R i = true) (hmiss : ∃ i : Fin 4, R i = false)
    (hopp : ∀ i : Fin 4, R i = false → R (i + 2) = true) :
    ∃ (start : Fin 4) (two : Bool), ∀ i : Fin 68,
      R (annulusAngularIndex (annulusShift start i)) = true ↔ i.val < partialAnnulusLength two := by
  have hR : (![R 0, R 1, R 2, R 3] : Fin 4 → Bool) = R := by
    funext i
    fin_cases i <;> rfl
  have h := partialAnnulus_pattern_masks (R 0) (R 1) (R 2) (R 3)
  rw [hR] at h
  exact h hex hmiss hopp

theorem exists_partialAnnulus_retained_chunk {n : ℕ} {x y : ℕ}
    (hx₀ : 0 < x) (hx : x < 3 ^ n) (hy₀ : 0 < y) (hy : y < 3 ^ n)
    (hex : ∃ q, IsRetained (quadrantGrid x y hx₀ hx hy₀ hy q))
    (hmiss : ∃ q, ¬ IsRetained (quadrantGrid x y hx₀ hx hy₀ hy q)) :
    ∃ (start : Fin 4) (two : Bool), ∀ i : Fin 68,
      IsRetained (quadrantGrid x y hx₀ hx hy₀ hy (annulusQuadrant (annulusShift start i))) ↔
        i.val < partialAnnulusLength two := by
  let g := quadrantGrid x y hx₀ hx hy₀ hy
  let R (i : Fin 4) : Bool := decide (IsRetained (g (annulusAngularQuadrant i)))
  have hR (i : Fin 4) : R i = true ↔ IsRetained (g (annulusAngularQuadrant i)) := by
    change (decide (IsRetained _) = true) ↔ _
    simp
  have hex' : ∃ i : Fin 4, R i = true := by
    obtain ⟨q, hq⟩ := hex
    obtain ⟨i, rfl⟩ := annulusAngularQuadrant_surjective q
    exact ⟨i, (hR i).mpr hq⟩
  have hmiss' : ∃ i : Fin 4, R i = false := by
    obtain ⟨q, hq⟩ := hmiss
    obtain ⟨i, rfl⟩ := annulusAngularQuadrant_surjective q
    exact ⟨i, Bool.eq_false_iff.mpr (fun he ↦ hq ((hR i).mp he))⟩
  have hopp (i : Fin 4) (hi : R i = false) : R (i + 2) = true := by
    apply (hR _).mpr
    by_contra hn
    have hni : ¬ IsRetained (g (annulusAngularQuadrant i)) := fun h ↦
      Bool.false_ne_true (hi.symm.trans ((hR i).mpr h))
    obtain ⟨q, hq⟩ := hex
    exact (all_quadrants_missing_of_opposite_missing hx₀ hx hy₀ hy
      (annulusAngularQuadrant_opposite i).1 (annulusAngularQuadrant_opposite i).2 hni hn q) hq
  obtain ⟨start, two, hchunk⟩ := partialAnnulus_pattern hex' hmiss' hopp
  refine ⟨start, two, fun i ↦ ?_⟩
  rw [← annulusAngularQuadrant_eq, ← hR]
  exact hchunk i

end AttainmentCarpet
