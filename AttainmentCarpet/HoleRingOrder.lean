module

public import AttainmentCarpet.HoleRings

/-!
# Enumerate the fine ring in cyclic order

The index starts at the lower left and increases along the bottom,
right, top and left rows. Corners are counted once before returning to
the initial vertex.
-/

public section

namespace AttainmentCarpet

@[expose] def MissingBlock.ringLength {n : ℕ} (B : MissingBlock n) : ℕ :=
  4 * (B.bounds.width + 1)

theorem MissingBlock.ringLength_pos {n : ℕ} (B : MissingBlock n) : 0 < B.ringLength := by
  unfold MissingBlock.ringLength
  omega

/-- Positions of the consecutive fine vertices of the deleted block's ring. -/
@[expose] def MissingBlock.ringPosition {n : ℕ} (B : MissingBlock n) (i : ℕ) : ℕ × ℕ :=
  let d := B.bounds
  let l := d.width + 1
  if i < l then (d.x - 1 + i, d.y - 1)
  else if i < 2 * l then (d.x + d.width, d.y - 1 + (i - l))
  else if i < 3 * l then (d.x + d.width - (i - 2 * l), d.y + d.width)
  else (d.x - 1, d.y + d.width - (i - 3 * l))

theorem MissingBlock.ringPosition_bounds {n : ℕ} (B : MissingBlock n) {i : ℕ}
    (hi : i ≤ B.ringLength) :
    B.bounds.x - 1 ≤ (B.ringPosition i).1 ∧ (B.ringPosition i).1 ≤ B.bounds.x + B.bounds.width ∧
      B.bounds.y - 1 ≤ (B.ringPosition i).2 ∧ (B.ringPosition i).2 ≤ B.bounds.y + B.bounds.width ∧
      ((B.ringPosition i).1 = B.bounds.x - 1 ∨ (B.ringPosition i).1 = B.bounds.x + B.bounds.width ∨
        (B.ringPosition i).2 = B.bounds.y - 1 ∨ (B.ringPosition i).2 = B.bounds.y + B.bounds.width) := by
  obtain ⟨_, hx, _, hy, _⟩ := B.bounds_strictly_inside
  unfold MissingBlock.ringLength at hi
  dsimp only [MissingBlock.ringPosition]
  split_ifs <;> dsimp <;> omega

theorem MissingBlock.ringPosition_eq_iff {n : ℕ} (B : MissingBlock n) {i j : ℕ}
    (hi : i ≤ B.ringLength) (hj : j ≤ B.ringLength) :
    B.ringPosition i = B.ringPosition j ↔ i = j ∨
      (i = 0 ∧ j = B.ringLength) ∨ (i = B.ringLength ∧ j = 0) := by
  obtain ⟨_, hx, _, hy, _⟩ := B.bounds_strictly_inside
  unfold MissingBlock.ringLength at hi hj ⊢
  dsimp only [MissingBlock.ringPosition]
  split_ifs <;> simp only [Prod.mk.injEq, and_true, true_and] <;> omega

theorem MissingBlock.ringPosition_step {n : ℕ} (B : MissingBlock n) {i : ℕ}
    (hi : i < B.ringLength) :
    let a := B.ringPosition i
    let b := B.ringPosition (i + 1)
    (b.1 = a.1 + 1 ∧ b.2 = a.2) ∨ (b.2 = a.2 + 1 ∧ b.1 = a.1) ∨
      (a.1 = b.1 + 1 ∧ a.2 = b.2) ∨ (a.2 = b.2 + 1 ∧ a.1 = b.1) := by
  obtain ⟨_, hx, _, hy, _⟩ := B.bounds_strictly_inside
  unfold MissingBlock.ringLength at hi
  dsimp only [MissingBlock.ringPosition]
  split_ifs <;> dsimp <;> omega

/-- The retained fine vertex at the given ring index, including closure. -/
@[expose] def MissingBlock.ringVertex {n : ℕ} (B : MissingBlock n) (hB : B.Valid) (i : ℕ)
    (hi : i ≤ B.ringLength) : Vertex n :=
  let h := B.ringPosition_bounds hi
  let hsize := B.bounds_strictly_inside
  let a : Grid n := (⟨(B.ringPosition i).1, h.2.1.trans_lt hsize.2.2.1⟩,
    ⟨(B.ringPosition i).2, h.2.2.2.1.trans_lt hsize.2.2.2.2⟩)
  ⟨a, MissingBlock.isRetained_of_outerRing hB h⟩

theorem MissingBlock.ringVertex_outerRing {n : ℕ} (B : MissingBlock n) (hB : B.Valid) (i : ℕ)
    (hi : i ≤ B.ringLength) : B.OuterRing (B.ringVertex hB i hi).val :=
  B.ringPosition_bounds hi

theorem MissingBlock.ringVertex_close {n : ℕ} (B : MissingBlock n) (hB : B.Valid) :
    B.ringVertex hB B.ringLength le_rfl = B.ringVertex hB 0 (Nat.zero_le _) :=
  gridPosition_injective n ((B.ringPosition_eq_iff le_rfl (Nat.zero_le _)).mpr (Or.inr (Or.inr ⟨rfl, rfl⟩)))

theorem MissingBlock.exists_ringVertex_eq {n : ℕ} (B : MissingBlock n) (hB : B.Valid)
    {a : Vertex n} (ha : B.OuterRing a.val) : ∃ i : Fin B.ringLength, B.ringVertex hB i i.isLt.le = a := by
  obtain ⟨hw, hx, _, hy, _⟩ := B.bounds_strictly_inside
  dsimp only [MissingBlock.OuterRing] at ha
  let l := B.bounds.width + 1
  have hl : l = B.bounds.width + 1 := rfl
  have hN : B.ringLength = 4 * l := rfl
  let x := a.val.1.val
  let y := a.val.2.val
  by_cases hb : y = B.bounds.y - 1 ∧ x < B.bounds.x + B.bounds.width
  · let i := x - (B.bounds.x - 1)
    have hi : i < l := by dsimp only [i, x, y] at *; omega
    refine ⟨⟨i, by omega⟩, gridPosition_injective n ?_⟩
    have hpos : B.ringPosition i = (B.bounds.x - 1 + i, B.bounds.y - 1) :=
      by rw [MissingBlock.ringPosition, ite_eq_left hi]
    rw [show gridPosition (B.ringVertex hB i (by omega)) = B.ringPosition i from rfl, hpos]
    apply Prod.ext
    · dsimp only [gridPosition, i, x]; omega
    · exact hb.1.symm
  by_cases hr : x = B.bounds.x + B.bounds.width ∧ y < B.bounds.y + B.bounds.width
  · let i := l + (y - (B.bounds.y - 1))
    have hi₀ : ¬ i < l := by dsimp only [i]; omega
    have hi₁ : i < 2 * l := by dsimp only [i, x, y] at *; omega
    refine ⟨⟨i, by omega⟩, gridPosition_injective n ?_⟩
    have hpos : B.ringPosition i = (B.bounds.x + B.bounds.width, B.bounds.y - 1 + (i - l)) :=
      by rw [MissingBlock.ringPosition, ite_eq_right hi₀, ite_eq_left hi₁]
    rw [show gridPosition (B.ringVertex hB i (by omega)) = B.ringPosition i from rfl, hpos]
    apply Prod.ext
    · exact hr.1.symm
    · dsimp only [gridPosition, i, y]; omega
  by_cases ht : y = B.bounds.y + B.bounds.width ∧ B.bounds.x - 1 < x
  · let i := 2 * l + (B.bounds.x + B.bounds.width - x)
    have hi₀ : ¬ i < l := by dsimp only [i]; omega
    have hi₁ : ¬ i < 2 * l := by dsimp only [i]; omega
    have hi₂ : i < 3 * l := by dsimp only [i, x, y] at *; omega
    refine ⟨⟨i, by omega⟩, gridPosition_injective n ?_⟩
    have hpos : B.ringPosition i = (B.bounds.x + B.bounds.width - (i - 2 * l), B.bounds.y + B.bounds.width) :=
      by rw [MissingBlock.ringPosition, ite_eq_right hi₀, ite_eq_right hi₁, ite_eq_left hi₂]
    rw [show gridPosition (B.ringVertex hB i (by omega)) = B.ringPosition i from rfl, hpos]
    apply Prod.ext
    · dsimp only [gridPosition, i, x]; omega
    · exact ht.1.symm
  have hleft : x = B.bounds.x - 1 ∧ B.bounds.y - 1 < y := by dsimp only [x, y] at *; omega
  let i := 3 * l + (B.bounds.y + B.bounds.width - y)
  have hi₀ : ¬ i < l := by dsimp only [i]; omega
  have hi₁ : ¬ i < 2 * l := by dsimp only [i]; omega
  have hi₂ : ¬ i < 3 * l := by dsimp only [i]; omega
  have hi₃ : i < 4 * l := by dsimp only [i, x, y] at *; omega
  refine ⟨⟨i, by omega⟩, gridPosition_injective n ?_⟩
  have hpos : B.ringPosition i = (B.bounds.x - 1, B.bounds.y + B.bounds.width - (i - 3 * l)) :=
    by rw [MissingBlock.ringPosition, ite_eq_right hi₀, ite_eq_right hi₁, ite_eq_right hi₂]
  rw [show gridPosition (B.ringVertex hB i (by omega)) = B.ringPosition i from rfl, hpos]
  apply Prod.ext
  · exact hleft.1.symm
  · dsimp only [gridPosition, i, y]; omega

theorem MissingBlock.ringVertex_adj {n : ℕ} (B : MissingBlock n) (hB : B.Valid) {i : ℕ}
    (hi : i < B.ringLength) :
    (sideGraph n).Adj (B.ringVertex hB i hi.le) (B.ringVertex hB (i + 1) hi) := by
  obtain ⟨hx, hy⟩ | ⟨hy, hx⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩ := B.ringPosition_step hi
  · exact Or.inl (Or.inl ⟨hx, Fin.ext hy⟩)
  · exact Or.inl (Or.inr ⟨hy, Fin.ext hx⟩)
  · exact Or.inr (Or.inl ⟨hx, Fin.ext hy⟩)
  · exact Or.inr (Or.inr ⟨hy, Fin.ext hx⟩)

/-- The original directed edge at a step around the ring. -/
@[expose] def MissingBlock.ringEdge {n : ℕ} (B : MissingBlock n) (hB : B.Valid)
    (i : Fin B.ringLength) : Vertex n × Vertex n :=
  let a := B.ringVertex hB i.val i.isLt.le
  let b := B.ringVertex hB (i.val + 1) i.isLt
  if IsSideEdge a b then (a, b) else (b, a)

theorem MissingBlock.ringEdge_mem_edges {n : ℕ} (B : MissingBlock n) (hB : B.Valid)
    (i : Fin B.ringLength) : B.ringEdge hB i ∈ edges n := by
  have h := B.ringVertex_adj hB i.isLt
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  dsimp only [MissingBlock.ringEdge]
  split_ifs with hdir
  · exact hdir
  · exact h.resolve_left hdir

theorem MissingBlock.ringEdge_outerRing {n : ℕ} (B : MissingBlock n) (hB : B.Valid)
    (i : Fin B.ringLength) :
    B.OuterRing (B.ringEdge hB i).1.val ∧ B.OuterRing (B.ringEdge hB i).2.val := by
  dsimp only [MissingBlock.ringEdge]
  split_ifs
  · exact ⟨B.ringVertex_outerRing hB i.val i.isLt.le,
      B.ringVertex_outerRing hB (i.val + 1) i.isLt⟩
  · exact ⟨B.ringVertex_outerRing hB (i.val + 1) i.isLt,
      B.ringVertex_outerRing hB i.val i.isLt.le⟩

theorem MissingBlock.injective_ringEdge {n : ℕ} (B : MissingBlock n) (hB : B.Valid) :
    Function.Injective (B.ringEdge hB) := by
  intro i j h
  have hN : 2 < B.ringLength := by unfold MissingBlock.ringLength; omega
  have hi := i.isLt
  have hj := j.isLt
  have hindex {a b : ℕ} (ha : a ≤ B.ringLength) (hb : b ≤ B.ringLength)
      (he : B.ringVertex hB a ha = B.ringVertex hB b hb) :
      a = b ∨ (a = 0 ∧ b = B.ringLength) ∨ (a = B.ringLength ∧ b = 0) :=
    (B.ringPosition_eq_iff ha hb).mp (congrArg gridPosition he)
  apply Fin.ext
  dsimp only [MissingBlock.ringEdge] at h
  split_ifs at h with hd₁ hd₂ <;> obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp h
  · exact ((hindex hi.le hj.le h₁).resolve_right (by omega))
  · have ha := hindex hi.le hj h₁
    have hb := hindex hi hj.le h₂
    omega
  · have ha := hindex hi hj.le h₁
    have hb := hindex hi.le hj h₂
    omega
  · exact ((hindex hi.le hj.le h₂).resolve_right (by omega))

end AttainmentCarpet
