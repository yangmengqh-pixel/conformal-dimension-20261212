module

public import AttainmentCarpet.SideGraphConnectivity

/-!
# Deleted block labels

Each missing fine square has a first deleted ancestor. Two missing
squares which touch have the same first deleted ancestor. The proof
groups coordinates into consecutive triples.
-/

public section

namespace AttainmentCarpet

/-- The parent of an arbitrary grid square, including a missing one. -/
@[expose] def parentGrid {n : ℕ} (a : Grid (n + 1)) : Grid n :=
  (⟨a.1.val / 3, div_three_lt_width a.1.isLt⟩,
    ⟨a.2.val / 3, div_three_lt_width a.2.isLt⟩)

/-- The square is the center child of its parent. -/
@[expose] def IsCenterChild {n : ℕ} (a : Grid (n + 1)) : Prop :=
  a.1.val % 3 = 1 ∧ a.2.val % 3 = 1

instance {n : ℕ} (a : Grid (n + 1)) : Decidable (IsCenterChild a) :=
  inferInstanceAs (Decidable (a.1.val % 3 = 1 ∧ a.2.val % 3 = 1))

theorem isRetained_iff_parent_and_not_center {n : ℕ} (a : Grid (n + 1)) :
    IsRetained a ↔ IsRetained (parentGrid a) ∧ ¬ IsCenterChild a := by
  constructor
  · intro h
    refine ⟨fun k ↦ ?_, ?_⟩
    · simpa only [parentGrid, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul] using h k.succ
    · simpa only [IsCenterChild, Fin.val_zero, pow_zero, Nat.div_one] using h 0
  · rintro ⟨hp, hc⟩
    apply Fin.cases
    · simpa only [IsCenterChild, Fin.val_zero, pow_zero, Nat.div_one] using hc
    · intro k
      simpa only [parentGrid, Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul] using hp k

/-- A deleted block either already existed at the previous level or was
created at the center child of a parent grid square. -/
inductive MissingBlock : ℕ → Type where
  | inherited {n : ℕ} (block : MissingBlock n) : MissingBlock (n + 1)
  | center {n : ℕ} (parent : Grid n) : MissingBlock (n + 1)

/-- The deleted block containing a fine square, when the square is missing. -/
@[expose] def missingBlockLabel : {n : ℕ} → Grid n → Option (MissingBlock n)
  | 0, _ => none
  | _ + 1, a =>
      match missingBlockLabel (parentGrid a) with
      | some block => some (.inherited block)
      | none => if IsCenterChild a then some (.center (parentGrid a)) else none

theorem missingBlockLabel_eq_none_iff {n : ℕ} (a : Grid n) :
    missingBlockLabel a = none ↔ IsRetained a := by
  induction n with
  | zero =>
    exact ⟨fun _ k ↦ Fin.elim0 k, fun _ ↦ rfl⟩
  | succ n ih =>
    rw [isRetained_iff_parent_and_not_center, ← ih]
    cases h : missingBlockLabel (parentGrid a) with
    | none =>
      by_cases hc : IsCenterChild a <;> simp [missingBlockLabel, h, hc]
    | some b => simp [missingBlockLabel, h]

/-- The coordinate differences of the two indices are at most one. -/
@[expose] def GridIndicesTouch {n : ℕ} (a b : Grid n) : Prop :=
  a.1.val ≤ b.1.val + 1 ∧ b.1.val ≤ a.1.val + 1 ∧
    a.2.val ≤ b.2.val + 1 ∧ b.2.val ≤ a.2.val + 1

theorem GridIndicesTouch.parent {n : ℕ} {a b : Grid (n + 1)} (h : GridIndicesTouch a b) :
    GridIndicesTouch (parentGrid a) (parentGrid b) := by
  obtain ⟨hx, hx', hy, hy'⟩ := h
  change a.1.val / 3 ≤ b.1.val / 3 + 1 ∧ b.1.val / 3 ≤ a.1.val / 3 + 1 ∧
    a.2.val / 3 ≤ b.2.val / 3 + 1 ∧ b.2.val / 3 ≤ a.2.val / 3 + 1
  omega

private theorem parent_eq_of_center_neighbor {n : ℕ} {a b : Grid (n + 1)}
    (h : GridIndicesTouch a b) (hb : IsCenterChild b) : parentGrid a = parentGrid b := by
  obtain ⟨hx, hx', hy, hy'⟩ := h
  obtain ⟨hc₁, hc₂⟩ := hb
  apply Prod.ext <;> apply Fin.ext
  · change a.1.val / 3 = b.1.val / 3
    omega
  · change a.2.val / 3 = b.2.val / 3
    omega

private theorem missingBlockLabel_new {n : ℕ} {a : Grid (n + 1)} {b : MissingBlock (n + 1)}
    (hp : missingBlockLabel (parentGrid a) = none) (h : missingBlockLabel a = some b) :
    IsCenterChild a ∧ MissingBlock.center (parentGrid a) = b := by
  rw [missingBlockLabel, hp] at h
  by_cases hc : IsCenterChild a
  · exact ⟨hc, Option.some.inj (by simpa only [ite_eq_left hc] using h)⟩
  · simp [hc] at h

/-- Any two touching missing squares belong to the same deleted block. -/
theorem missingBlock_eq_of_indices_touch {n : ℕ} {a b : Grid n} (h : GridIndicesTouch a b)
    {A B : MissingBlock n} (ha : missingBlockLabel a = some A) (hb : missingBlockLabel b = some B) :
    A = B := by
  induction n with
  | zero => cases A
  | succ n ih =>
    cases hpa : missingBlockLabel (parentGrid a) with
    | none =>
      obtain ⟨hca, hA⟩ := missingBlockLabel_new hpa ha
      have hpar : parentGrid a = parentGrid b :=
        (parent_eq_of_center_neighbor
          (show GridIndicesTouch b a from ⟨h.2.1, h.1, h.2.2.2, h.2.2.1⟩) hca).symm
      have hpb : missingBlockLabel (parentGrid b) = none := hpar ▸ hpa
      obtain ⟨_, hB⟩ := missingBlockLabel_new hpb hb
      exact hA.symm.trans ((congrArg MissingBlock.center hpar).trans hB)
    | some A' =>
      cases hpb : missingBlockLabel (parentGrid b) with
      | none =>
        obtain ⟨hcb, _⟩ := missingBlockLabel_new hpb hb
        have hpar := parent_eq_of_center_neighbor h hcb
        rw [hpar, hpb] at hpa
        cases hpa
      | some B' =>
        have hAB : A' = B' := ih h.parent hpa hpb
        have hA : MissingBlock.inherited A' = A := by simpa [missingBlockLabel, hpa] using ha
        have hB : MissingBlock.inherited B' = B := by simpa [missingBlockLabel, hpb] using hb
        exact hA.symm.trans ((congrArg MissingBlock.inherited hAB).trans hB)

/-- Integer coordinates and side length of a deleted square at the current depth. -/
structure MissingBlockBounds where
  x : ℕ
  y : ℕ
  width : ℕ

@[expose] def MissingBlock.bounds {n : ℕ} : MissingBlock n → MissingBlockBounds
  | .center a => ⟨3 * a.1.val + 1, 3 * a.2.val + 1, 1⟩
  | .inherited b => ⟨3 * b.bounds.x, 3 * b.bounds.y, 3 * b.bounds.width⟩

/-- A deleted block is valid if its parent was retained when it was created. -/
@[expose] def MissingBlock.Valid {n : ℕ} : MissingBlock n → Prop
  | .center a => IsRetained a
  | .inherited b => b.Valid

/-- The unit square with these indices is inside the block. -/
@[expose] def MissingBlock.Contains {n : ℕ} (b : MissingBlock n) (a : Grid n) : Prop :=
  b.bounds.x ≤ a.1.val ∧ a.1.val < b.bounds.x + b.bounds.width ∧
    b.bounds.y ≤ a.2.val ∧ a.2.val < b.bounds.y + b.bounds.width

theorem MissingBlock.bounds_strictly_inside {n : ℕ} (b : MissingBlock n) :
    0 < b.bounds.width ∧
      0 < b.bounds.x ∧ b.bounds.x + b.bounds.width < 3 ^ n ∧
      0 < b.bounds.y ∧ b.bounds.y + b.bounds.width < 3 ^ n := by
  induction b with
  | center p =>
    have hx := p.1.isLt
    have hy := p.2.isLt
    simp only [MissingBlock.bounds, pow_succ']
    omega
  | inherited b ih =>
    obtain ⟨hw, hx, hx', hy, hy'⟩ := ih
    simp only [MissingBlock.bounds, pow_succ']
    omega

theorem MissingBlock.inherited_contains_iff {n : ℕ} (b : MissingBlock n)
    (a : Grid (n + 1)) :
    b.inherited.Contains a ↔ b.Contains (parentGrid a) := by
  simp only [MissingBlock.Contains, MissingBlock.bounds, parentGrid]
  omega

theorem MissingBlock.center_contains_iff {n : ℕ} (p : Grid n) (a : Grid (n + 1)) :
    (MissingBlock.center p).Contains a ↔ parentGrid a = p ∧ IsCenterChild a := by
  constructor
  · intro h
    have hx : a.1.val = 3 * p.1.val + 1 := by
      have hl := h.1
      have hu := h.2.1
      change 3 * p.1.val + 1 ≤ a.1.val at hl
      change a.1.val < (3 * p.1.val + 1) + 1 at hu
      omega
    have hy : a.2.val = 3 * p.2.val + 1 := by
      have hl := h.2.2.1
      have hu := h.2.2.2
      change 3 * p.2.val + 1 ≤ a.2.val at hl
      change a.2.val < (3 * p.2.val + 1) + 1 at hu
      omega
    refine ⟨Prod.ext (Fin.ext ?_) (Fin.ext ?_), ?_⟩
    · change a.1.val / 3 = p.1.val
      omega
    · change a.2.val / 3 = p.2.val
      omega
    · change a.1.val % 3 = 1 ∧ a.2.val % 3 = 1
      omega
  · rintro ⟨hp, hx, hy⟩
    have h₁ : a.1.val / 3 = p.1.val := congrArg (fun a : Grid n ↦ a.1.val) hp
    have h₂ : a.2.val / 3 = p.2.val := congrArg (fun a : Grid n ↦ a.2.val) hp
    simp only [MissingBlock.Contains, MissingBlock.bounds]
    omega

/-- A valid deleted block consists exactly of the fine squares in its integer
coordinate rectangle. -/
theorem missingBlockLabel_eq_some_iff {n : ℕ} (a : Grid n) (b : MissingBlock n) :
    missingBlockLabel a = some b ↔ b.Valid ∧ b.Contains a := by
  induction b with
  | inherited b ih =>
    rw [MissingBlock.inherited_contains_iff, MissingBlock.Valid, ← ih]
    cases hp : missingBlockLabel (parentGrid a) with
    | none =>
      by_cases hc : IsCenterChild a <;> simp [missingBlockLabel, hp, hc]
    | some B => simp [missingBlockLabel, hp]
  | center p =>
    rw [MissingBlock.center_contains_iff, MissingBlock.Valid]
    constructor
    · intro he
      have hp : missingBlockLabel (parentGrid a) = none := by
        cases h : missingBlockLabel (parentGrid a) with
        | none => rfl
        | some b => simp [missingBlockLabel, h] at he
      obtain ⟨hc, hEq⟩ := missingBlockLabel_new hp he
      obtain rfl : parentGrid a = p := by injection hEq
      exact ⟨(missingBlockLabel_eq_none_iff _).mp hp, rfl, hc⟩
    · rintro ⟨hp, hEq, hc⟩
      have h := (missingBlockLabel_eq_none_iff _).mpr hp
      simp [missingBlockLabel, h, hc, hEq]

end AttainmentCarpet
