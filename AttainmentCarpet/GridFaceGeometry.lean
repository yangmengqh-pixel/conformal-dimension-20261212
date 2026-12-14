module

public import AttainmentCarpet.FiniteFaces
public import AttainmentCarpet.MissingBlocks

/-!
# Geometry of the missing-edge quotient

Each deleted block occupies a closed integer square of dual corners.
Every missing-edge identification lies within one such square, and
distinct deleted blocks have disjoint corner sets.
-/

public section

open Relation

namespace AttainmentCarpet

/-- A corner lies in the closed coordinate square of a deleted block. -/
@[expose] def MissingBlock.ContainsCorner {n : ℕ} (b : MissingBlock n) (a : GridCorner n) : Prop :=
  b.bounds.x ≤ a.val.1 ∧ a.val.1 ≤ b.bounds.x + b.bounds.width ∧
    b.bounds.y ≤ a.val.2 ∧ a.val.2 ≤ b.bounds.y + b.bounds.width

private theorem MissingBlock.containsCorner_of_contains {n : ℕ} {a : Grid n}
    {b : MissingBlock n} (ha : b.Contains a) {z : GridCorner n}
    (hx : a.1.val ≤ z.val.1 ∧ z.val.1 ≤ a.1.val + 1)
    (hy : a.2.val ≤ z.val.2 ∧ z.val.2 ≤ a.2.val + 1) : b.ContainsCorner z := by
  have hl : b.bounds.x ≤ a.1.val ∧ a.1.val < b.bounds.x + b.bounds.width ∧
    b.bounds.y ≤ a.2.val ∧ a.2.val < b.bounds.y + b.bounds.width := ha
  change b.bounds.x ≤ z.val.1 ∧ z.val.1 ≤ b.bounds.x + b.bounds.width ∧
    b.bounds.y ≤ z.val.2 ∧ z.val.2 ≤ b.bounds.y + b.bounds.width
  omega

private theorem MissingBlock.exists_cell_at_corner {n : ℕ} {b : MissingBlock n} {z : GridCorner n}
    (hz : b.ContainsCorner z) :
    ∃ a : Grid n, b.Contains a ∧
      a.1.val ≤ z.val.1 ∧ z.val.1 ≤ a.1.val + 1 ∧
      a.2.val ≤ z.val.2 ∧ z.val.2 ≤ a.2.val + 1 := by
  obtain ⟨hw, _, hx, _, hy⟩ := b.bounds_strictly_inside
  obtain ⟨hzx, hxz, hzy, hyz⟩ := hz
  let i := min z.val.1 (b.bounds.x + b.bounds.width - 1)
  let j := min z.val.2 (b.bounds.y + b.bounds.width - 1)
  have hi : i < 3 ^ n := (min_le_right _ _).trans_lt (by omega)
  have hj : j < 3 ^ n := (min_le_right _ _).trans_lt (by omega)
  refine ⟨(⟨i, hi⟩, ⟨j, hj⟩), ?_⟩
  change (b.bounds.x ≤ i ∧ i < b.bounds.x + b.bounds.width ∧
    b.bounds.y ≤ j ∧ j < b.bounds.y + b.bounds.width) ∧
    i ≤ z.val.1 ∧ z.val.1 ≤ i + 1 ∧ j ≤ z.val.2 ∧ z.val.2 ≤ j + 1
  omega

theorem missingBlock_eq_of_common_corner {n : ℕ} {A B : MissingBlock n}
    (hA : A.Valid) (hB : B.Valid) {z : GridCorner n} (hza : A.ContainsCorner z)
    (hzb : B.ContainsCorner z) : A = B := by
  obtain ⟨a, ha, hxa, hax, hya, hay⟩ := A.exists_cell_at_corner hza
  obtain ⟨b, hb, hxb, hbx, hyb, hby⟩ := B.exists_cell_at_corner hzb
  have h : GridIndicesTouch a b :=
    ⟨hxa.trans hbx, hxb.trans hax, hya.trans hby, hyb.trans hay⟩
  exact missingBlock_eq_of_indices_touch h
    ((missingBlockLabel_eq_some_iff a A).mpr ⟨hA, ha⟩)
    ((missingBlockLabel_eq_some_iff b B).mpr ⟨hB, hb⟩)

private theorem exists_missingBlock_of_not_retained {n : ℕ} {a : Grid n} (ha : ¬ IsRetained a) :
    ∃ b : MissingBlock n, b.Valid ∧ b.Contains a := by
  cases h : missingBlockLabel a with
  | none => exact False.elim (ha ((missingBlockLabel_eq_none_iff a).mp h))
  | some b => exact ⟨b, (missingBlockLabel_eq_some_iff a b).mp h⟩

theorem exists_crossing_upward_of_retained {n : ℕ} {i j : ℕ}
    (hi : 0 < i) (him : i < 3 ^ n) (hj : j < 3 ^ n)
    (hL : IsRetained (⟨i - 1, (Nat.sub_le _ _).trans_lt him⟩, ⟨j, hj⟩))
    (hR : IsRetained (⟨i, him⟩, ⟨j, hj⟩)) :
    ∃ e ∈ edges n, CrossesUpward e i j := by
  let a : Vertex n := ⟨(⟨i - 1, (Nat.sub_le _ _).trans_lt him⟩, ⟨j, hj⟩), hL⟩
  let b : Vertex n := ⟨(⟨i, him⟩, ⟨j, hj⟩), hR⟩
  have hEq : i - 1 + 1 = i := Nat.sub_add_cancel hi
  refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨hEq.symm, rfl⟩⟩, ?_⟩
  exact ⟨hEq, rfl, rfl, rfl⟩

theorem exists_crossing_rightward_of_retained {n : ℕ} {i j : ℕ}
    (hj : 0 < j) (hjm : j < 3 ^ n) (hi : i < 3 ^ n)
    (hB : IsRetained (⟨i, hi⟩, ⟨j - 1, (Nat.sub_le _ _).trans_lt hjm⟩))
    (hT : IsRetained (⟨i, hi⟩, ⟨j, hjm⟩)) :
    ∃ e ∈ edges n, CrossesRightward e i j := by
  let a : Vertex n := ⟨(⟨i, hi⟩, ⟨j - 1, (Nat.sub_le _ _).trans_lt hjm⟩), hB⟩
  let b : Vertex n := ⟨(⟨i, hi⟩, ⟨j, hjm⟩), hT⟩
  have hEq : j - 1 + 1 = j := Nat.sub_add_cancel hj
  refine ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr ⟨hEq.symm, rfl⟩⟩, ?_⟩
  exact ⟨hEq, rfl, rfl, rfl⟩

private theorem retained_of_crosses_upward {n : ℕ} {i j : ℕ} (him : i < 3 ^ n) (hj : j < 3 ^ n)
    {e : Vertex n × Vertex n} (he : CrossesUpward e i j) :
    IsRetained (⟨i - 1, (Nat.sub_le _ _).trans_lt him⟩, ⟨j, hj⟩) ∧
      IsRetained (⟨i, him⟩, ⟨j, hj⟩) := by
  obtain ⟨hx, hy, hx', hy'⟩ := he
  have hl : e.1.val = (⟨i - 1, (Nat.sub_le _ _).trans_lt him⟩, ⟨j, hj⟩) :=
    Prod.ext (Fin.ext (by change e.1.val.1.val = i - 1; omega)) (Fin.ext hy)
  have hr : e.2.val = (⟨i, him⟩, ⟨j, hj⟩) := Prod.ext (Fin.ext hx') (Fin.ext hy')
  exact ⟨hl ▸ e.1.property, hr ▸ e.2.property⟩

private theorem retained_of_crosses_rightward {n : ℕ} {i j : ℕ} (hi : i < 3 ^ n) (hjm : j < 3 ^ n)
    {e : Vertex n × Vertex n} (he : CrossesRightward e i j) :
    IsRetained (⟨i, hi⟩, ⟨j - 1, (Nat.sub_le _ _).trans_lt hjm⟩) ∧
      IsRetained (⟨i, hi⟩, ⟨j, hjm⟩) := by
  obtain ⟨hy, hx, hy', hx'⟩ := he
  have hl : e.1.val = (⟨i, hi⟩, ⟨j - 1, (Nat.sub_le _ _).trans_lt hjm⟩) :=
    Prod.ext (Fin.ext hx) (Fin.ext (by change e.1.val.2.val = j - 1; omega))
  have hr : e.2.val = (⟨i, hi⟩, ⟨j, hjm⟩) := Prod.ext (Fin.ext hx') (Fin.ext hy')
  exact ⟨hl ▸ e.1.property, hr ▸ e.2.property⟩

theorem missingPrimalEdge_shares_block {n : ℕ} {a b : GridCorner n}
    (hab : MissingPrimalEdge a b) :
    ∃ B : MissingBlock n, B.Valid ∧ B.ContainsCorner a ∧ B.ContainsCorner b := by
  rcases hab with ⟨hi, him, hb, hmiss⟩ | ⟨hj, hjm, hb, hmiss⟩
  · have hj : a.val.2 < 3 ^ n := by
      have h := b.property.2
      rw [hb] at h
      exact h
    let L : Grid n := (⟨a.val.1 - 1, (Nat.sub_le _ _).trans_lt him⟩, ⟨a.val.2, hj⟩)
    let R : Grid n := (⟨a.val.1, him⟩, ⟨a.val.2, hj⟩)
    by_cases hL : IsRetained L
    · have hR : ¬ IsRetained R :=
        fun hR ↦ hmiss (exists_crossing_upward_of_retained hi him hj hL hR)
      obtain ⟨B, hv, hB⟩ := exists_missingBlock_of_not_retained hR
      refine ⟨B, hv, MissingBlock.containsCorner_of_contains hB ⟨le_rfl, Nat.le_succ _⟩
        ⟨le_rfl, Nat.le_succ _⟩, MissingBlock.containsCorner_of_contains hB ?_ ?_⟩
      · rw [hb]
        exact ⟨le_rfl, Nat.le_succ _⟩
      · rw [hb]
        exact ⟨Nat.le_succ _, le_rfl⟩
    · obtain ⟨B, hv, hB⟩ := exists_missingBlock_of_not_retained hL
      have hstep : L.1.val + 1 = a.val.1 := Nat.sub_add_cancel hi
      refine ⟨B, hv, MissingBlock.containsCorner_of_contains hB
        ⟨Nat.sub_le _ _, hstep.ge⟩ ⟨le_rfl, Nat.le_succ _⟩,
        MissingBlock.containsCorner_of_contains hB ?_ ?_⟩
      · rw [hb]
        exact ⟨Nat.sub_le _ _, hstep.ge⟩
      · rw [hb]
        exact ⟨Nat.le_succ _, le_rfl⟩
  · have hi : a.val.1 < 3 ^ n := by
      have h := b.property.1
      rw [hb] at h
      exact h
    let A : Grid n := (⟨a.val.1, hi⟩, ⟨a.val.2 - 1, (Nat.sub_le _ _).trans_lt hjm⟩)
    let T : Grid n := (⟨a.val.1, hi⟩, ⟨a.val.2, hjm⟩)
    by_cases hA : IsRetained A
    · have hT : ¬ IsRetained T :=
        fun hT ↦ hmiss (exists_crossing_rightward_of_retained hj hjm hi hA hT)
      obtain ⟨B, hv, hB⟩ := exists_missingBlock_of_not_retained hT
      refine ⟨B, hv, MissingBlock.containsCorner_of_contains hB ⟨le_rfl, Nat.le_succ _⟩
        ⟨le_rfl, Nat.le_succ _⟩, MissingBlock.containsCorner_of_contains hB ?_ ?_⟩
      · rw [hb]
        exact ⟨Nat.le_succ _, le_rfl⟩
      · rw [hb]
        exact ⟨le_rfl, Nat.le_succ _⟩
    · obtain ⟨B, hv, hB⟩ := exists_missingBlock_of_not_retained hA
      have hstep : A.2.val + 1 = a.val.2 := Nat.sub_add_cancel hj
      refine ⟨B, hv, MissingBlock.containsCorner_of_contains hB ⟨le_rfl, Nat.le_succ _⟩
        ⟨Nat.sub_le _ _, hstep.ge⟩, MissingBlock.containsCorner_of_contains hB ?_ ?_⟩
      · rw [hb]
        exact ⟨Nat.le_succ _, le_rfl⟩
      · rw [hb]
        exact ⟨Nat.sub_le _ _, hstep.ge⟩

/-- Two equal quotient classes either come from the same corner or from
corners in a single deleted block. -/
theorem gridFace_eq_imp_common_block {n : ℕ} {a b : GridCorner n}
    (h : (Quot.mk MissingPrimalEdge a : GridFace n) = Quot.mk MissingPrimalEdge b) :
    a = b ∨ ∃ A : MissingBlock n, A.Valid ∧ A.ContainsCorner a ∧ A.ContainsCorner b := by
  have hEq := Quot.eqvGen_exact h
  clear h
  induction hEq with
  | rel a b h => exact Or.inr (missingPrimalEdge_shares_block h)
  | refl a => exact Or.inl rfl
  | symm a b _ ih =>
    rcases ih with rfl | ⟨A, hA, ha, hb⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨A, hA, hb, ha⟩
  | trans a b c _ _ ih₁ ih₂ =>
    rcases ih₁ with rfl | ⟨A, hA, ha, hb⟩
    · exact ih₂
    rcases ih₂ with rfl | ⟨B, hB, hb', hc⟩
    · exact Or.inr ⟨A, hA, ha, hb⟩
    have hAB : A = B := missingBlock_eq_of_common_corner hA hB hb hb'
    exact Or.inr ⟨A, hA, ha, hAB.symm ▸ hc⟩

private theorem MissingBlock.not_retained_of_contains {n : ℕ} {B : MissingBlock n} {a : Grid n}
    (hB : B.Valid) (ha : B.Contains a) : ¬ IsRetained a := by
  intro h
  have hs := (missingBlockLabel_eq_some_iff a B).mpr ⟨hB, ha⟩
  rw [(missingBlockLabel_eq_none_iff a).mpr h] at hs
  cases hs

theorem missingPrimalEdge_up_of_common_block {n : ℕ} {B : MissingBlock n} (hB : B.Valid)
    {a b : GridCorner n} (ha : B.ContainsCorner a) (hb : B.ContainsCorner b)
    (hstep : b.val = (a.val.1, a.val.2 + 1)) : MissingPrimalEdge a b := by
  obtain ⟨_, hx, hxm, _, hym⟩ := B.bounds_strictly_inside
  have hj : a.val.2 + 1 ≤ B.bounds.y + B.bounds.width := by
    have h := hb.2.2.2
    rw [hstep] at h
    exact h
  have hi : 0 < a.val.1 := hx.trans_le ha.1
  have him : a.val.1 < 3 ^ n := ha.2.1.trans_lt hxm
  have hjm : a.val.2 < 3 ^ n := (Nat.lt_of_succ_le hj).trans hym
  refine Or.inl ⟨hi, him, hstep, ?_⟩
  rintro ⟨e, _, he⟩
  obtain ⟨hL, hR⟩ := retained_of_crosses_upward him hjm he
  by_cases h : a.val.1 < B.bounds.x + B.bounds.width
  · exact B.not_retained_of_contains hB ⟨ha.1, h, ha.2.2.1, Nat.lt_of_succ_le hj⟩ hR
  · have hx' := ha.2.1
    have hw := B.bounds_strictly_inside.1
    have hxl : B.bounds.x ≤ a.val.1 - 1 := by omega
    have hxu : a.val.1 - 1 < B.bounds.x + B.bounds.width := by omega
    exact B.not_retained_of_contains hB ⟨hxl, hxu, ha.2.2.1, Nat.lt_of_succ_le hj⟩ hL

theorem missingPrimalEdge_right_of_common_block {n : ℕ} {B : MissingBlock n} (hB : B.Valid)
    {a b : GridCorner n} (ha : B.ContainsCorner a) (hb : B.ContainsCorner b)
    (hstep : b.val = (a.val.1 + 1, a.val.2)) : MissingPrimalEdge a b := by
  obtain ⟨_, _, hxm, hy, hym⟩ := B.bounds_strictly_inside
  have hi : a.val.1 + 1 ≤ B.bounds.x + B.bounds.width := by
    have h := hb.2.1
    rw [hstep] at h
    exact h
  have hj : 0 < a.val.2 := hy.trans_le ha.2.2.1
  have hjm : a.val.2 < 3 ^ n := ha.2.2.2.trans_lt hym
  have him : a.val.1 < 3 ^ n := (Nat.lt_of_succ_le hi).trans hxm
  refine Or.inr ⟨hj, hjm, hstep, ?_⟩
  rintro ⟨e, _, he⟩
  obtain ⟨hL, hR⟩ := retained_of_crosses_rightward him hjm he
  by_cases h : a.val.2 < B.bounds.y + B.bounds.width
  · exact B.not_retained_of_contains hB ⟨ha.1, Nat.lt_of_succ_le hi, ha.2.2.1, h⟩ hR
  · have hy' := ha.2.2.2
    have hw := B.bounds_strictly_inside.1
    have hyl : B.bounds.y ≤ a.val.2 - 1 := by omega
    have hyu : a.val.2 - 1 < B.bounds.y + B.bounds.width := by omega
    exact B.not_retained_of_contains hB ⟨ha.1, Nat.lt_of_succ_le hi, hyl, hyu⟩ hL

private def cornerFaceAt (n i j : ℕ) : GridFace n :=
  Quot.mk _ ⟨(min i (3 ^ n), min j (3 ^ n)), min_le_right _ _, min_le_right _ _⟩

private theorem cornerFaceAt_of_le {n i j : ℕ} (hi : i ≤ 3 ^ n) (hj : j ≤ 3 ^ n) :
    cornerFaceAt n i j = Quot.mk _ ⟨(i, j), hi, hj⟩ := by
  unfold cornerFaceAt
  congr 1
  exact Subtype.ext (Prod.ext (min_eq_left hi) (min_eq_left hj))

theorem gridFace_eq_of_common_block {n : ℕ} {B : MissingBlock n} (hB : B.Valid)
    {a b : GridCorner n} (ha : B.ContainsCorner a) (hb : B.ContainsCorner b) :
    (Quot.mk MissingPrimalEdge a : GridFace n) = Quot.mk MissingPrimalEdge b := by
  obtain ⟨_, _, hxm, _, hym⟩ := B.bounds_strictly_inside
  let C := B.bounds
  have hright (j : ℕ) (hj₀ : C.y ≤ j) (hj₁ : j ≤ C.y + C.width) :
      ∀ k ≤ C.width, cornerFaceAt n (C.x + k) j = cornerFaceAt n C.x j := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hkm : k ≤ C.width := (Nat.le_succ k).trans hk
      have h₀ : C.x + k ≤ 3 ^ n := (Nat.add_le_add_left hkm _).trans hxm.le
      have h₁ : C.x + (k + 1) ≤ 3 ^ n := (Nat.add_le_add_left hk _).trans hxm.le
      have hjm : j ≤ 3 ^ n := hj₁.trans hym.le
      have hstep : cornerFaceAt n (C.x + k) j = cornerFaceAt n (C.x + (k + 1)) j := by
        rw [cornerFaceAt_of_le h₀ hjm, cornerFaceAt_of_le h₁ hjm]
        apply Quot.sound
        exact missingPrimalEdge_right_of_common_block hB
          ⟨Nat.le_add_right _ _, Nat.add_le_add_left hkm _, hj₀, hj₁⟩
          ⟨Nat.le_add_right _ _, Nat.add_le_add_left hk _, hj₀, hj₁⟩
          (Prod.ext (Nat.add_assoc _ _ _).symm rfl)
      exact hstep.symm.trans (ih hkm)
  have hup : ∀ k ≤ C.width, cornerFaceAt n C.x (C.y + k) = cornerFaceAt n C.x C.y := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro hk
      have hkm : k ≤ C.width := (Nat.le_succ k).trans hk
      have h₀ : C.y + k ≤ 3 ^ n := (Nat.add_le_add_left hkm _).trans hym.le
      have h₁ : C.y + (k + 1) ≤ 3 ^ n := (Nat.add_le_add_left hk _).trans hym.le
      have hxm' : C.x ≤ 3 ^ n := (Nat.le_add_right _ _).trans hxm.le
      have hstep : cornerFaceAt n C.x (C.y + k) = cornerFaceAt n C.x (C.y + (k + 1)) := by
        rw [cornerFaceAt_of_le hxm' h₀, cornerFaceAt_of_le hxm' h₁]
        apply Quot.sound
        exact missingPrimalEdge_up_of_common_block hB
          ⟨le_rfl, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.add_le_add_left hkm _⟩
          ⟨le_rfl, Nat.le_add_right _ _, Nat.le_add_right _ _, Nat.add_le_add_left hk _⟩
          (Prod.ext rfl (Nat.add_assoc _ _ _).symm)
      exact hstep.symm.trans (ih hkm)
  have heq (z : GridCorner n) (hz : B.ContainsCorner z) :
      Quot.mk MissingPrimalEdge z = cornerFaceAt n C.x C.y := by
    obtain ⟨hx₀, hx₁, hy₀, hy₁⟩ := hz
    have h₁ := hright z.val.2 hy₀ hy₁ (z.val.1 - C.x) (by dsimp only [C]; omega)
    have h₂ := hup (z.val.2 - C.y) (by dsimp only [C]; omega)
    rw [Nat.add_sub_of_le hx₀] at h₁
    rw [Nat.add_sub_of_le hy₀] at h₂
    have hc := cornerFaceAt_of_le z.property.1 z.property.2
    exact hc.symm.trans (h₁.trans h₂)
  exact (heq a ha).trans (heq b hb).symm

/-- The quotient classes are exactly the deleted block corner sets and
the individual corners outside those sets. -/
theorem gridFace_eq_iff {n : ℕ} (a b : GridCorner n) :
    (Quot.mk MissingPrimalEdge a : GridFace n) = Quot.mk MissingPrimalEdge b ↔
      a = b ∨ ∃ B : MissingBlock n, B.Valid ∧ B.ContainsCorner a ∧ B.ContainsCorner b := by
  constructor
  · exact gridFace_eq_imp_common_block
  · rintro (rfl | ⟨B, hB, ha, hb⟩)
    · rfl
    · exact gridFace_eq_of_common_block hB ha hb

theorem gridFace_eq_boundary_corner_iff {n : ℕ} {a b : GridCorner n}
    (ha : a.val.1 = 0 ∨ a.val.1 = 3 ^ n ∨ a.val.2 = 0 ∨ a.val.2 = 3 ^ n) :
    (Quot.mk MissingPrimalEdge a : GridFace n) = Quot.mk MissingPrimalEdge b ↔ a = b := by
  constructor
  · intro h
    rcases (gridFace_eq_iff a b).mp h with h | ⟨B, _, hz, _⟩
    · exact h
    · obtain ⟨_, hx₀, hx₁, hy₀, hy₁⟩ := B.bounds_strictly_inside
      obtain ⟨hxa, hax, hya, hay⟩ := hz
      omega
  · rintro rfl
    rfl

end AttainmentCarpet
