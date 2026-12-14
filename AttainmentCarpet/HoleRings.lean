module

public import AttainmentCarpet.GridFaceGeometry

/-!
# Fine vertices and edges around a deleted block

The ring is the boundary row of the integer square enlarged by one
fine cell on each side. Its vertices are all retained. Its edges are
exactly the primal edges incident to the deleted block's dual face.
-/

public section

namespace AttainmentCarpet

/-- The four rows of retained fine squares just outside a deleted square. -/
@[expose] def MissingBlock.OuterRing {n : ℕ} (B : MissingBlock n) (a : Grid n) : Prop :=
  let d := B.bounds
  d.x - 1 ≤ a.1.val ∧ a.1.val ≤ d.x + d.width ∧
    d.y - 1 ≤ a.2.val ∧ a.2.val ≤ d.y + d.width ∧
    (a.1.val = d.x - 1 ∨ a.1.val = d.x + d.width ∨
      a.2.val = d.y - 1 ∨ a.2.val = d.y + d.width)

theorem MissingBlock.isRetained_of_outerRing {n : ℕ} {B : MissingBlock n}
    (hB : B.Valid) {a : Grid n} (ha : B.OuterRing a) : IsRetained a := by
  let d := B.bounds
  obtain ⟨hw, hx, hx', hy, hy'⟩ := B.bounds_strictly_inside
  obtain ⟨hax, hax', hay, hay', ha⟩ := ha
  let i := max d.x (min a.1.val (d.x + d.width - 1))
  let j := max d.y (min a.2.val (d.y + d.width - 1))
  have hi : i < d.x + d.width := by
    dsimp only [i, d]
    exact max_lt (by omega) ((min_le_right _ _).trans_lt (by omega))
  have hj : j < d.y + d.width := by
    dsimp only [j, d]
    exact max_lt (by omega) ((min_le_right _ _).trans_lt (by omega))
  let b : Grid n := (⟨i, hi.trans hx'⟩, ⟨j, hj.trans hy'⟩)
  have hBb : B.Contains b := ⟨le_max_left _ _, hi, le_max_left _ _, hj⟩
  have htouch : GridIndicesTouch a b := by
    change a.1.val ≤ i + 1 ∧ i ≤ a.1.val + 1 ∧ a.2.val ≤ j + 1 ∧ j ≤ a.2.val + 1
    dsimp only [i, j, d]
    omega
  by_contra hn
  cases he : missingBlockLabel a with
  | none => exact hn ((missingBlockLabel_eq_none_iff a).mp he)
  | some A =>
    have hAB : A = B := missingBlock_eq_of_indices_touch htouch he
      ((missingBlockLabel_eq_some_iff b B).mpr ⟨hB, hBb⟩)
    have hBa := ((missingBlockLabel_eq_some_iff a A).mp he).2
    subst A
    change B.bounds.x ≤ a.1.val ∧ a.1.val < B.bounds.x + B.bounds.width ∧
      B.bounds.y ≤ a.2.val ∧ a.2.val < B.bounds.y + B.bounds.width at hBa
    omega

theorem MissingBlock.outerRing_of_containsCorner_of_vertex {n : ℕ} {B : MissingBlock n}
    (hB : B.Valid) {z : GridCorner n} (hz : B.ContainsCorner z) (a : Vertex n)
    (hx : a.val.1.val ≤ z.val.1 ∧ z.val.1 ≤ a.val.1.val + 1)
    (hy : a.val.2.val ≤ z.val.2 ∧ z.val.2 ≤ a.val.2.val + 1) : B.OuterRing a.val := by
  have hout : ¬ B.Contains a.val := by
    intro h
    have hsome := (missingBlockLabel_eq_some_iff a.val B).mpr ⟨hB, h⟩
    rw [(missingBlockLabel_eq_none_iff a.val).mpr a.property] at hsome
    contradiction
  unfold MissingBlock.Contains at hout
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hz
  unfold MissingBlock.OuterRing
  omega

theorem MissingBlock.edge_incident_iff_outerRing {n : ℕ} {B : MissingBlock n}
    (hB : B.Valid) {e : Vertex n × Vertex n} (he : e ∈ edges n) :
    (B.ContainsCorner (leftCorner e) ∨ B.ContainsCorner (rightCorner e)) ↔
      B.OuterRing e.1.val ∧ B.OuterRing e.2.val := by
  have hE := (Finset.mem_filter.mp he).2
  have ⟨hw, hx, _, hy, _⟩ := B.bounds_strictly_inside
  constructor
  · intro h
    have hor : ∀ z : GridCorner n, B.ContainsCorner z →
        (e.1.val.1.val ≤ z.val.1 ∧ z.val.1 ≤ e.1.val.1.val + 1) →
        (e.1.val.2.val ≤ z.val.2 ∧ z.val.2 ≤ e.1.val.2.val + 1) →
        (e.2.val.1.val ≤ z.val.1 ∧ z.val.1 ≤ e.2.val.1.val + 1) →
        (e.2.val.2.val ≤ z.val.2 ∧ z.val.2 ≤ e.2.val.2.val + 1) →
        B.OuterRing e.1.val ∧ B.OuterRing e.2.val := fun z hz hx₁ hy₁ hx₂ hy₂ ↦
      ⟨B.outerRing_of_containsCorner_of_vertex hB hz e.1 hx₁ hy₁,
        B.outerRing_of_containsCorner_of_vertex hB hz e.2 hx₂ hy₂⟩
    rcases h with h | h
    · apply hor _ h <;> dsimp only [leftCorner] <;> rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
    · apply hor _ h <;> dsimp only [rightCorner] <;> rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> omega
  · rintro ⟨h₁, h₂⟩
    dsimp only [MissingBlock.OuterRing] at h₁ h₂
    rcases hE with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · have hyy := congrArg Fin.val hb
      have hrow : e.1.val.2.val = B.bounds.y - 1 ∨ e.1.val.2.val = B.bounds.y + B.bounds.width := by
        omega
      rcases hrow with hrow | hrow
      · left
        dsimp only [MissingBlock.ContainsCorner, leftCorner]
        omega
      · right
        dsimp only [MissingBlock.ContainsCorner, rightCorner]
        omega
    · have hxx := congrArg Fin.val hb
      have hcol : e.1.val.1.val = B.bounds.x - 1 ∨ e.1.val.1.val = B.bounds.x + B.bounds.width := by
        omega
      rcases hcol with hcol | hcol
      · right
        dsimp only [MissingBlock.ContainsCorner, rightCorner]
        omega
      · left
        dsimp only [MissingBlock.ContainsCorner, leftCorner]
        omega

theorem MissingBlock.edge_incident_gridFace_iff_outerRing {n : ℕ} {B : MissingBlock n}
    (hB : B.Valid) {z : GridCorner n} (hz : B.ContainsCorner z)
    {e : Vertex n × Vertex n} (he : e ∈ edges n) :
    (leftFace e = Quot.mk _ z ∨ rightFace e = Quot.mk _ z) ↔
      B.OuterRing e.1.val ∧ B.OuterRing e.2.val := by
  have hcorner (w : GridCorner n) : Quot.mk MissingPrimalEdge w = Quot.mk _ z ↔ B.ContainsCorner w := by
    constructor
    · intro hw
      rcases (gridFace_eq_iff w z).mp hw with rfl | ⟨A, hA, hw, hAz⟩
      · exact hz
      · exact (missingBlock_eq_of_common_corner hA hB hAz hz) ▸ hw
    · intro hw
      exact gridFace_eq_of_common_block hB hw hz
  rw [← B.edge_incident_iff_outerRing hB he, leftFace, rightFace, hcorner, hcorner]

end AttainmentCarpet
