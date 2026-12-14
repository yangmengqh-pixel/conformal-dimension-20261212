module

public import AttainmentCarpet.GridFaceComparison
public import AttainmentCarpet.HoleBirthGeometry
public import AttainmentCarpet.HoleRingOrder
public import AttainmentCarpet.CarpetConnected

/-!
# Cells incident to a dual face

A dual face is represented by a single corner or by the closed
corner square of a hole. The incident retained cells form a connected
star or a connected ring.
-/

public section

open Set Relation Function

namespace AttainmentCarpet

/-- The vertex represents a retained cell touching the corner. -/
@[expose] def CellTouchesCorner {n : ℕ} (a : Vertex n) (z : GridCorner n) : Prop :=
  a.val.1.val ≤ z.val.1 ∧ z.val.1 ≤ a.val.1.val+1 ∧
    a.val.2.val ≤ z.val.2 ∧ z.val.2 ≤ a.val.2.val+1

/-- The cell has a corner representing the given face. -/
@[expose] def CellTouchesFace {n : ℕ} (a : Vertex n) (f : GridFace n) : Prop :=
  ∃ z : GridCorner n, CellTouchesCorner a z ∧ Quot.mk _ z = f

theorem cellTouchesCorner_left_right {n : ℕ} (e : ↥(edges n)) :
    CellTouchesCorner e.val.1 (leftCorner e.val) ∧ CellTouchesCorner e.val.2 (leftCorner e.val) ∧
    CellTouchesCorner e.val.1 (rightCorner e.val) ∧ CellTouchesCorner e.val.2 (rightCorner e.val) := by
  have he := (Finset.mem_filter.mp e.property).2
  dsimp only [CellTouchesCorner,leftCorner,rightCorner]
  rcases he with ⟨hx,hy⟩ | ⟨hy,hx⟩ <;> omega

theorem cellTouchesFace_left_right {n : ℕ} (e : ↥(edges n)) :
    CellTouchesFace e.val.1 (leftFace e.val) ∧ CellTouchesFace e.val.2 (leftFace e.val) ∧
    CellTouchesFace e.val.1 (rightFace e.val) ∧ CellTouchesFace e.val.2 (rightFace e.val) := by
  have ⟨h₁,h₂,h₃,h₄⟩ := cellTouchesCorner_left_right e
  exact ⟨⟨_,h₁,rfl⟩,⟨_,h₂,rfl⟩,⟨_,h₃,rfl⟩,⟨_,h₄,rfl⟩⟩

theorem cellTouchesFace_iff_outerRing {n : ℕ} {B : MissingBlock n} (hB : B.Valid)
    {z : GridCorner n} (hz : B.ContainsCorner z) {a : Vertex n} :
    CellTouchesFace a (Quot.mk _ z) ↔ B.OuterRing a.val := by
  constructor
  · rintro ⟨u,hu,huq⟩
    have huB : B.ContainsCorner u := by
      rcases gridFace_eq_imp_common_block huq with rfl | ⟨C,hC,huC,hzC⟩
      · exact hz
      · exact (missingBlock_eq_of_common_corner hC hB hzC hz) ▸ huC
    exact B.outerRing_of_containsCorner_of_vertex hB huB a ⟨hu.1,hu.2.1⟩ ⟨hu.2.2.1,hu.2.2.2⟩
  · intro ha
    let d := B.bounds
    let i := a.val.1.val
    let j := a.val.2.val
    let x := max d.x i
    let y := max d.y j
    have ⟨_,hx,hX,hy,hY⟩ := B.bounds_strictly_inside
    change 0 < d.x at hx
    change 0 < d.y at hy
    change d.x+d.width < 3^n at hX
    change d.y+d.width < 3^n at hY
    change d.x-1 ≤ i ∧ i ≤ d.x+d.width ∧ d.y-1 ≤ j ∧ j ≤ d.y+d.width ∧ _ at ha
    have hu : i ≤ x ∧ x ≤ i+1 ∧ d.x ≤ x ∧ x ≤ d.x+d.width := by dsimp only [x]; omega
    have hv : j ≤ y ∧ y ≤ j+1 ∧ d.y ≤ y ∧ y ≤ d.y+d.width := by dsimp only [y]; omega
    let u : GridCorner n := ⟨(x,y),hu.2.2.2.trans hX.le,hv.2.2.2.trans hY.le⟩
    exact ⟨u,⟨hu.1,hu.2.1,hv.1,hv.2.1⟩,
      gridFace_eq_of_common_block hB ⟨hu.2.2.1,hu.2.2.2,hv.2.2.1,hv.2.2.2⟩ hz⟩

private theorem cellTouchesFace_iff_touches_singleton {n : ℕ} {z : GridCorner n}
    (hz : ¬ ∃ B : MissingBlock n, B.Valid ∧ B.ContainsCorner z) {a : Vertex n} :
    CellTouchesFace a (Quot.mk _ z) ↔ CellTouchesCorner a z := by
  constructor
  · rintro ⟨u,hu,huq⟩
    rcases gridFace_eq_imp_common_block huq with rfl | ⟨B,hB,_,hzB⟩
    · exact hu
    · exact False.elim (hz ⟨B,hB,hzB⟩)
  · exact fun h ↦ ⟨z,h,rfl⟩

private theorem isRetained_of_touches_singleton {n : ℕ} {z : GridCorner n}
    (hz : ¬ ∃ B : MissingBlock n, B.Valid ∧ B.ContainsCorner z) {a : Grid n}
    (ha : a.1.val ≤ z.val.1 ∧ z.val.1 ≤ a.1.val+1 ∧ a.2.val ≤ z.val.2 ∧ z.val.2 ≤ a.2.val+1) :
    IsRetained a := by
  cases h : missingBlockLabel a with
  | none => exact (missingBlockLabel_eq_none_iff a).mp h
  | some B =>
    obtain ⟨hB,hBa⟩ := (missingBlockLabel_eq_some_iff a B).mp h
    have hh : B.ContainsCorner z := by
      unfold MissingBlock.Contains at hBa
      unfold MissingBlock.ContainsCorner
      omega
    exact False.elim (hz ⟨B,hB,hh⟩)

private theorem faceStar_step_x {n : ℕ} {a b : Vertex n} {z : GridCorner n}
    (ha : CellTouchesCorner a z) (hb : CellTouchesCorner b z) (hy : a.val.2 = b.val.2) :
    a = b ∨ (sideGraph n).Adj a b := by
  have ⟨ha₀,ha₁,_,_⟩ := ha
  have ⟨hb₀,hb₁,_,_⟩ := hb
  rcases lt_trichotomy a.val.1.val b.val.1.val with h | he | h
  · exact Or.inr (Or.inl (Or.inl ⟨by omega,hy.symm⟩))
  · exact Or.inl (Subtype.ext (Prod.ext (Fin.ext he) hy))
  · exact Or.inr (Or.inr (Or.inl ⟨by omega,hy⟩))

private theorem faceStar_step_y {n : ℕ} {a b : Vertex n} {z : GridCorner n}
    (ha : CellTouchesCorner a z) (hb : CellTouchesCorner b z) (hx : a.val.1 = b.val.1) :
    a = b ∨ (sideGraph n).Adj a b := by
  have ⟨_,_,ha₀,ha₁⟩ := ha
  have ⟨_,_,hb₀,hb₁⟩ := hb
  rcases lt_trichotomy a.val.2.val b.val.2.val with h | he | h
  · exact Or.inr (Or.inl (Or.inr ⟨by omega,hx.symm⟩))
  · exact Or.inl (Subtype.ext (Prod.ext hx (Fin.ext he)))
  · exact Or.inr (Or.inr (Or.inr ⟨by omega,hx⟩))

private theorem faceStar_steps {n : ℕ} {z : GridCorner n}
    (hz : ¬ ∃ B : MissingBlock n, B.Valid ∧ B.ContainsCorner z) {a b : Vertex n}
    (ha : CellTouchesCorner a z) (hb : CellTouchesCorner b z) :
    ReflTransGen (fun v w ↦ CellTouchesCorner v z ∧ CellTouchesCorner w z ∧ (sideGraph n).Adj v w) a b := by
  let c : Vertex n := ⟨(a.val.1,b.val.2),isRetained_of_touches_singleton hz ⟨ha.1,ha.2.1,hb.2.2⟩⟩
  have hc : CellTouchesCorner c z := ⟨ha.1,ha.2.1,hb.2.2⟩
  have h₁ : ReflTransGen (fun v w ↦ CellTouchesCorner v z ∧ CellTouchesCorner w z ∧ (sideGraph n).Adj v w) a c := by
    rcases faceStar_step_y ha hc rfl with he | he
    · exact he ▸ .refl
    · exact .single ⟨ha,hc,he⟩
  have h₂ : ReflTransGen (fun v w ↦ CellTouchesCorner v z ∧ CellTouchesCorner w z ∧ (sideGraph n).Adj v w) c b := by
    rcases faceStar_step_x hc hb rfl with he | he
    · exact he ▸ .refl
    · exact .single ⟨hc,hb,he⟩
  exact h₁.trans h₂

private theorem faceRing_steps {n : ℕ} {B : MissingBlock n} (hB : B.Valid) {a b : Vertex n}
    (ha : B.OuterRing a.val) (hb : B.OuterRing b.val) :
    ReflTransGen (fun v w ↦ B.OuterRing v.val ∧ B.OuterRing w.val ∧ (sideGraph n).Adj v w) a b := by
  let R (v w : Vertex n) := B.OuterRing v.val ∧ B.OuterRing w.val ∧ (sideGraph n).Adj v w
  obtain ⟨i,rfl⟩ := B.exists_ringVertex_eq hB ha
  obtain ⟨j,rfl⟩ := B.exists_ringVertex_eq hB hb
  have hstart (i : ℕ) (hi : i ≤ B.ringLength) :
      ReflTransGen R (B.ringVertex hB 0 (Nat.zero_le _)) (B.ringVertex hB i hi) := by
    induction i with
    | zero => exact .refl
    | succ i ih =>
      have hi' := (Nat.le_succ i).trans hi
      exact (ih hi').tail ⟨B.ringVertex_outerRing hB _ _,B.ringVertex_outerRing hB _ _,
        B.ringVertex_adj hB hi⟩
  have hsym : Std.Symm R := ⟨fun v w h ↦ ⟨h.2.1,h.1,(sideGraph n).symm.symm v w h.2.2⟩⟩
  have hback : ReflTransGen R (B.ringVertex hB i.val i.isLt.le) (B.ringVertex hB 0 (Nat.zero_le _)) :=
    ReflTransGen.mono (fun _ _ h ↦ hsym.symm _ _ h) _ _ (hstart i.val i.isLt.le).swap
  exact hback.trans (hstart j.val j.isLt.le)

theorem faceCell_side_path {n : ℕ} (f : GridFace n) {a b : Vertex n}
    (ha : CellTouchesFace a f) (hb : CellTouchesFace b f) :
    ReflTransGen (fun v w ↦ CellTouchesFace v f ∧ CellTouchesFace w f ∧ (sideGraph n).Adj v w) a b := by
  obtain ⟨z,rfl⟩ := Quot.exists_rep f
  by_cases hz : ∃ B : MissingBlock n, B.Valid ∧ B.ContainsCorner z
  · obtain ⟨B,hB,hz⟩ := hz
    have he (v : Vertex n) := cellTouchesFace_iff_outerRing hB hz (a := v)
    exact ReflTransGen.mono (fun v w h ↦ ⟨(he v).mpr h.1,(he w).mpr h.2.1,h.2.2⟩) _ _
      (faceRing_steps hB ((he a).mp ha) ((he b).mp hb))
  · have he (v : Vertex n) := cellTouchesFace_iff_touches_singleton hz (a := v)
    exact ReflTransGen.mono (fun v w h ↦ ⟨(he v).mpr h.1,(he w).mpr h.2.1,h.2.2⟩) _ _
      (faceStar_steps hz ((he a).mp ha) ((he b).mp hb))

theorem exists_cellTouchesFace {n : ℕ} (f : GridFace n) : ∃ a : Vertex n, CellTouchesFace a f := by
  obtain ⟨z,rfl⟩ := Quot.exists_rep f
  by_cases hz : ∃ B : MissingBlock n, B.Valid ∧ B.ContainsCorner z
  · obtain ⟨B,hB,hz⟩ := hz
    let a := B.ringVertex hB 0 (Nat.zero_le _)
    exact ⟨a,(cellTouchesFace_iff_outerRing hB hz).mpr (B.ringVertex_outerRing hB _ _)⟩
  let i := min z.val.1 (3^n-1)
  let j := min z.val.2 (3^n-1)
  have hN := grid_width_pos n
  let a : Grid n := ⟨⟨i,(min_le_right _ _).trans_lt (Nat.sub_lt hN Nat.one_pos)⟩,
    ⟨j,(min_le_right _ _).trans_lt (Nat.sub_lt hN Nat.one_pos)⟩⟩
  have h₀ : i ≤ z.val.1 := min_le_left _ _
  have h₁ : j ≤ z.val.2 := min_le_left _ _
  have h₂ : z.val.1 ≤ i+1 := by dsimp [i]; have := z.property.1; omega
  have h₃ : z.val.2 ≤ j+1 := by dsimp [j]; have := z.property.2; omega
  have hr := isRetained_of_touches_singleton (a := a) hz ⟨h₀,h₂,h₁,h₃⟩
  exact ⟨⟨a,hr⟩,z,⟨h₀,h₂,h₁,h₃⟩,rfl⟩

/-- The union of the physical carpet cells incident to the dual face. -/
@[expose] noncomputable def faceCellSupport {n : ℕ} (f : GridFace n) : Set Carpet :=
  ⋃ a : {a : Vertex n // CellTouchesFace a f}, gridCellInCarpet a.val

theorem isCompact_faceCellSupport {n : ℕ} (f : GridFace n) : IsCompact (faceCellSupport f) :=
  isCompact_iUnion fun a ↦ isCompact_gridCellInCarpet a.val

theorem isPreconnected_faceCellSupport {n : ℕ} (f : GridFace n) : IsPreconnected (faceCellSupport f) := by
  let R (v w : Vertex n) := CellTouchesFace v f ∧ CellTouchesFace w f ∧ (sideGraph n).Adj v w
  let T := {v : Vertex n // CellTouchesFace v f}
  let cell (v : T) := gridCellInCarpet v.val
  let Q (v w : T) := (cell v ∩ cell w).Nonempty
  have lift {x y : Vertex n} (h : ReflTransGen R x y) (hx : CellTouchesFace x f)
      (hy : CellTouchesFace y f) : ReflTransGen Q ⟨x,hx⟩ ⟨y,hy⟩ := by
    induction h with
    | refl => exact .refl
    | @tail a b _ hab ih =>
      obtain ⟨z,hz,_⟩ := (sideGraph_adj_iff_two_common_points hab.2.2.ne).mp hab.2.2
      exact (ih hab.1).tail ⟨⟨z,(gridCell_eq_carpet_inter_gridSquare a ▸ hz.1).1⟩,hz.1,hz.2⟩
  exact IsPreconnected.iUnion_of_reflTransGen (s := cell) (fun v ↦ isPreconnected_gridCellInCarpet v.val)
    (fun a b ↦ lift (faceCell_side_path f a.property b.property) a.property b.property)

end AttainmentCarpet
