module

public import AttainmentCarpet.SubcellFaces
public import AttainmentCarpet.GridFaceGeometry

/-!
# Saturation of restricted interior face classes

Any original representative of a face with an interior model corner
is itself a model corner in that face. A lifted missing-edge step
cannot reach the model perimeter, since all its corners belong to a
deleted block strictly inside the square.
-/

public section

open Set Relation Function

namespace AttainmentCarpet

@[expose] def GridCorner.StrictInterior {n : ℕ} (u : GridCorner n) : Prop :=
  0 < u.val.1 ∧ u.val.1 < 3^n ∧ 0 < u.val.2 ∧ u.val.2 < 3^n

theorem MissingBlock.strictInterior_of_containsCorner {n : ℕ} (B : MissingBlock n)
    {u : GridCorner n} (hu : B.ContainsCorner u) : u.StrictInterior := by
  obtain ⟨_,hx,hX,hy,hY⟩ := B.bounds_strictly_inside
  exact ⟨hx.trans_le hu.1,hu.2.1.trans_lt hX,hy.trans_le hu.2.2.1,hu.2.2.2.trans_lt hY⟩

private theorem lift_missing_upward {k m : ℕ} (A : Vertex k) {u v : GridCorner (k+m)}
    {i j : ℕ} (hi : 0 < i) (hI : i < 3^m) (hj : j < 3^m)
    (hu : u.val = (3^m*gridIndex A 0+i,3^m*gridIndex A 1+j))
    (hv : v.val = (u.val.1,u.val.2+1))
    (hm : ¬ ∃ e ∈ edges (k+m), CrossesUpward e u.val.1 u.val.2) :
    ∃ a b : GridCorner m, subcellCorner A a = u ∧ subcellCorner A b = v ∧ MissingPrimalEdge a b := by
  let a : GridCorner m := ⟨(i,j),hI.le,hj.le⟩
  let b : GridCorner m := ⟨(i,j+1),hI.le,hj⟩
  have ha : subcellCorner A a = u := Subtype.ext hu.symm
  have hb : subcellCorner A b = v := by
    apply Subtype.ext
    change (3^m*gridIndex A 0+i,3^m*gridIndex A 1+(j+1)) = v.val
    rw [hv,hu,← Nat.add_assoc]
  have hmiss : ¬ ∃ e ∈ edges m, CrossesUpward e i j := by
    intro he
    apply hm
    rw [hu]
    exact (exists_subcell_edge_crossing_upward_iff A hi hI hj).mpr he
  exact ⟨a,b,ha,hb,Or.inl ⟨hi,hI,rfl,hmiss⟩⟩

private theorem lift_missing_rightward {k m : ℕ} (A : Vertex k) {u v : GridCorner (k+m)}
    {i j : ℕ} (hi : i < 3^m) (hj : 0 < j) (hJ : j < 3^m)
    (hu : u.val = (3^m*gridIndex A 0+i,3^m*gridIndex A 1+j))
    (hv : v.val = (u.val.1+1,u.val.2))
    (hm : ¬ ∃ e ∈ edges (k+m), CrossesRightward e u.val.1 u.val.2) :
    ∃ a b : GridCorner m, subcellCorner A a = u ∧ subcellCorner A b = v ∧ MissingPrimalEdge a b := by
  let a : GridCorner m := ⟨(i,j),hi.le,hJ.le⟩
  let b : GridCorner m := ⟨(i+1,j),hi,hJ.le⟩
  have ha : subcellCorner A a = u := Subtype.ext hu.symm
  have hb : subcellCorner A b = v := by
    apply Subtype.ext
    change (3^m*gridIndex A 0+(i+1),3^m*gridIndex A 1+j) = v.val
    rw [hv,hu,← Nat.add_assoc]
  have hmiss : ¬ ∃ e ∈ edges m, CrossesRightward e i j := by
    intro he
    apply hm
    rw [hu]
    exact (exists_subcell_edge_crossing_rightward_iff A hi hj hJ).mpr he
  exact ⟨a,b,ha,hb,Or.inr ⟨hj,hJ,rfl,hmiss⟩⟩

theorem subcellCorner_injective {k m : ℕ} (A : Vertex k) :
    Injective (subcellCorner (m := m) A) := by
  intro u v h
  apply Subtype.ext
  have h' := congrArg Subtype.val h
  exact Prod.ext (Nat.add_left_cancel (congrArg Prod.fst h')) (Nat.add_left_cancel (congrArg Prod.snd h'))

private theorem lift_missing_from_interior {k m : ℕ} (A : Vertex k) {u : GridCorner m}
    (hu : u.StrictInterior) {v : GridCorner (k+m)} (h : MissingPrimalEdge (subcellCorner A u) v) :
    ∃ w : GridCorner m, subcellCorner A w = v ∧ MissingPrimalEdge u w := by
  have ⟨hi,hI,hj,hJ⟩ := hu
  rcases h with ⟨_,_,hv,hm⟩ | ⟨_,_,hv,hm⟩
  · obtain ⟨a,b,ha,hb,hab⟩ := lift_missing_upward A hi hI hJ rfl hv hm
    exact ⟨b,hb,subcellCorner_injective A ha ▸ hab⟩
  · obtain ⟨a,b,ha,hb,hab⟩ := lift_missing_rightward A hI hj hJ rfl hv hm
    exact ⟨b,hb,subcellCorner_injective A ha ▸ hab⟩

private theorem lift_missing_to_interior {k m : ℕ} (A : Vertex k) {u : GridCorner m}
    (hu : u.StrictInterior) {v : GridCorner (k+m)} (h : MissingPrimalEdge v (subcellCorner A u)) :
    ∃ w : GridCorner m, subcellCorner A w = v ∧ MissingPrimalEdge w u := by
  have ⟨hi,hI,hj,hJ⟩ := hu
  rcases h with ⟨_,_,hv,hm⟩ | ⟨_,_,hv,hm⟩
  · have hj' : u.val.2-1 < 3^m := (Nat.sub_le _ _).trans_lt hJ
    have hv' : v.val = (3^m*gridIndex A 0+u.val.1,3^m*gridIndex A 1+(u.val.2-1)) := by
      change (3^m*gridIndex A 0+u.val.1,3^m*gridIndex A 1+u.val.2) = (v.val.1,v.val.2+1) at hv
      exact Prod.ext (congrArg Prod.fst hv).symm (by have he := congrArg Prod.snd hv; dsimp at he; omega)
    obtain ⟨a,b,ha,hb,hab⟩ := lift_missing_upward A hi hI hj' hv' hv hm
    exact ⟨a,ha,subcellCorner_injective A hb ▸ hab⟩
  · have hi' : u.val.1-1 < 3^m := (Nat.sub_le _ _).trans_lt hI
    have hv' : v.val = (3^m*gridIndex A 0+(u.val.1-1),3^m*gridIndex A 1+u.val.2) := by
      change (3^m*gridIndex A 0+u.val.1,3^m*gridIndex A 1+u.val.2) = (v.val.1+1,v.val.2) at hv
      exact Prod.ext (by have he := congrArg Prod.fst hv; dsimp at he; omega) (congrArg Prod.snd hv).symm
    obtain ⟨a,b,ha,hb,hab⟩ := lift_missing_rightward A hi' hj hJ hv' hv hm
    exact ⟨a,ha,subcellCorner_injective A hb ▸ hab⟩

theorem subcellFace_interior_representative {k m : ℕ} (A : Vertex k) {u : GridCorner m}
    (hu : u.StrictInterior) {v : GridCorner (k+m)}
    (hv : subcellFace A (Quot.mk _ u) = Quot.mk _ v) :
    ∃ w : GridCorner m, w.StrictInterior ∧ subcellCorner A w = v ∧
      (Quot.mk MissingPrimalEdge w : GridFace m) = Quot.mk _ u := by
  change (Quot.mk MissingPrimalEdge (subcellCorner A u) : GridFace (k+m)) = Quot.mk _ v at hv
  let P (v : GridCorner (k+m)) := ∃ w : GridCorner m, w.StrictInterior ∧ subcellCorner A w = v ∧
    (Quot.mk MissingPrimalEdge w : GridFace m) = Quot.mk _ u
  change P v
  have hP (v w : GridCorner (k+m)) (h : MissingPrimalEdge v w) : P v ↔ P w := by
    constructor
    · rintro ⟨a,ha,rfl,haq⟩
      obtain ⟨b,hb,hab⟩ := lift_missing_from_interior A ha h
      obtain ⟨B,_,_,hbB⟩ := missingPrimalEdge_shares_block hab
      exact ⟨b,B.strictInterior_of_containsCorner hbB,hb,(Quot.sound hab).symm.trans haq⟩
    · rintro ⟨b,hb,rfl,hbq⟩
      obtain ⟨a,ha,hab⟩ := lift_missing_to_interior A hb h
      obtain ⟨B,_,haB,_⟩ := missingPrimalEdge_shares_block hab
      exact ⟨a,B.strictInterior_of_containsCorner haB,ha,(Quot.sound hab).trans hbq⟩
  let Q : GridFace (k+m) → Prop := Quot.lift P fun a b h ↦ propext (hP a b h)
  change Q (Quot.mk _ v)
  rw [← hv]
  exact ⟨u,hu,rfl,rfl⟩

theorem eq_of_subcellFace_eq_of_strictInterior {k m : ℕ} (A : Vertex k)
    {u : GridCorner m} (hu : u.StrictInterior) {v : GridFace m}
    (h : subcellFace A (Quot.mk _ u) = subcellFace A v) :
    (Quot.mk MissingPrimalEdge u : GridFace m) = v := by
  obtain ⟨w,rfl⟩ := Quot.exists_rep v
  obtain ⟨w',_,he,hq⟩ := subcellFace_interior_representative A hu h
  rw [subcellCorner_injective A he] at hq
  exact hq.symm

theorem mem_range_subcellEdge_of_interior_face {k m : ℕ} (A : Vertex k) {u : GridCorner m}
    (hu : u.StrictInterior) (e : ↥(edges (k+m)))
    (he : leftFace e.val = subcellFace A (Quot.mk _ u) ∨
      rightFace e.val = subcellFace A (Quot.mk _ u)) : e ∈ range (subcellEdge A) := by
  have hloc {z : GridCorner (k+m)} (hz : subcellFace A (Quot.mk _ u) = Quot.mk _ z)
      (b : Vertex (k+m))
      (hx : b.val.1.val ≤ z.val.1 ∧ z.val.1 ≤ b.val.1.val+1)
      (hy : b.val.2.val ≤ z.val.2 ∧ z.val.2 ≤ b.val.2.val+1) :
      b ∈ range (subcellVertex (m := m) A) := by
    obtain ⟨w,hw,hEq,_⟩ := subcellFace_interior_representative A hu hz
    have ⟨hx₀,hx₁,hy₀,hy₁⟩ := hw
    rw [← hEq] at hx hy
    change b.val.1.val ≤ 3^m*gridIndex A 0+w.val.1 ∧
      3^m*gridIndex A 0+w.val.1 ≤ b.val.1.val+1 at hx
    change b.val.2.val ≤ 3^m*gridIndex A 1+w.val.2 ∧
      3^m*gridIndex A 1+w.val.2 ≤ b.val.2.val+1 at hy
    apply (mem_range_subcellVertex_iff A b).mpr
    intro i
    fin_cases i
    · change 3^m*gridIndex A 0 ≤ b.val.1.val ∧ b.val.1.val < 3^m*gridIndex A 0+3^m
      omega
    · change 3^m*gridIndex A 1 ≤ b.val.2.val ∧ b.val.2.val < 3^m*gridIndex A 1+3^m
      omega
  have hcoords := (Finset.mem_filter.mp e.property).2
  have hboth : e.val.1 ∈ range (subcellVertex (m := m) A) ∧ e.val.2 ∈ range (subcellVertex (m := m) A) := by
    rcases he with he | he
    · refine ⟨hloc he.symm e.val.1 ?_ ?_,hloc he.symm e.val.2 ?_ ?_⟩ <;>
        dsimp only [leftCorner] <;> rcases hcoords with ⟨hx,hy⟩ | ⟨hy,hx⟩ <;> omega
    · refine ⟨hloc he.symm e.val.1 ?_ ?_,hloc he.symm e.val.2 ?_ ?_⟩ <;>
        dsimp only [rightCorner] <;> rcases hcoords with ⟨hx,hy⟩ | ⟨hy,hx⟩ <;> omega
  obtain ⟨a,ha⟩ := hboth.1
  obtain ⟨b,hb⟩ := hboth.2
  have hp : (subcellVertex A a,subcellVertex A b) = e.val := Prod.ext ha hb
  have hE : (a,b) ∈ edges m := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (isSideEdge_subcellVertex_iff A a b).mp (by rwa [ha,hb])⟩
  exact ⟨⟨(a,b),hE⟩,Subtype.ext hp⟩

end AttainmentCarpet
