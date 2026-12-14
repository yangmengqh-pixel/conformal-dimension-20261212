module

public import AttainmentCarpet.GridSymmetry
public import AttainmentCarpet.FiniteFaces
public import AttainmentCarpet.StreamTransform

/-!
# Horizontal reflection of a conjugate grid pair

Reflecting the stream and reflecting and negating the voltage preserve
the conjugate equation. The reflection acts on actual quotient faces.
-/

public section

namespace AttainmentCarpet

@[expose] def horizontalMirrorCorner {n : ℕ} (z : GridCorner n) : GridCorner n :=
  ⟨(3^n-z.val.1,z.val.2),Nat.sub_le _ _,z.property.2⟩

private theorem crossesUpward_horizontalMirrorEdge {n i j : ℕ} {e : Vertex n × Vertex n}
    (h : CrossesUpward e i j) :
    CrossesUpward (horizontalMirrorEdge e) (3^n-i) j := by
  have h₀ := e.1.val.1.isLt
  have h₁ := e.2.val.1.isLt
  obtain ⟨hx,hy,hx',hy'⟩ := h
  have he : e.1.val.2 = e.2.val.2 := Fin.ext (hy.trans hy'.symm)
  rw [horizontalMirrorEdge,ite_eq_left he]
  change (3^n-(e.2.val.1.val+1))+1 = 3^n-i ∧ e.2.val.2.val = j ∧
    3^n-(e.1.val.1.val+1) = 3^n-i ∧ e.1.val.2.val = j
  omega

private theorem crossesRightward_horizontalMirrorEdge {n i j : ℕ} {e : Vertex n × Vertex n}
    (h : CrossesRightward e i j) :
    CrossesRightward (horizontalMirrorEdge e) (3^n-(i+1)) j := by
  obtain ⟨hy,hx,hy',hx'⟩ := h
  have he : e.1.val.2 ≠ e.2.val.2 := fun h ↦ by have hh := congrArg Fin.val h; omega
  rw [horizontalMirrorEdge,ite_eq_right he]
  change e.1.val.2.val+1 = j ∧ 3^n-(e.1.val.1.val+1) = 3^n-(i+1) ∧
    e.2.val.2.val = j ∧ 3^n-(e.2.val.1.val+1) = 3^n-(i+1)
  omega

@[expose] def horizontalMirrorFace {n : ℕ} : GridFace n → GridFace n :=
  Quot.lift (fun z ↦ Quot.mk _ (horizontalMirrorCorner z)) (by
    intro z w hz
    rcases hz with ⟨hz₀,hz₁,hw,hmiss⟩ | ⟨hz₀,hz₁,hw,hmiss⟩
    · apply Quot.sound
      left
      change 0 < 3^n-z.val.1 ∧ 3^n-z.val.1 < 3^n ∧
        (3^n-w.val.1,w.val.2) = (3^n-z.val.1,z.val.2+1) ∧
        ¬ ∃ e ∈ edges n, CrossesUpward e (3^n-z.val.1) z.val.2
      refine ⟨by omega,by omega,by rw [hw],?_⟩
      rintro ⟨e,he,hcross⟩
      have h := crossesUpward_horizontalMirrorEdge hcross
      rw [show 3^n-(3^n-z.val.1)=z.val.1 by omega] at h
      exact hmiss ⟨_,horizontalMirrorEdge_maps_edges he,h⟩
    · symm
      apply Quot.sound
      right
      change 0 < w.val.2 ∧ w.val.2 < 3^n ∧
        (3^n-z.val.1,z.val.2) = (3^n-w.val.1+1,w.val.2) ∧
        ¬ ∃ e ∈ edges n, CrossesRightward e (3^n-w.val.1) w.val.2
      have hw₀ : w.val.1 = z.val.1+1 := congrArg Prod.fst hw
      have hw₁ := congrArg Prod.snd hw
      change w.val.2 = z.val.2 at hw₁
      have hwN := w.property.1
      refine ⟨hw₁.symm ▸ hz₀,hw₁.symm ▸ hz₁,Prod.ext (by omega) hw₁.symm,?_⟩
      rintro ⟨e,he,hcross⟩
      have h := crossesRightward_horizontalMirrorEdge hcross
      rw [show 3^n-(3^n-w.val.1+1)=z.val.1 by omega,hw₁] at h
      exact hmiss ⟨_,horizontalMirrorEdge_maps_edges he,h⟩)

theorem horizontalMirrorFace_mk {n : ℕ} (z : GridCorner n) :
    horizontalMirrorFace (Quot.mk _ z) = Quot.mk _ (horizontalMirrorCorner z) := rfl

theorem horizontalMirrorFace_faces {n : ℕ} {e : Vertex n × Vertex n} (he : e ∈ edges n) :
    if e.1.val.2 = e.2.val.2 then
      horizontalMirrorFace (leftFace e) = leftFace (horizontalMirrorEdge e) ∧
      horizontalMirrorFace (rightFace e) = rightFace (horizontalMirrorEdge e)
    else
      horizontalMirrorFace (leftFace e) = rightFace (horizontalMirrorEdge e) ∧
      horizontalMirrorFace (rightFace e) = leftFace (horizontalMirrorEdge e) := by
  have e₁ := e.1.val.1.isLt
  have e₂ := e.2.val.1.isLt
  rcases (Finset.mem_filter.mp he).2 with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · rw [ite_eq_left hy.symm,horizontalMirrorEdge,ite_eq_left hy.symm]
    have hh := congrArg Fin.val hy
    constructor <;> apply congrArg (Quot.mk MissingPrimalEdge) <;> apply Subtype.ext <;>
      apply Prod.ext <;> dsimp only [horizontalMirrorCorner,leftCorner,rightCorner,horizontalMirror,Fin.val_rev] <;> omega
  · have hne : e.1.val.2 ≠ e.2.val.2 := fun h ↦ by have hh := congrArg Fin.val h; omega
    rw [ite_eq_right hne,horizontalMirrorEdge,ite_eq_right hne]
    have hh := congrArg Fin.val hx
    constructor <;> apply congrArg (Quot.mk MissingPrimalEdge) <;> apply Subtype.ext <;>
      apply Prod.ext <;> dsimp only [horizontalMirrorCorner,leftCorner,rightCorner,horizontalMirror,Fin.val_rev] <;> omega

theorem reflected_conjugate_grid_pair {n : ℕ} (p : ℝ) (U : Vertex n → ℝ) (S : GridFace n → ℝ)
    (hS : ∀ e ∈ edges n, S (leftFace e)-S (rightFace e) = signedPower p (U e.2-U e.1)) :
    ∀ e ∈ edges n,
      (S ∘ horizontalMirrorFace) (leftFace e)-(S ∘ horizontalMirrorFace) (rightFace e) =
        signedPower p ((-U (horizontalMirror e.2))-(-U (horizontalMirror e.1))) := by
  intro e he
  have h := hS (horizontalMirrorEdge e) (horizontalMirrorEdge_maps_edges he)
  have hf := horizontalMirrorFace_faces he
  dsimp only [Function.comp_apply]
  by_cases heq : e.1.val.2 = e.2.val.2
  · rw [ite_eq_left heq] at hf
    rw [hf.1,hf.2,h,horizontalMirrorEdge,ite_eq_left heq]
    congr 1
    ring
  · rw [ite_eq_right heq] at hf
    rw [hf.1,hf.2,← neg_sub,h,horizontalMirrorEdge,ite_eq_right heq,← signedPower_neg]
    congr 1
    ring

theorem IsGridStream.reflect_horizontally {n : ℕ} {p : ℝ} {U : Vertex n → ℝ} {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (U e.2-U e.1)) S) :
    IsGridStream (fun e ↦ signedPower p ((1-U (horizontalMirror e.2))-(1-U (horizontalMirror e.1))))
      (fun i j ↦ S (3^n-i) j) := by
  let R (i j : ℕ) := S (3^n-i) j
  have hbot (i : ℕ) (_ : i ≤ 3^n) : R i 0 = R 0 0 :=
    (hS.bottom _ (Nat.sub_le _ _)).trans (hS.bottom _ (Nat.sub_le _ _)).symm
  have htop (i : ℕ) (_ : i ≤ 3^n) : R i (3^n) = R 0 (3^n) :=
    (hS.top _ (Nat.sub_le _ _)).trans (hS.top _ (Nat.sub_le _ _)).symm
  have hR : IsGridStream (rotatedCurrent (n := n) R) R := by
    apply IsGridStream.of_missing_steps hbot htop
    · intro i hi j hj hmiss
      rcases eq_or_lt_of_le hj with hj | hj
      · subst j
        exact (htop (i+1) hi).trans (htop i hi.le).symm
      by_cases hj₀ : j = 0
      · subst j
        exact (hbot (i+1) hi).trans (hbot i hi.le).symm
      let a : GridCorner n := ⟨(i,j),hi.le,hj.le⟩
      let b : GridCorner n := ⟨(i+1,j),hi,hj.le⟩
      have h := Quot.sound (r := MissingPrimalEdge) (a := a) (b := b)
        (Or.inr ⟨Nat.pos_of_ne_zero hj₀,hj,rfl,hmiss⟩)
      exact (congrArg (hS.faceValues ∘ horizontalMirrorFace) h).symm
    · intro i hi hI j hj hmiss
      let a : GridCorner n := ⟨(i,j),hI.le,hj.le⟩
      let b : GridCorner n := ⟨(i,j+1),hI.le,hj⟩
      have h := Quot.sound (r := MissingPrimalEdge) (a := a) (b := b) (Or.inl ⟨hi,hI,rfl,hmiss⟩)
      exact (congrArg (hS.faceValues ∘ horizontalMirrorFace) h).symm
  let J (e : Vertex n × Vertex n) :=
    signedPower p ((1-U (horizontalMirror e.2))-(1-U (horizontalMirror e.1)))
  have hJ (e : Vertex n × Vertex n) (he : e ∈ edges n) : rotatedCurrent R e = J e := by
    have h := reflected_conjugate_grid_pair p U hS.faceValues (fun _ he ↦ hS.rotatedCurrent_eq he) e he
    change rotatedCurrent R e = signedPower p ((-U (horizontalMirror e.2))-(-U (horizontalMirror e.1))) at h
    rw [h]
    congr 1
    ring
  refine ⟨hbot,htop,?_,?_⟩
  · intro i hi j hj
    have h : verticalCurrent J i j = verticalCurrent (rotatedCurrent (n := n) R) i j := by
      apply Finset.sum_congr rfl
      intro e he
      rw [hJ e he]
    rw [h]
    exact hR.rightStep i hi j hj
  · intro i hi hI j hj
    have h : horizontalCurrent J i j = horizontalCurrent (rotatedCurrent (n := n) R) i j := by
      apply Finset.sum_congr rfl
      intro e he
      rw [hJ e he]
    rw [h]
    exact hR.upStep i hi hI j hj

end AttainmentCarpet
