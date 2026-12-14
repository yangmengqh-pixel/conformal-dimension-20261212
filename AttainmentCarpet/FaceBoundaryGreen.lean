module

public import AttainmentCarpet.DualCharge
public import AttainmentCarpet.SidePorts

/-!
# The Green pairing with a bottom boundary test

An arbitrary face test vanishing on three sides is a zero-boundary
stream plus its bottom trace. The first term has zero charge and the
second pairs only with horizontal bottom-row increments.
-/

public section

open scoped BigOperators

namespace AttainmentCarpet

theorem faceCornerArray_of_le {n : ℕ} (T : GridFace n → ℝ) (a : GridCorner n) :
    faceCornerArray T a.val.1 a.val.2 = T (Quot.mk _ a) :=
  faceCornerArray_at T a.property.1 a.property.2

private theorem faceCornerArray_eq_across_missing_upward {n : ℕ} (T : GridFace n → ℝ)
    {i j : ℕ} (hi : 0 < i) (hI : i < 3^n) (hj : j < 3^n)
    (hmiss : ¬ ∃ e ∈ edges n, CrossesUpward e i j) :
    faceCornerArray T i (j+1) = faceCornerArray T i j := by
  let a : GridCorner n := ⟨(i,j),hI.le,hj.le⟩
  let b : GridCorner n := ⟨(i,j+1),hI.le,hj⟩
  have h := Quot.sound (r := MissingPrimalEdge) (a := a) (b := b) (Or.inl ⟨hi,hI,rfl,hmiss⟩)
  exact (faceCornerArray_of_le T b).trans ((congrArg T h).symm.trans (faceCornerArray_of_le T a).symm)

private theorem faceCornerArray_eq_across_missing_rightward {n : ℕ} (T : GridFace n → ℝ)
    {i j : ℕ} (hi : i < 3^n) (hj : 0 < j) (hJ : j < 3^n)
    (hmiss : ¬ ∃ e ∈ edges n, CrossesRightward e i j) :
    faceCornerArray T (i+1) j = faceCornerArray T i j := by
  let a : GridCorner n := ⟨(i,j),hi.le,hJ.le⟩
  let b : GridCorner n := ⟨(i+1,j),hi,hJ.le⟩
  have h := Quot.sound (r := MissingPrimalEdge) (a := a) (b := b) (Or.inr ⟨hj,hJ,rfl,hmiss⟩)
  exact (faceCornerArray_of_le T b).trans ((congrArg T h).symm.trans (faceCornerArray_of_le T a).symm)

private theorem exists_original_edge_crossing_bottom {n i : ℕ} (hi : 0 < i) (hI : i < 3 ^ n) :
    ∃ e ∈ edges n, CrossesUpward e i 0 := by
  let a := SquareSide.portVertex n .bottom ⟨i-1,(Nat.sub_le _ _).trans_lt hI⟩
  let b := SquareSide.portVertex n .bottom ⟨i,hI⟩
  have he : i - 1 + 1 = i := by omega
  exact ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨he.symm,rfl⟩⟩,he,rfl,rfl,rfl⟩

private theorem gridStream_pairing_eq_zero {n : ℕ} (hn : 0 < n)
    {S : ℕ → ℕ → ℝ} {J : Vertex n × Vertex n → ℝ} (hS : IsGridStream J S)
    (hSides : ∀ j ≤ 3 ^ n, S 0 j = 0 ∧ S (3 ^ n) j = 0) (g : Vertex n → ℝ) :
    (∑ e ∈ edges n, J e * (g e.2 - g e.1)) = 0 := by
  classical
  let D : FaceGraph (Vertex n × Vertex n) (Vertex n) := ⟨edges n,Prod.snd,Prod.fst⟩
  change (∑ e ∈ D.edges, J e * D.increment g e) = _
  rw [D.sum_increment_mul_eq_sum_faceSum]
  apply Finset.sum_eq_zero
  intro a _
  change vertexCharge J a * g a = 0
  have hcharge : vertexCharge J a = 0 := by
    by_cases h₀ : a.val.1.val = 0
    · have h := hS.left_step_eq_neg_charge hn h₀
      rw [(hSides _ a.val.2.isLt).1,(hSides _ a.val.2.isLt.le).1,sub_self] at h
      exact neg_eq_zero.mp h.symm
    by_cases h₁ : a.val.1.val + 1 = 3 ^ n
    · have h := hS.right_step_eq_charge hn h₁
      rw [(hSides _ a.val.2.isLt).2,(hSides _ a.val.2.isLt.le).2,sub_self] at h
      exact h.symm
    exact hS.charge_eq_zero a h₀ h₁
  rw [hcharge,zero_mul]

theorem faceGraph_pairing_bottom_boundary {n : ℕ} (hn : 0 < n)
    (T : GridFace n → ℝ)
    (hTop : ∀ i ≤ 3 ^ n, faceCornerArray T i (3 ^ n) = 0)
    (hSides : ∀ j ≤ 3 ^ n, faceCornerArray T 0 j = 0 ∧ faceCornerArray T (3 ^ n) j = 0)
    (g : Vertex n → ℝ) :
    (∑ e ∈ edges n, (g e.2 - g e.1) * (T (leftFace e) - T (rightFace e))) =
      -(∑ e ∈ (edges n).filter (fun e ↦ e.2.val.2.val = 0), (g e.2 - g e.1) * T (rightFace e)) := by
  let S := faceCornerArray T
  let B (i j : ℕ) := if j = 0 then S i 0 else 0
  let I (i j : ℕ) := if j = 0 then 0 else S i j
  have hI : IsGridStream (rotatedCurrent (n := n) I) I := by
    apply IsGridStream.of_missing_steps
    · simp [I]
    · intro i hi
      simp only [I,S,ite_eq_right (grid_width_pos n).ne',hTop _ hi,hTop _ (Nat.zero_le _)]
    · intro i hi j hj hmiss
      by_cases h₀ : j = 0
      · simp [I,h₀]
      by_cases hJ : j = 3 ^ n
      · subst j
        simp only [I,S,ite_eq_right (grid_width_pos n).ne',hTop _ hi,hTop _ hi.le]
      simpa only [I,ite_eq_right h₀] using
        faceCornerArray_eq_across_missing_rightward T hi (Nat.pos_of_ne_zero h₀) (lt_of_le_of_ne hj hJ) hmiss
    · intro i hi hI j hj hmiss
      have h₀ : j ≠ 0 := by
        intro he
        subst j
        exact hmiss (exists_original_edge_crossing_bottom hi hI)
      simpa only [I,ite_eq_right (Nat.add_one_ne_zero _),ite_eq_right h₀] using
        faceCornerArray_eq_across_missing_upward T hi hI hj hmiss
  have hZero := gridStream_pairing_eq_zero hn hI (g := g) (fun j hj ↦ by
    by_cases h₀ : j = 0
    · simp [I,h₀]
    · simpa only [I,S,ite_eq_right h₀] using hSides _ hj)
  have hdecomp (e : Vertex n × Vertex n) :
      T (leftFace e) - T (rightFace e) = rotatedCurrent I e + rotatedCurrent B e := by
    dsimp only [rotatedCurrent, leftFace, rightFace]
    rw [← faceCornerArray_of_le T (leftCorner e),← faceCornerArray_of_le T (rightCorner e)]
    have he (i j : ℕ) : S i j = I i j + B i j := by
      by_cases h : j = 0
      · simp [I,B,h]
      · simp [I,B,h]
    change S _ _ - S _ _ = _
    rw [he,he]
    ring
  have hBot (e : Vertex n × Vertex n) :
      rotatedCurrent B e = if e.2.val.2.val = 0 then -T (rightFace e) else 0 := by
    unfold rotatedCurrent
    change (if e.1.val.2.val + 1 = 0 then S _ 0 else 0) -
      (if e.2.val.2.val = 0 then S _ 0 else 0) = _
    rw [ite_eq_right (Nat.add_one_ne_zero _),zero_sub]
    by_cases he : e.2.val.2.val = 0
    · have h := faceCornerArray_of_le T (rightCorner e)
      change S (rightCorner e).val.1 e.2.val.2.val = T (rightFace e) at h
      rw [he] at h
      rw [ite_eq_left he,ite_eq_left he,h]
    · simp [he]
  simp_rw [hdecomp,mul_add,Finset.sum_add_distrib]
  have hZ : (∑ e ∈ edges n, (g e.2 - g e.1) * rotatedCurrent I e) = 0 := by
    simpa only [mul_comm (g _ - g _)] using hZero
  rw [hZ,zero_add,Finset.sum_filter,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  rw [hBot]
  by_cases he : e.2.val.2.val = 0 <;> simp [he]

end AttainmentCarpet
