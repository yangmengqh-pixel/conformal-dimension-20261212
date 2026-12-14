module

public import AttainmentCarpet.FaceBoundaryGreen
public import AttainmentCarpet.ComparisonCoefficient

/-!
# Sublevel and superlevel paths of finite stream differences

Every face can be followed down a grid line to an exterior wedge.
A missing primal crossing stays in the same dual quotient class.
-/

public section

open Set Relation
open scoped BigOperators

namespace AttainmentCarpet

/-- Exterior wedges, together with the four unused corner classes. -/
@[expose] def boundaryFaces (n : ℕ) : Set (GridFace n) :=
  {f | ∃ z : GridCorner n, (z.val.1 = 0 ∨ z.val.1 = 3^n ∨ z.val.2 = 0 ∨ z.val.2 = 3^n) ∧
    f = Quot.mk _ z}

theorem dualFaceGraph_reaches_boundary {n : ℕ} (f : GridFace n) :
    ∃ b ∈ boundaryFaces n, ReflTransGen (dualFaceGraph n).Adj f b := by
  induction f using Quot.inductionOn with
  | _ z =>
    by_cases hz : (Quot.mk MissingPrimalEdge z : GridFace n) ∈ boundaryFaces n
    · exact ⟨_,hz,.refl⟩
    have h₀ : 0 < z.val.1 := Nat.pos_of_ne_zero (fun he ↦ hz ⟨z,Or.inl he,rfl⟩)
    have h₁ : z.val.1 < 3^n :=
      lt_of_le_of_ne z.property.1 (fun he ↦ hz ⟨z,Or.inr (Or.inl he),rfl⟩)
    let c (j : ℕ) (hj : j ≤ 3^n) : GridCorner n := ⟨(z.val.1,j),h₁.le,hj⟩
    have hpath (j : ℕ) (hj : j ≤ 3^n) :
        ReflTransGen (dualFaceGraph n).Adj (Quot.mk _ (c j hj)) (Quot.mk _ (c 0 (Nat.zero_le _))) := by
      induction j with
      | zero => exact .refl
      | succ j ih =>
        have hj' : j < 3^n := hj
        let u := c j hj'.le
        let v := c (j+1) hj
        by_cases he : ∃ e ∈ edges n, CrossesUpward e z.val.1 j
        · obtain ⟨e,he,hx,hy,hx',hy'⟩ := he
          have hL : leftCorner e = v := Subtype.ext (Prod.ext hx' (congrArg (·+1) hy))
          have hR : rightCorner e = u := Subtype.ext (Prod.ext hx hy')
          have hstep : (dualFaceGraph n).Adj (Quot.mk _ v) (Quot.mk _ u) :=
            ⟨e,he,Or.inl ⟨congrArg (Quot.mk _) hL,congrArg (Quot.mk _) hR⟩⟩
          exact (ReflTransGen.single hstep).trans (ih hj'.le)
        · have hs : (Quot.mk MissingPrimalEdge u : GridFace n) = Quot.mk _ v :=
            Quot.sound (Or.inl ⟨h₀,h₁,rfl,he⟩)
          exact hs ▸ ih hj'.le
    exact ⟨Quot.mk _ (c 0 (Nat.zero_le _)),⟨_,Or.inr (Or.inr (Or.inl rfl)),rfl⟩,
      hpath z.val.2 z.property.2⟩

theorem gridFaceComparison_pairing {n : ℕ} (hn : 0 < n) {p a b : ℝ} (hp : 1 < p)
    (ha : 0 < a) (hb : 0 < b) (U V : Vertex n → ℝ) (S T : GridFace n → ℝ)
    (hS : ∀ e ∈ edges n, (dualFaceGraph n).increment S e = signedPower p (U e.2 - U e.1))
    (hT : ∀ e ∈ edges n, (dualFaceGraph n).increment T e = signedPower p (V e.2 - V e.1))
    (c : ℝ) (ξ : GridFace n → ℝ)
    (hTop : ∀ i ≤ 3^n, faceCornerArray ξ i (3^n) = 0)
    (hSides : ∀ j ≤ 3^n, faceCornerArray ξ 0 j = 0 ∧ faceCornerArray ξ (3^n) j = 0) :
    let D := dualFaceGraph n
    let q := p/(p-1)
    let H f := a*S f - b*T f + c
    let G u := a ^ (q-1)*U u - b ^ (q-1)*V u
    let A e := comparisonCoefficient q (a*D.increment S e) (b*D.increment T e)
    (∑ e ∈ D.edges, A e * D.increment H e * D.increment ξ e) =
      -(∑ e ∈ (edges n).filter (fun e ↦ e.2.val.2.val = 0), (G e.2-G e.1) * ξ (rightFace e)) := by
  dsimp only
  rw [← faceGraph_pairing_bottom_boundary hn ξ hTop hSides
    (fun u ↦ a ^ (p/(p-1)-1)*U u - b ^ (p/(p-1)-1)*V u)]
  apply Finset.sum_congr rfl
  intro e he
  have h : (dualFaceGraph n).increment (fun f ↦ a*S f-b*T f+c) e =
      a*(dualFaceGraph n).increment S e-b*(dualFaceGraph n).increment T e := by
    unfold FaceGraph.increment
    ring
  rw [h,hS e he,hT e he,comparisonCoefficient_conjugate hp ha hb]
  change _ * (ξ (leftFace e) - ξ (rightFace e)) = _
  ring

theorem gridFaceComparison_sublevel {n : ℕ} (hn : 0 < n) {p a b : ℝ}
    (hp : 1 < p) (ha : 0 < a) (hb : 0 < b)
    (U V : Vertex n → ℝ) (S T : GridFace n → ℝ)
    (hS : ∀ e ∈ edges n, (dualFaceGraph n).increment S e = signedPower p (U e.2 - U e.1))
    (hT : ∀ e ∈ edges n, (dualFaceGraph n).increment T e = signedPower p (V e.2 - V e.1))
    (c : ℝ) (f : GridFace n) :
    ∃ bdy ∈ boundaryFaces n, (dualFaceGraph n).SublevelReachable (fun f ↦ a*S f - b*T f + c) f bdy := by
  let D := dualFaceGraph n
  let q := p/(p-1)
  let H (f : GridFace n) := a*S f-b*T f+c
  let A (e : Vertex n × Vertex n) := comparisonCoefficient q (a*D.increment S e) (b*D.increment T e)
  have hq : 1 < q := by
    change 1 < p/(p-1)
    rw [lt_div_iff₀ (sub_pos.mpr hp),one_mul]
    linarith
  refine D.exists_sublevelReachable_boundary_of_reaches (boundaryFaces n) H A
    dualFaceGraph_reaches_boundary ?_ ?_ f
  · intro e _ hne
    have hincr : D.increment H e = a*D.increment S e-b*D.increment T e := by
      unfold FaceGraph.increment H
      ring
    have hne' := sub_ne_zero.mpr hne
    change D.increment H e ≠ 0 at hne'
    rw [hincr] at hne'
    dsimp only [A]
    rw [comparisonCoefficient,ite_eq_right (sub_ne_zero.mp hne')]
    exact signedPower_secant_pos hq (sub_ne_zero.mp hne')
  · intro ξ hξ
    have hξ₀ (i j : ℕ) (hi : i ≤ 3^n) (hj : j ≤ 3^n)
        (hb : i = 0 ∨ i = 3^n ∨ j = 0 ∨ j = 3^n) : faceCornerArray ξ i j = 0 := by
      rw [faceCornerArray_at ξ hi hj]
      exact hξ _ ⟨_,hb,rfl⟩
    rw [gridFaceComparison_pairing hn hp ha hb U V S T hS hT c ξ
      (fun i hi ↦ hξ₀ i _ hi le_rfl (Or.inr (Or.inr (Or.inr rfl))))
      (fun j hj ↦ ⟨hξ₀ _ j (Nat.zero_le _) hj (Or.inl rfl),hξ₀ _ j le_rfl hj (Or.inr (Or.inl rfl))⟩)]
    rw [neg_eq_zero]
    apply Finset.sum_eq_zero
    intro e he
    rw [mul_eq_zero]
    right
    exact hξ _ ⟨rightCorner e,Or.inr (Or.inr (Or.inl (Finset.mem_filter.mp he).2)),rfl⟩

theorem gridFaceComparison_superlevel {n : ℕ} (hn : 0 < n) {p a b : ℝ}
    (hp : 1 < p) (ha : 0 < a) (hb : 0 < b)
    (U V : Vertex n → ℝ) (S T : GridFace n → ℝ)
    (hS : ∀ e ∈ edges n, (dualFaceGraph n).increment S e = signedPower p (U e.2 - U e.1))
    (hT : ∀ e ∈ edges n, (dualFaceGraph n).increment T e = signedPower p (V e.2 - V e.1))
    (c : ℝ) (f : GridFace n) :
    ∃ bdy ∈ boundaryFaces n, (dualFaceGraph n).SublevelReachable (fun f ↦ -(a*S f - b*T f + c)) f bdy := by
  rw [show (fun f ↦ -(a*S f - b*T f + c)) = (fun f ↦ b*T f - a*S f + -c) by ext f; ring]
  exact gridFaceComparison_sublevel hn hp hb ha V U T S hT hS (-c) f

end AttainmentCarpet
