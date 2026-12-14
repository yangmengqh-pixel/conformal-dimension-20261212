module

public import AttainmentCarpet.GridColumnBound

/-!
# Local voltage energy when two streams coincide

The cutoff-weighted equality test turns uniform smallness of the
stream difference into a bound for voltage increments on the plateau.
-/

public section

open scoped BigOperators

namespace AttainmentCarpet

theorem grid_voltageEnergy_le_of_stream_difference_bound {n : ℕ} (hn : 0 < n) {p a b : ℝ}
    (hp : 1 < p) (hp₂ : p < 2) (ha : 0 < a) (hb : 0 < b)
    (U V : Vertex n → ℝ) (S T : GridFace n → ℝ)
    (hS : ∀ e ∈ edges n, (dualFaceGraph n).increment S e = signedPower p (U e.2-U e.1))
    (hT : ∀ e ∈ edges n, (dualFaceGraph n).increment T e = signedPower p (V e.2-V e.1))
    (c : ℝ) (χ : GridFace n → ℝ) (hχ : ∀ f ∈ boundaryFaces n, χ f = 0)
    {M : ℝ} (hM : 0 ≤ M) (hH : ∀ f, |a*S f-b*T f+c| ≤ M) :
    let D := dualFaceGraph n
    let q := p/(p-1)
    let P := (edges n).filter (fun e ↦ χ (leftFace e) = 1 ∧ χ (rightFace e) = 1)
    let G u := a^(q-1)*U u-b^(q-1)*V u
    let A e := comparisonCoefficient q (a*D.increment S e) (b*D.increment T e)
    let C := ∑ e ∈ edges n, A e^(q/(q-2))
    let W := C^(1/(q/(q-2))) * (∑ e ∈ edges n, |D.increment χ e|^q)^(1/(q/2))
    (∑ e ∈ P, |G e.2-G e.1|^p) ≤ (M^2*W)^(p/2) * C^(1-p/2) := by
  classical
  dsimp only
  let D := dualFaceGraph n
  let q := p/(p-1)
  let H (f : GridFace n) := a*S f-b*T f+c
  let G (u : Vertex n) := a^(q-1)*U u-b^(q-1)*V u
  let A (e : Vertex n × Vertex n) := comparisonCoefficient q (a*D.increment S e) (b*D.increment T e)
  let X (e : Vertex n × Vertex n) := H (leftFace e)
  let Y (e : Vertex n × Vertex n) := H (rightFace e)
  let r (e : Vertex n × Vertex n) := χ (leftFace e)
  let s (e : Vertex n × Vertex n) := χ (rightFace e)
  let P := (edges n).filter (fun e ↦ r e = 1 ∧ s e = 1)
  let ξ (f : GridFace n) := χ f ^ 2*H f
  have hq : 2 < q := by
    change 2 < p/(p-1)
    rw [lt_div_iff₀ (sub_pos.mpr hp)]
    linarith only [hp₂]
  have hA (e : Vertex n × Vertex n) : 0 ≤ A e := comparisonCoefficient_nonneg hq _ _
  have hξ (f : GridFace n) (hf : f ∈ boundaryFaces n) : ξ f = 0 := by
    simp only [ξ,hχ f hf,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul]
  have hb₀ (i j : ℕ) (hi : i ≤ 3^n) (hj : j ≤ 3^n)
      (h : i = 0 ∨ i = 3^n ∨ j = 0 ∨ j = 3^n) : faceCornerArray ξ i j = 0 := by
    rw [faceCornerArray_at ξ hi hj]
    exact hξ _ ⟨_,h,rfl⟩
  have hgreen := gridFaceComparison_pairing hn hp ha hb U V S T hS hT c ξ
    (fun i hi ↦ hb₀ _ _ hi le_rfl (Or.inr (Or.inr (Or.inr rfl))))
    (fun j hj ↦ ⟨hb₀ _ _ (Nat.zero_le _) hj (Or.inl rfl),hb₀ _ _ le_rfl hj (Or.inr (Or.inl rfl))⟩)
  have hgreen' :
      ∑ e ∈ edges n, A e*((X e-Y e)*((r e)^2*X e-(s e)^2*Y e)) = 0 := by
    have hZ : (∑ e ∈ (edges n).filter (fun e ↦ e.2.val.2.val = 0),
        (G e.2-G e.1)*ξ (rightFace e)) = 0 := by
      apply Finset.sum_eq_zero
      intro e he
      rw [hξ (rightFace e) ⟨rightCorner e,Or.inr (Or.inr (Or.inl (Finset.mem_filter.mp he).2)),rfl⟩,mul_zero]
    change (∑ e ∈ edges n, A e*(X e-Y e)*((r e)^2*X e-(s e)^2*Y e)) = -_ at hgreen
    rw [hZ,neg_zero] at hgreen
    simp_rw [mul_assoc] at hgreen
    exact hgreen
  have hplateau := equality_test_plateau_energy_le (edges n) A X Y r s hM
    (fun e _ ↦ hA e) (fun e _ ↦ hH _) (fun e _ ↦ hH _) hgreen'
  have hW := cutoff_weighted_quadratic_le (edges n) A (D.increment χ) hq (fun e _ ↦ hA e)
  have hvoltage (e : Vertex n × Vertex n) (he : e ∈ edges n) : G e.2-G e.1 = A e*(X e-Y e) := by
    have hdiff : X e-Y e = a*D.increment S e-b*D.increment T e := by
      change (a*S (leftFace e)-b*T (leftFace e)+c)-(a*S (rightFace e)-b*T (rightFace e)+c) =
        a*(S (leftFace e)-S (rightFace e))-b*(T (leftFace e)-T (rightFace e))
      ring
    rw [hdiff]
    dsimp only [A]
    rw [hS e he,hT e he,comparisonCoefficient_conjugate hp ha hb]
    dsimp only [G,q]
    ring
  have hExp : p/(2-p) = q/(q-2) := by
    have hq₀ : q-2 ≠ 0 := (sub_pos.mpr hq).ne'
    apply (div_eq_div_iff (sub_pos.mpr hp₂).ne' hq₀).mpr
    dsimp only [q]
    field_simp [(sub_pos.mpr hp).ne']
    ring
  calc
    _ = ∑ e ∈ P, |A e*(X e-Y e)|^p :=
      Finset.sum_congr rfl fun e he ↦ by rw [hvoltage e (Finset.mem_filter.mp he).1]
    _ ≤ _ := comparison_voltageEnergy_le P A (fun e ↦ X e-Y e) (zero_lt_one.trans hp) hp₂ (fun e _ ↦ hA e)
    _ ≤ _ := by
      rw [hExp]
      refine mul_le_mul ?_ ?_ (Real.rpow_nonneg (Finset.sum_nonneg fun e _ ↦
        Real.rpow_nonneg (hA e) _) _) (Real.rpow_nonneg ?_ _)
      · exact Real.rpow_le_rpow (Finset.sum_nonneg fun e _ ↦ mul_nonneg (hA e) (sq_nonneg _))
          (hplateau.trans (mul_le_mul_of_nonneg_left hW (sq_nonneg M))) (by positivity)
      · exact Real.rpow_le_rpow (Finset.sum_nonneg fun e _ ↦ Real.rpow_nonneg (hA e) _)
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun e _ _ ↦ Real.rpow_nonneg (hA e) _)) (by linarith only [hp₂])
      · exact mul_nonneg (sq_nonneg M) (mul_nonneg
          (Real.rpow_nonneg (Finset.sum_nonneg fun e _ ↦ Real.rpow_nonneg (hA e) _) _)
          (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _))

end AttainmentCarpet
