module

public import AttainmentCarpet.ComparisonEnergy
public import AttainmentCarpet.ColumnEnergy
public import AttainmentCarpet.BottomTracePairing

/-!
# A finite logarithmic bound for the comparison of two streams

The cutoff enters the Green identity through its square. The same
plateau selects the edge terms in the integrated vertical energy.
-/

public section

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace AttainmentCarpet

theorem grid_columnEnergy_bound {n : ℕ} (hn : 0 < n) {p a b : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    (ha : 0 < a) (hb : 0 < b) (U V : Vertex n → ℝ) (S T : GridFace n → ℝ)
    (hS : ∀ e ∈ edges n, (dualFaceGraph n).increment S e = signedPower p (U e.2-U e.1))
    (hT : ∀ e ∈ edges n, (dualFaceGraph n).increment T e = signedPower p (V e.2-V e.1))
    (c ε : ℝ) (χ : GridFace n → ℝ)
    (hPos : ∀ f, 0 < a*S f-b*T f+c+ε)
    (hTop : ∀ i ≤ 3^n, faceCornerArray χ i (3^n) = 0)
    (hSides : ∀ j ≤ 3^n, faceCornerArray χ 0 j = 0 ∧ faceCornerArray χ (3^n) j = 0) :
    let D := dualFaceGraph n
    let q := p/(p-1)
    let P := (edges n).filter (fun e ↦ χ (leftFace e) = 1 ∧ χ (rightFace e) = 1)
    let H f := a*S f-b*T f+c+ε
    let G u := a^(q-1)*U u-b^(q-1)*V u
    let A e := comparisonCoefficient q (a*D.increment S e) (b*D.increment T e)
    let W := (∑ e ∈ edges n, A e^(q/(q-2)))^(1/(q/(q-2))) *
      (∑ e ∈ edges n, |D.increment χ e|^q)^(1/(q/2))
    let B := ∑ e ∈ (edges n).filter (fun e ↦ e.2.val.2.val = 0),
      (G e.2-G e.1)*((χ (rightFace e))^2/H (rightFace e))
    (∫⁻ t, columnEnergy P (fun e ↦ U e.1) (fun e ↦ U e.2)
      (H ∘ leftFace) (H ∘ rightFace) (D.increment S) t) ≤
      ENNReal.ofReal ((2/a^(q-2))*(W+|B|)) := by
  classical
  dsimp only
  let D := dualFaceGraph n
  let q := p/(p-1)
  let H (f : GridFace n) := a*S f-b*T f+(c+ε)
  let G (u : Vertex n) := a^(q-1)*U u-b^(q-1)*V u
  let A (e : Vertex n × Vertex n) := comparisonCoefficient q (a*D.increment S e) (b*D.increment T e)
  let X (e : Vertex n × Vertex n) := H (leftFace e)
  let Y (e : Vertex n × Vertex n) := H (rightFace e)
  let r (e : Vertex n × Vertex n) := χ (leftFace e)
  let s (e : Vertex n × Vertex n) := χ (rightFace e)
  let P := (edges n).filter (fun e ↦ r e = 1 ∧ s e = 1)
  let ξ (f : GridFace n) := χ f ^ 2/H f
  let B := ∑ e ∈ (edges n).filter (fun e ↦ e.2.val.2.val = 0), (G e.2-G e.1)*ξ (rightFace e)
  have hq : 2 < q := by
    change 2 < p/(p-1)
    rw [lt_div_iff₀ (sub_pos.mpr hp)]
    linarith only [hp₂]
  have hH (f : GridFace n) : H f = a*S f-b*T f+c+ε := by dsimp [H]; ring
  have hX (e : Vertex n × Vertex n) : 0 < X e := by
    change 0 < H (leftFace e)
    rw [hH]
    exact hPos _
  have hY (e : Vertex n × Vertex n) : 0 < Y e := by
    change 0 < H (rightFace e)
    rw [hH]
    exact hPos _
  have hzero (i j : ℕ) (hi : i ≤ 3^n) (hj : j ≤ 3^n) (h : faceCornerArray χ i j = 0) :
      faceCornerArray ξ i j = 0 := by
    rw [faceCornerArray_at χ hi hj] at h
    rw [faceCornerArray_at ξ hi hj]
    change χ _ ^ 2 / H _ = 0
    rw [h,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div]
  have hgreen := gridFaceComparison_pairing hn hp ha hb U V S T hS hT (c+ε) ξ
    (fun i hi ↦ hzero _ _ hi le_rfl (hTop i hi))
    (fun j hj ↦ ⟨hzero _ _ (Nat.zero_le _) hj (hSides j hj).1,
      hzero _ _ le_rfl hj (hSides j hj).2⟩)
  have hgreen' :
      ∑ e ∈ edges n, A e*((X e-Y e)*((r e)^2/X e-(s e)^2/Y e)) = -B := by
    rw [← hgreen]
    apply Finset.sum_congr rfl
    intro e _
    change A e*((X e-Y e)*((r e)^2/X e-(s e)^2/Y e)) =
      A e*(X e-Y e)*((r e)^2/X e-(s e)^2/Y e)
    ring
  have hP := plateau_energy_le (edges n) A X Y r s
    (fun e _ ↦ comparisonCoefficient_nonneg hq _ _) (fun e _ ↦ hX e) (fun e _ ↦ hY e)
  rw [hgreen',sub_neg_eq_add] at hP
  have hbound := cutoff_weighted_quadratic_le (edges n) A (D.increment χ) hq
    (fun e _ ↦ comparisonCoefficient_nonneg hq _ _)
  have hE := lintegral_columnEnergy_le P (fun e ↦ U e.1) (fun e ↦ U e.2) X Y (D.increment S)
    (fun e ↦ b*D.increment T e) hq ha (fun e _ ↦ hX e) (fun e _ ↦ hY e) (by
      intro e he
      rw [hS e (Finset.mem_filter.mp he).1,signedPower_conjugate hp])
  have heq : H = (fun f ↦ a*S f-b*T f+c+ε) := funext hH
  rw [← heq]
  refine hE.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
    (div_nonneg zero_le_two (Real.rpow_nonneg ha.le _))))
  exact hP.trans (add_le_add hbound (by simpa only [B,ξ,hH] using le_abs_self B))

end AttainmentCarpet
