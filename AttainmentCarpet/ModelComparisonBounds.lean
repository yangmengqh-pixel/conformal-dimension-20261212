module

public import AttainmentCarpet.ModelColumnTypes
public import AttainmentCarpet.GridColumnBound
public import AttainmentCarpet.GridEqualityBound

/-!
# Uniform column bounds from common-depth finite comparisons

An eventual energy bound and a bound for the cutoff give an integrated
column estimate. The bottom pairing may tend to zero on a different
tail for each regularization.
-/

public section

open Set Filter MeasureTheory
open scoped BigOperators ENNReal

namespace AttainmentCarpet

namespace ConvergentModelTiling

variable {K : Set Carpet} {F : Carpet → ℝ × ℝ}

@[expose] def modelVoltageLabel (T : ConvergentModelTiling K F) (j : ℕ) (u : Vertex (T.m j)) : ℝ :=
  T.voltage j (subcellVertex (T.cell j) u)

@[expose] def modelStreamLabel (T : ConvergentModelTiling K F) (j : ℕ) (f : GridFace (T.m j)) : ℝ :=
  T.stream j (subcellFace (T.cell j) f)

theorem liminf_modelColumnEnergy_bound
    (T : ConvergentModelTiling K F) {p a b : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    (ha : 0 < a) (hb : 0 < b) (c : ℝ)
    (V : ∀ j, Vertex (T.m j) → ℝ) (W : ∀ j, GridFace (T.m j) → ℝ)
    (hS : ∀ j e, e ∈ edges (T.m j) →
      (dualFaceGraph (T.m j)).increment (T.modelStreamLabel j) e =
        signedPower p (T.modelVoltageLabel j e.2-T.modelVoltageLabel j e.1))
    (hW : ∀ j e, e ∈ edges (T.m j) →
      (dualFaceGraph (T.m j)).increment (W j) e = signedPower p (V j e.2-V j e.1))
    (χ : ∀ j, GridFace (T.m j) → ℝ) {B C : ℝ} (hB : 0 ≤ B) :
    let q := p/(p-1)
    let D j := dualFaceGraph (T.m j)
    let H j f := a*T.modelStreamLabel j f-b*W j f+c
    let G j u := a^(q-1)*T.modelVoltageLabel j u-b^(q-1)*V j u
    let A j e := comparisonCoefficient q (a*(D j).increment (T.modelStreamLabel j) e) (b*(D j).increment (W j) e)
    let P j := (edges (T.m j)).filter (fun e ↦ χ j (leftFace e) = 1 ∧ χ j (rightFace e) = 1)
    (∀ᶠ j in atTop, (∑ e ∈ edges (T.m j), A j e^(q/(q-2))) ≤ B ∧
      (∑ e ∈ edges (T.m j), |(D j).increment (χ j) e|^q) ≤ C ∧
      (∀ i ≤ 3^(T.m j), faceCornerArray (χ j) i (3^(T.m j)) = 0) ∧
      (∀ i ≤ 3^(T.m j), faceCornerArray (χ j) 0 i = 0 ∧ faceCornerArray (χ j) (3^(T.m j)) i = 0)) →
    (∀ ε > (0:ℝ), ∀ᶠ j in atTop, (∀ f, 0 < H j f+ε) ∧
      |∑ e ∈ (edges (T.m j)).filter (fun e ↦ e.2.val.2.val = 0),
        (G j e.2-G j e.1)*((χ j (rightFace e))^2/(H j (rightFace e)+ε))| ≤ 1) →
    ∀ ε > (0:ℝ), liminf (fun j ↦ ∫⁻ t, T.modelColumnEnergy P H ε j t) atTop ≤
      ENNReal.ofReal ((2/a^(q-2))*(B^(1/(q/(q-2)))*C^(1/(q/2))+1)) := by
  dsimp only
  intro hcut hpos ε hε
  let q := p/(p-1)
  have hq : 2 < q := by
    change 2 < p/(p-1)
    rw [lt_div_iff₀ (sub_pos.mpr hp)]
    linarith only [hp₂]
  have hq₀ : 0 < q := by linarith only [hq]
  have hqw : 0 ≤ 1/(q/(q-2)) := by positivity
  have hqχ : 0 ≤ 1/(q/2) := by positivity
  apply liminf_le_of_frequently_le'
  apply Eventually.frequently
  filter_upwards [hcut,hpos ε hε] with j hj hεj
  obtain ⟨hjA,hjχ,htop,hside⟩ := hj
  obtain ⟨hpos',hboundary⟩ := hεj
  have h := grid_columnEnergy_bound (T.depth_pos j) hp hp₂ ha hb
    (T.modelVoltageLabel j) (V j) (T.modelStreamLabel j) (W j)
    (hS j) (hW j) c ε (χ j) hpos' htop hside
  refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left ?_
    (div_nonneg zero_le_two (Real.rpow_nonneg ha.le _))))
  dsimp only
  refine add_le_add ?_ hboundary
  let A (e : Vertex (T.m j) × Vertex (T.m j)) := comparisonCoefficient q
    (a*(dualFaceGraph (T.m j)).increment (T.modelStreamLabel j) e)
    (b*(dualFaceGraph (T.m j)).increment (W j) e)
  have hA (e : Vertex (T.m j) × Vertex (T.m j)) : 0 ≤ A e := comparisonCoefficient_nonneg hq _ _
  exact mul_le_mul
    (Real.rpow_le_rpow (Finset.sum_nonneg fun e _ ↦ Real.rpow_nonneg (hA e) _) hjA hqw)
    (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hjχ hqχ)
    (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _)
    (Real.rpow_nonneg hB _)

end ConvergentModelTiling

end AttainmentCarpet
