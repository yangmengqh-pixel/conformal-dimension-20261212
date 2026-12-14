module

public import AttainmentCarpet.WholeModelColumns
public import AttainmentCarpet.ModelComparisonBounds
public import AttainmentCarpet.CompactFaceCutoff
public import AttainmentCarpet.StreamSublevelLimits
public import AttainmentCarpet.OpenCellConnected

/-!
# Simultaneous comparison of two model profiles

The first pair supplies the whole-network tiling. The second pair
needs its local labels at exactly the same remaining depths.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace AttainmentCarpet

structure ModelComparisonArrays {F : Carpet → ℝ × ℝ}
    (T : ConvergentModelTiling univ F) (p : ℝ) (F' : Carpet → ℝ × ℝ) where
  voltage : ∀ j, Vertex (T.m j) → ℝ
  stream : ∀ j, GridFace (T.m j) → ℝ
  conjugate₁ : ∀ j e, e ∈ edges (T.m j) →
    (dualFaceGraph (T.m j)).increment (T.modelStreamLabel j) e =
      signedPower p (T.modelVoltageLabel j e.2-T.modelVoltageLabel j e.1)
  conjugate₂ : ∀ j e, e ∈ edges (T.m j) →
    (dualFaceGraph (T.m j)).increment (stream j) e = signedPower p (voltage j e.2-voltage j e.1)
  vertex_limit : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ (x : Carpet) (u : Vertex (T.m j)),
    x ∈ gridCellInCarpet u →
    |T.modelVoltageLabel j u-(F x).1| < ε ∧ |voltage j u-(F' x).1| < ε
  face_limit : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ (x : Carpet) (u : Vertex (T.m j)) (f : GridFace (T.m j)),
    x ∈ gridCellInCarpet u → CellTouchesFace u f →
    |T.modelStreamLabel j f-(F x).2| < ε ∧ |stream j f-(F' x).2| < ε
  energy : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop,
    (∑ e ∈ edges (T.m j), |(dualFaceGraph (T.m j)).increment (T.modelStreamLabel j) e|^(p/(p-1))) ≤ C ∧
    (∑ e ∈ edges (T.m j), |(dualFaceGraph (T.m j)).increment (stream j) e|^(p/(p-1))) ≤ C

namespace ModelComparisonArrays

variable {F F' : Carpet → ℝ × ℝ} {T : ConvergentModelTiling univ F} {p : ℝ}
variable (D : ModelComparisonArrays T p F')

@[expose] noncomputable def H (a b c : ℝ) (x : Carpet) : ℝ := a*(F x).2-b*(F' x).2+c

@[expose] noncomputable def G (p a b : ℝ) (x : Carpet) : ℝ :=
  a^(p/(p-1)-1)*(F x).1-b^(p/(p-1)-1)*(F' x).1

@[expose] def faceDifference (a b c : ℝ) (j : ℕ) (f : GridFace (T.m j)) : ℝ :=
  a*T.modelStreamLabel j f-b*D.stream j f+c

@[expose] noncomputable def vertexDifference (a b : ℝ) (j : ℕ) (u : Vertex (T.m j)) : ℝ :=
  a^(p/(p-1)-1)*T.modelVoltageLabel j u-b^(p/(p-1)-1)*D.voltage j u

theorem continuous_H (hF : Continuous F) (hF' : Continuous F') (a b c : ℝ) :
    Continuous (H (F := F) (F' := F') a b c) :=
  ((continuous_const.mul hF.snd).sub (continuous_const.mul hF'.snd)).add continuous_const

theorem continuous_G (hF : Continuous F) (hF' : Continuous F') (p a b : ℝ) :
    Continuous (G (F := F) (F' := F') p a b) :=
  (continuous_const.mul hF.fst).sub (continuous_const.mul hF'.fst)

private theorem abs_linearDifference_lt {a b ε x y : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : |x| < ε/(a+b)) (hy : |y| < ε/(a+b)) : |a*x-b*y| < ε := by
  calc
    _ ≤ |a*x|+|b*y| := abs_sub _ _
    _ = a*|x|+b*|y| := by rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb]
    _ < a*(ε/(a+b))+b*(ε/(a+b)) := add_lt_add (mul_lt_mul_of_pos_left hx ha) (mul_lt_mul_of_pos_left hy hb)
    _ = ε := by rw [← add_mul]; exact mul_div_cancel₀ _ (add_pos ha hb).ne'

theorem faceDifference_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) :
    ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ (x : Carpet) (u : Vertex (T.m j)),
      x ∈ gridCellInCarpet u → ∀ f, CellTouchesFace u f →
      |D.faceDifference a b c j f-H (F := F) (F' := F') a b c x| < ε := by
  intro ε hε
  filter_upwards [D.face_limit (ε/(a+b)) (div_pos hε (add_pos ha hb))] with j hj x u hxu f huf
  have h := hj x u f hxu huf
  convert abs_linearDifference_lt ha hb h.1 h.2 using 2
  simp only [faceDifference,H]
  ring

theorem vertexDifference_limit {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ (x : Carpet) (u : Vertex (T.m j)),
      x ∈ gridCellInCarpet u →
      |D.vertexDifference a b j u-G (F := F) (F' := F') p a b x| < ε := by
  let a' := a^(p/(p-1)-1)
  let b' := b^(p/(p-1)-1)
  have ha' : 0 < a' := Real.rpow_pos_of_pos ha _
  have hb' : 0 < b' := Real.rpow_pos_of_pos hb _
  intro ε hε
  filter_upwards [D.vertex_limit (ε/(a'+b')) (div_pos hε (add_pos ha' hb'))] with j hj x u hxu
  have h := hj x u hxu
  convert abs_linearDifference_lt ha' hb' h.1 h.2 using 2
  simp only [vertexDifference,G,a',b']
  ring

theorem coefficient_energy_bound (hp : 1 < p) (hp₂ : p < 2)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    let q := p/(p-1)
    let A j e := comparisonCoefficient q
      (a*(dualFaceGraph (T.m j)).increment (T.modelStreamLabel j) e)
      (b*(dualFaceGraph (T.m j)).increment (D.stream j) e)
    ∃ B ≥ 0, ∀ᶠ j in atTop, (∑ e ∈ edges (T.m j), A j e^(q/(q-2))) ≤ B := by
  dsimp only
  let q := p/(p-1)
  have hq : 2 < q := by
    change 2 < p/(p-1)
    rw [lt_div_iff₀ (sub_pos.mpr hp)]
    linarith only [hp₂]
  obtain ⟨C,hC,hE⟩ := D.energy
  have hN : 0 ≤ (q-1)^(q/(q-2)) := Real.rpow_nonneg (by linarith only [hq]) _
  refine ⟨(q-1)^(q/(q-2))*(a^q*C+b^q*C),mul_nonneg hN
    (add_nonneg (mul_nonneg (Real.rpow_nonneg ha.le _) hC) (mul_nonneg (Real.rpow_nonneg hb.le _) hC)),?_⟩
  filter_upwards [hE] with j hj
  apply (comparisonCoefficient_rpow_sum_le (edges (T.m j)) _ _ hq).trans
  apply mul_le_mul_of_nonneg_left _ hN
  simp_rw [abs_mul,abs_of_pos ha,abs_of_pos hb,Real.mul_rpow ha.le (abs_nonneg _),Real.mul_rpow hb.le (abs_nonneg _),
    ← Finset.mul_sum]
  exact add_le_add (mul_le_mul_of_nonneg_left hj.1 (Real.rpow_nonneg ha.le _))
    (mul_le_mul_of_nonneg_left hj.2 (Real.rpow_nonneg hb.le _))

theorem faceDifference_add_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ)
    (hH : ∀ x, 0 ≤ H (F := F) (F' := F') a b c x) :
    ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ f, 0 < D.faceDifference a b c j f+ε := by
  intro ε hε
  let o : Carpet := ⟨0,outerPerimeter_subset_carpet ⟨by simp [stage],0,Or.inl rfl⟩⟩
  filter_upwards [D.faceDifference_limit ha hb c ε hε] with j hj f
  obtain ⟨u,hu⟩ := exists_cellTouchesFace f
  have hmem : gridMapOnCarpet u o ∈ gridCellInCarpet u := by
    rw [← range_gridMapOnCarpet]
    exact mem_range_self o
  have h := (abs_lt.mp (hj _ u hmem f hu)).1
  linarith only [h,hH (gridMapOnCarpet u o)]

theorem sublevel (D : ModelComparisonArrays T p F') (hp : 1 < p)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ)
    (hF : Continuous F) (hF' : Continuous F') (x : Carpet) :
    ∃ C : Set Carpet, IsCompact C ∧ IsPreconnected C ∧ x ∈ C ∧
      (C ∩ gridPerimeterInCarpet (cornerVertex 0)).Nonempty ∧
        ∀ y ∈ C, H (F := F) (F' := F') a b c y ≤ H (F := F) (F' := F') a b c x :=
  exists_stream_difference_sublevel_continuum hp ha hb c T.m T.depth_pos T.modelVoltageLabel
    D.voltage T.modelStreamLabel D.stream D.conjugate₁ D.conjugate₂
    (Prod.snd ∘ F) (Prod.snd ∘ F') hF.snd hF'.snd D.face_limit x

theorem superlevel (D : ModelComparisonArrays T p F') (hp : 1 < p)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ)
    (hF : Continuous F) (hF' : Continuous F') (x : Carpet) :
    ∃ C : Set Carpet, IsCompact C ∧ IsPreconnected C ∧ x ∈ C ∧
      (C ∩ gridPerimeterInCarpet (cornerVertex 0)).Nonempty ∧
        ∀ y ∈ C, H (F := F) (F' := F') a b c x ≤ H (F := F) (F' := F') a b c y :=
  exists_stream_difference_superlevel_continuum hp ha hb c T.m T.depth_pos T.modelVoltageLabel
    D.voltage T.modelStreamLabel D.stream D.conjugate₁ D.conjugate₂
    (Prod.snd ∘ F) (Prod.snd ∘ F') hF.snd hF'.snd D.face_limit x

end ModelComparisonArrays

end AttainmentCarpet
