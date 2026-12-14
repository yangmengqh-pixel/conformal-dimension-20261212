module

public import AttainmentCarpet.RestrictedModelSource

/-!
# Rescaling incident labels on selected descendants

The choice of row may depend on the normalization scale at each
descendant. The statements compare the two labels before choosing
the common original row.
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace AttainmentCarpet

namespace ModelTilingSource

variable {p : ℝ} {M : ℕ → ℕ} (W : ModelTilingSource p M)

@[expose] noncomputable def restrictNormalized (σ n m : ℕ → ℕ) (h : ∀ j, n j+m j = M (σ j))
    (a : ∀ j, Vertex (n j)) (v s t : ℕ → ℝ) (ht : ∀ j, 0 < t j) :
    ModelTilingSource p m :=
  W.restrict σ n m h a (fun j ↦ W.centerVoltage (σ j)+W.scale (σ j)*v j)
    (fun j ↦ W.centerStream (σ j)+(W.scale (σ j))^(p-1)*s j)
    (fun j ↦ W.scale (σ j)*t j) (fun j ↦ mul_pos (W.scale_pos _) (ht j))

theorem restrictNormalized_voltageLabel (σ n m : ℕ → ℕ) (h : ∀ j, n j+m j = M (σ j))
    (a : ∀ j, Vertex (n j)) (v s t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (j : ℕ) (u : Vertex (m j)) :
    (W.restrictNormalized σ n m h a v s t ht).voltageLabel j u =
      (W.voltageLabel (σ j) (vertexDepthEquiv (h j) (subcellVertex (a j) u))-v j)/t j := by
  rw [restrictNormalized,restrict_voltageLabel,voltageLabel]
  field_simp [(W.scale_pos (σ j)).ne', (ht j).ne']
  ring

theorem restrictNormalized_streamLabel (σ n m : ℕ → ℕ) (h : ∀ j, n j+m j = M (σ j))
    (a : ∀ j, Vertex (n j)) (v s t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (j : ℕ) (f : GridFace (m j)) :
    (W.restrictNormalized σ n m h a v s t ht).streamLabel j f =
      (W.streamLabel (σ j) (faceDepthEquiv (h j) (subcellFace (a j) f))-s j)/(t j)^(p-1) := by
  rw [restrictNormalized,restrict_streamLabel,streamLabel,Real.mul_rpow (W.scale_pos _).le (ht _).le]
  field_simp [(Real.rpow_pos_of_pos (W.scale_pos (σ j)) (p-1)).ne',
    (Real.rpow_pos_of_pos (ht j) (p-1)).ne']
  ring

private theorem gridCellInCarpet_depth {n m : ℕ} (e : n = m) (u : Vertex n) :
    gridCellInCarpet (vertexDepthEquiv e u) = gridCellInCarpet u := by
  subst m
  rfl

private theorem cellTouchesFace_depth {n m : ℕ} (e : n = m) (u : Vertex n) (f : GridFace n)
    (h : CellTouchesFace u f) : CellTouchesFace (vertexDepthEquiv e u) (faceDepthEquiv e f) := by
  subst m
  exact h

theorem restrictNormalized_incident_error (σ n m : ℕ → ℕ) (h : ∀ j, n j+m j = M (σ j))
    (a : ∀ j, Vertex (n j)) (v s t : ℕ → ℝ) (ht : ∀ j, 0 < t j)
    (F : Carpet → ℝ × ℝ) (j : ℕ) {ε : ℝ}
    (hV : ∀ (y : Carpet) (u : Vertex (M (σ j))), y ∈ gridCellInCarpet (a j) →
      y ∈ gridCellInCarpet u → |W.voltageLabel (σ j) u-(F y).1| < ε*t j)
    (hS : ∀ (y : Carpet) (u : Vertex (M (σ j))) (f : GridFace (M (σ j))), y ∈ gridCellInCarpet (a j) →
      y ∈ gridCellInCarpet u → CellTouchesFace u f → |W.streamLabel (σ j) f-(F y).2| < ε*(t j)^(p-1)) :
    let R := W.restrictNormalized σ n m h a v s t ht
    let Ψ (x : Carpet) := (((F (gridMapOnCarpet (a j) x)).1-v j)/t j,
      ((F (gridMapOnCarpet (a j) x)).2-s j)/(t j)^(p-1))
    (∀ x u, x ∈ gridCellInCarpet u → |R.voltageLabel j u-(Ψ x).1| < ε) ∧
    (∀ x u f, x ∈ gridCellInCarpet u → CellTouchesFace u f → |R.streamLabel j f-(Ψ x).2| < ε) := by
  dsimp only
  have hcell (x : Carpet) : gridMapOnCarpet (a j) x ∈ gridCellInCarpet (a j) := by
    rw [← range_gridMapOnCarpet]
    exact mem_range_self x
  have hsub (x : Carpet) (u : Vertex (m j)) (hx : x ∈ gridCellInCarpet u) :
      gridMapOnCarpet (a j) x ∈ gridCellInCarpet (vertexDepthEquiv (h j) (subcellVertex (a j) u)) := by
    rw [gridCellInCarpet_depth]
    rw [← range_gridMapOnCarpet] at hx ⊢
    obtain ⟨y,rfl⟩ := hx
    exact ⟨y,gridMapOnCarpet_subcellVertex (a j) u y⟩
  have hface (u : Vertex (m j)) (f : GridFace (m j)) (hf : CellTouchesFace u f) :
      CellTouchesFace (vertexDepthEquiv (h j) (subcellVertex (a j) u))
        (faceDepthEquiv (h j) (subcellFace (a j) f)) := by
    exact cellTouchesFace_depth (h j) _ _ (hf.subcell (a j))
  constructor
  · intro x u hx
    rw [restrictNormalized_voltageLabel,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (ht j),
      div_lt_iff₀ (ht j)]
    exact hV _ _ (hcell x) (hsub x u hx)
  · intro x u f hx hf
    have ht' := Real.rpow_pos_of_pos (ht j) (p-1)
    rw [restrictNormalized_streamLabel,← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos ht',div_lt_iff₀ ht']
    exact hS _ _ _ (hcell x) (hsub x u hx) (hface u f hf)

end ModelTilingSource

namespace EquilibriumInteriorArrays

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]

local instance restrictedProfileLabelsMeasurableSpace : MeasurableSpace Carpet := borelIn[dCarpet]
local instance restrictedProfileLabelsBorelSpace : BorelSpace Carpet := euclideanCarpet_borelSpace

theorem modelTilingSource_incident_on_interior {θ θ₀ : MetricSpace Carpet}
    {ν : @FiniteMeasure Carpet (borelIn[dCarpet])} {p : ℝ}
    {Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ}
    (W : @EquilibriumInteriorArrays θ θ₀ (borelIn[dCarpet]) euclideanCarpet_borelSpace ν p Φ)
    (hp : 1 < p) (hθ : IsQuasisymmetricIdentity dCarpet θ) :
    let R := W.toModelTilingSource hp hθ
    ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ (x : gridCellInCarpet interiorModelCell) (u : Vertex (W.m j)),
      x.val ∈ gridCellInCarpet u → |R.voltageLabel j u-(Φ x).1| < ε ∧
      ∀ f, CellTouchesFace u f → |R.streamLabel j f-(Φ x).2| < ε := by
  dsimp only
  intro ε hε
  let R := W.toModelTilingSource hp hθ
  filter_upwards [W.incidentConvergence ε hε] with j hj x u hxu
  have hv := hj x u hxu (i := 0) (a := 0) (by decide) (by decide)
  dsimp only at hv
  rw [Prod.dist_eq,max_lt_iff] at hv
  refine ⟨?_,?_⟩
  · rw [abs_sub_comm]
    exact hv.1
  · rintro f ⟨z,hz,rfl⟩
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hz
    let i := z.val.1-u.val.1.val
    let l := z.val.2-u.val.2.val
    have hzi : u.val.1.val+i = z.val.1 := Nat.add_sub_of_le h₀
    have hzl : u.val.2.val+l = z.val.2 := Nat.add_sub_of_le h₂
    have hi : i ≤ 1 := by omega
    have hl : l ≤ 1 := by omega
    have hs := hj x u hxu hi hl
    dsimp only at hs
    rw [Prod.dist_eq,max_lt_iff] at hs
    rw [abs_sub_comm]
    change |(Φ x).2-
      (W.S j (3^(W.m j)*gridIndex (W.A j) 0+z.val.1) (3^(W.m j)*gridIndex (W.A j) 1+z.val.2)-W.streamCenter j)/
      (diamIn[θ] (gridCellInCarpet (W.A j)))^(p-1)| < ε
    simpa only [Real.dist_eq,incidentValue,show gridIndex u 0+i = z.val.1 from hzi,
      show gridIndex u 1+l = z.val.2 from hzl] using hs.2

end EquilibriumInteriorArrays

end AttainmentCarpet

end
