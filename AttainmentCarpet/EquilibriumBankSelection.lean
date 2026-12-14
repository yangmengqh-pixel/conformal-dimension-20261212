module

public import AttainmentCarpet.EquilibriumSlits
public import AttainmentCarpet.TopBankProfile

/-!
# Bank cells selected in the equilibrium chart

The peripheral profile, chart, regular mass and quantitative distance
estimate are all taken from the same equilibrium profile.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "infDistIn[" θ "]" => @Metric.infDist Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]
local notation "A" => interiorGrandchild interiorModelCell
local notation "inner" => gridCellInCarpet A
local notation "B" => MissingBlock.center (Subtype.val A)

theorem EquilibriumInteriorArrays.exists_equilibrium_bank_cells
    {θ θ₀ : MetricSpace Carpet} {ν : @FiniteMeasure Carpet (borelIn[dCarpet])} {p c L D T : ℝ}
    {Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ}
    (W : @EquilibriumInteriorArrays θ θ₀ (borelIn[dCarpet]) euclideanCarpet_borelSpace ν p Φ)
    (hp : 1 < p) (hθ : IsQuasisymmetricIdentity dCarpet θ) (hθ₀ : IsQuasisymmetricIdentity dCarpet θ₀)
    (hΦ : Continuous Φ) (hc : 0 < c) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hHolder : ∀ x y, |(Φ y).1-(Φ x).1| ≤ L * distIn[θ₀] x.val y.val ∧
      |(Φ y).2-(Φ x).2| ≤ D * distIn[θ₀] x.val y.val ^ (p-1))
    (hlight : ∀ (E : Set Carpet), E ⊆ inner → IsCompact E → IsPreconnected E →
      diamIn[θ₀] E ≤ T * Metric.diam ((Prod.fst ∘ Φ) '' {x | x.val ∈ E})) :
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    (∀ x r, 0 < r → r ≤ 1 → ENNReal.ofReal (c*r^p) ≤ (ν : Measure Carpet) (ballIn[θ₀] x r)) →
    (∀ (E : Set Carpet), IsCompact E → (hE : E ⊆ gridCellInterior interiorModelCell) →
      ∀ a b d e : ℝ, (∀ x (hx : x ∈ E), Φ ⟨x,gridCellInterior_subset _ (hE hx)⟩ ∈ Icc a b ×ˢ Icc d e) →
      (ν : Measure Carpet) E ≤ volume (Icc a b ×ˢ Icc d e)) →
    let F := equilibriumOnCarpet Φ
    ∃ (s : ℝ) (n : ℕ) (hn : 5 ≤ n) (u v : Vertex n) (C σ : ℝ),
      0 < C ∧ (σ = 1 ∨ σ = -1) ∧ (B).TopBankCell hn u ∧ (B).TopBankCell hn v ∧
      gridIndex v 0 = gridIndex u 0+1 ∧ gridIndex v 1 = gridIndex u 1 ∧
      gridCellInCarpet u ∪ gridCellInCarpet v ⊆ gridCellInterior A ∧
      (∀ x ∈ (B).perimeter, (F x).2 = s) ∧
      (∀ x ∈ gridCellInCarpet u ∪ gridCellInCarpet v,
        infDistIn[θ₀] x (B).perimeter ≤ C*|(F x).2-s|^(p-1)⁻¹) ∧
      (∀ x ∈ (gridCellInCarpet u ∪ gridCellInCarpet v) \ (B).perimeter, 0 < σ*((F x).2-s)) ∧
      let f (a : Vertex n) (t : UnitInterval) := (F (gridMapOnCarpet a (modelBottom t))).1
      (StrictMono (f u) ∧ StrictMono (f v)) ∨ (StrictAnti (f u) ∧ StrictAnti (f v)) := by
  let : MeasurableSpace Carpet := borelIn[dCarpet]
  intro hreg harea F
  let U := gridCellInterior interiorModelCell
  have hAU : inner ⊆ U := interiorGrandchild_subset_gridCellInterior _
  have hPU := MissingBlock.center_perimeter_subset_parent_interior A
  have hPK : (B).perimeter ⊆ inner := hPU.trans (gridCellInterior_subset A)
  let P : Set inner := {y | y.val ∈ (B).perimeter}
  have hF (y : inner) : F y.val = innerEquilibriumMap Φ y := by
    have hy := gridCellInterior_subset _ (hAU y.property)
    exact (equilibriumOnCarpet_eq Φ y.val hy).trans (innerEquilibriumMap_eq Φ y hy).symm
  obtain ⟨l,r,s,hlr,hImage,hMin,hMax,hThree⟩ :=
    W.peripheral_profile hp hθ hθ₀ hΦ hlight B (A).property hPK
  have hImage' : F '' (B).perimeter = Icc l r ×ˢ {s} := by
    rw [← hImage]
    ext z
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨⟨x,hPK hx⟩,hx,(hF ⟨x,hPK hx⟩).symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.val,hy,hF y⟩
  have lift_injective (t : ℝ) (ht : {x ∈ P | (innerEquilibriumMap Φ x).1 = t}.Subsingleton) :
      {x ∈ (B).perimeter | (F x).1 = t}.Subsingleton := by
    intro x hx y hy
    exact congrArg Subtype.val (ht
      (show (⟨x,hPK hx.1⟩ : inner) ∈ {x ∈ P | (innerEquilibriumMap Φ x).1 = t} from
        ⟨hx.1,(congrArg Prod.fst (hF ⟨x,hPK hx.1⟩)).symm.trans hx.2⟩)
      (show (⟨y,hPK hy.1⟩ : inner) ∈ {x ∈ P | (innerEquilibriumMap Φ x).1 = t} from
        ⟨hy.1,(congrArg Prod.fst (hF ⟨y,hPK hy.1⟩)).symm.trans hy.2⟩))
  have hThree' (x : Carpet) (hx : x ∈ (B).perimeter) (y : Carpet) (hy : y ∈ (B).perimeter)
      (z : Carpet) (hz : z ∈ (B).perimeter) (hxy : (F x).1 = (F y).1) (hxz : (F x).1 = (F z).1) :
      x = y ∨ x = z ∨ y = z := by
    have h := hThree ⟨x,hPK hx⟩ hx ⟨y,hPK hy⟩ hy ⟨z,hPK hz⟩ hz
    simp only [Function.comp_apply,← hF] at h
    rcases h hxy hxz with he | he | he
    · exact Or.inl (congrArg Subtype.val he)
    · exact Or.inr (Or.inl (congrArg Subtype.val he))
    · exact Or.inr (Or.inr (congrArg Subtype.val he))
  obtain ⟨_,hΩ,hfib,_⟩ := W.exists_inner_model_chart hp hθ hθ₀ hΦ hc hL hD hHolder hreg harea
  have hF' : ContinuousOn F U := (continuousOn_equilibriumOnCarpet Φ hΦ).mono (gridCellInterior_subset _)
  have hHold (x : Carpet) (hx : x ∈ U) (y : Carpet) (hy : y ∈ U) :
      |(F y).1-(F x).1| ≤ L*distIn[θ₀] y x ∧ |(F y).2-(F x).2| ≤ D*distIn[θ₀] y x^(p-1) := by
    dsimp only [F]
    rw [equilibriumOnCarpet_eq Φ x (gridCellInterior_subset _ hx),equilibriumOnCarpet_eq Φ y (gridCellInterior_subset _ hy),
      @dist_comm Carpet pMetric[θ₀] y x]
    exact hHolder _ _
  obtain ⟨n,hn,u,v,C,σ,hC,hσ,hu,hv,hx,hy,hsub,hNear,hSign,hmono⟩ :=
    exists_top_bank_profile_cells hθ₀ hp hc hL hD A U (isOpen_gridCellInterior _) hAU F hF'
      hHold hΩ hfib hlr hImage' (lift_injective _ hMin) (lift_injective _ hMax) hThree'
      (ν : Measure Carpet) hreg (fun E hE hEU a b d e h ↦ harea E hE hEU a b d e (fun x hx ↦ by
        rw [← equilibriumOnCarpet_eq Φ x (gridCellInterior_subset _ (hEU hx))]
        exact h x hx))
  exact ⟨s,n,hn,u,v,C,σ,hC,hσ,hu,hv,hx,hy,hsub,fun x hx ↦
    (show F x ∈ Icc l r ×ˢ {s} from hImage' ▸ mem_image_of_mem F hx).2,hNear,hSign,hmono⟩

end AttainmentCarpet
