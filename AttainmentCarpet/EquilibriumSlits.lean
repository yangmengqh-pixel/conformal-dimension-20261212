module

public import AttainmentCarpet.EquilibriumChart
public import AttainmentCarpet.SlitChart

/-!
# Vertical slit crossings for the equilibrium chart

The peripheral interval and its unique extrema come from the same
arrays that determine the chart. The continuum estimate gives lightness.
-/

public section

open Set MeasureTheory

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]
local notation "model" => interiorGrandchild interiorModelCell
local notation "inner" => gridCellInCarpet model
local notation "openInner" => gridCellInterior model

theorem equilibriumOnCarpet_light_inner {θ₀ : MetricSpace Carpet} {T : ℝ}
    {Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ} (hθ₀ : IsQuasisymmetricIdentity dCarpet θ₀)
    (hlight : ∀ (E : Set Carpet), E ⊆ inner → IsCompact E → IsPreconnected E →
      diamIn[θ₀] E ≤ T * Metric.diam ((Prod.fst ∘ Φ) '' {x | x.val ∈ E}))
    (E : Set Carpet) (hEI : E ⊆ inner) (hE : IsCompact E) (hpre : IsPreconnected E)
    (hflat : ∃ t : ℝ, ∀ x ∈ E, (equilibriumOnCarpet Φ x).1 = t) : E.Subsingleton := by
  obtain ⟨t,ht⟩ := hflat
  have hVal : (Prod.fst ∘ Φ) '' {x | x.val ∈ E} ⊆ ({t} : Set ℝ) := by
    rintro u ⟨x,hx,rfl⟩
    have h := ht x.val hx
    rw [equilibriumOnCarpet_eq Φ x.val x.property] at h
    exact h
  have hd := hlight _ hEI hE hpre
  rw [Metric.diam_subsingleton (subsingleton_of_subset_singleton hVal),mul_zero] at hd
  have hE' : @IsCompact Carpet topIn[θ₀] E := by rw [hθ₀.topology_eq]; exact hE
  intro x hx y hy
  exact (@dist_eq_zero Carpet θ₀ _ _).mp (le_antisymm
    ((@Metric.dist_le_diam_of_mem Carpet E x y pMetric[θ₀]
      (@IsCompact.isBounded Carpet pMetric[θ₀] E hE') hx hy).trans hd)
    (@dist_nonneg Carpet pMetric[θ₀] _ _))

theorem EquilibriumInteriorArrays.actual_peripheral_slit
    {θ θ₀ : MetricSpace Carpet} {ν : @FiniteMeasure Carpet (borelIn[dCarpet])} {p T : ℝ}
    {Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ}
    (W : @EquilibriumInteriorArrays θ θ₀ (borelIn[dCarpet]) euclideanCarpet_borelSpace ν p Φ) (hp : 1 < p)
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (hθ₀ : IsQuasisymmetricIdentity dCarpet θ₀)
    (hΦ : Continuous Φ)
    (hlight : ∀ (E : Set Carpet), E ⊆ inner → IsCompact E → IsPreconnected E →
      diamIn[θ₀] E ≤ T * Metric.diam ((Prod.fst ∘ Φ) '' {x | x.val ∈ E}))
    {d : ℕ} (a : Vertex d) (ha : (openInner ∩ (MissingBlock.center a.val).perimeter).Nonempty) :
    let P := (MissingBlock.center a.val).perimeter
    let F := equilibriumOnCarpet Φ
    ∃ (l r s : ℝ), P ⊆ openInner ∧ l < r ∧ F '' P = Icc l r ×ˢ {s} ∧
      {x ∈ P | (F x).1 = l}.Subsingleton ∧ {x ∈ P | (F x).1 = r}.Subsingleton := by
  let F := equilibriumOnCarpet Φ
  let B := MissingBlock.center a.val
  let P := B.perimeter
  obtain ⟨x,hx,hxP⟩ := ha
  have hPO : P ⊆ openInner := MissingBlock.center_perimeter_subset_of_meets_interior model a hxP hx
  have hPK : P ⊆ inner := hPO.trans (gridCellInterior_subset _)
  let C : Set inner := {y | y.val ∈ P}
  have hF (y : inner) : F y.val = innerEquilibriumMap Φ y := by
    have hy := gridCellInterior_subset _ (interiorGrandchild_subset_gridCellInterior _ y.property)
    exact (equilibriumOnCarpet_eq Φ y.val hy).trans (innerEquilibriumMap_eq Φ y hy).symm
  obtain ⟨l,r,s,hlr,hImage,hL,hR,_⟩ := W.peripheral_profile hp hθ hθ₀ hΦ hlight B a.property hPK
  have hImage' : F '' P = (innerEquilibriumMap Φ) '' C := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hPK hy⟩,hy,(hF ⟨y,hPK hy⟩).symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.val,hy,hF y⟩
  refine ⟨l,r,s,hPO,hlr,hImage'.trans hImage,?_,?_⟩
  · intro y hy z hz
    have hy' : (Prod.fst ∘ innerEquilibriumMap Φ) ⟨y,hPK hy.1⟩ = l :=
      (congrArg Prod.fst (hF ⟨y,hPK hy.1⟩)).symm.trans hy.2
    have hz' : (Prod.fst ∘ innerEquilibriumMap Φ) ⟨z,hPK hz.1⟩ = l :=
      (congrArg Prod.fst (hF ⟨z,hPK hz.1⟩)).symm.trans hz.2
    exact congrArg Subtype.val (hL ⟨hy.1,hy'⟩ ⟨hz.1,hz'⟩)
  · intro y hy z hz
    have hy' : (Prod.fst ∘ innerEquilibriumMap Φ) ⟨y,hPK hy.1⟩ = r :=
      (congrArg Prod.fst (hF ⟨y,hPK hy.1⟩)).symm.trans hy.2
    have hz' : (Prod.fst ∘ innerEquilibriumMap Φ) ⟨z,hPK hz.1⟩ = r :=
      (congrArg Prod.fst (hF ⟨z,hPK hz.1⟩)).symm.trans hz.2
    exact congrArg Subtype.val (hR ⟨hy.1,hy'⟩ ⟨hz.1,hz'⟩)

theorem EquilibriumInteriorArrays.vertical_segment_meets_actual_slit
    {θ θ₀ : MetricSpace Carpet} {ν : @FiniteMeasure Carpet (borelIn[dCarpet])} {p T : ℝ}
    {Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ}
    (W : @EquilibriumInteriorArrays θ θ₀ (borelIn[dCarpet]) euclideanCarpet_borelSpace ν p Φ) (hp : 1 < p)
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (hθ₀ : IsQuasisymmetricIdentity dCarpet θ₀)
    (hΦ : Continuous Φ)
    (hlight : ∀ (E : Set Carpet), E ⊆ inner → IsCompact E → IsPreconnected E →
      diamIn[θ₀] E ≤ T * Metric.diam ((Prod.fst ∘ Φ) '' {x | x.val ∈ E}))
    (hfib : ∀ x ∈ openInner, ∀ y ∈ inner,
      equilibriumOnCarpet Φ y = equilibriumOnCarpet Φ x → SamePeripheralClass x y)
    {t bot top : ℝ} (hbt : bot < top)
    (hseg : ∀ s ∈ Ioo bot top, (t,s) ∈ (equilibriumOnCarpet Φ) '' openInner) :
    ∃ (d : ℕ) (a : Vertex d) (l r s : ℝ),
      (equilibriumOnCarpet Φ) '' (MissingBlock.center a.val).perimeter = Icc l r ×ˢ {s} ∧
      t ∈ Ioo l r ∧ s ∈ Ioo bot top := by
  have hsub : inner ⊆ gridCellInCarpet interiorModelCell :=
    (interiorGrandchild_subset_gridCellInterior _).trans (gridCellInterior_subset _)
  exact open_vertical_segment_meets_slit (isCompact_gridCellInCarpet _)
    (gridCellInterior_subset _) ((continuousOn_equilibriumOnCarpet Φ hΦ).mono hsub) hfib
    (equilibriumOnCarpet_light_inner hθ₀ hlight)
    (fun d a ha ↦ W.actual_peripheral_slit hp hθ hθ₀ hΦ hlight a ha) hbt hseg

end AttainmentCarpet
