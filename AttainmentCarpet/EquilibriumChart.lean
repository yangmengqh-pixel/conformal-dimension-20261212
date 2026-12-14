module

public import AttainmentCarpet.EquilibriumTiling
public import AttainmentCarpet.EquilibriumFibres
public import AttainmentCarpet.LocalModelChart

/-!
# The chart of the actual interior equilibrium limit

The regular measure and area bounds make compact-region fibres finite.
This instance of the localization theorem retains the same whole
tilings for every compact target set.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])

theorem EquilibriumInteriorArrays.exists_inner_model_chart
    {θ θ₀ : MetricSpace Carpet} {ν : @FiniteMeasure Carpet (borelIn[dCarpet])} {p c L D : ℝ}
    {Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ}
    (W : @EquilibriumInteriorArrays θ θ₀ (borelIn[dCarpet]) euclideanCarpet_borelSpace ν p Φ)
    (hp : 1 < p) (hθ : IsQuasisymmetricIdentity dCarpet θ) (hθ₀ : IsQuasisymmetricIdentity dCarpet θ₀)
    (hΦ : Continuous Φ) (hc : 0 < c) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hHolder : ∀ x y, |(Φ y).1-(Φ x).1| ≤ L * distIn[θ₀] x.val y.val ∧
      |(Φ y).2-(Φ x).2| ≤ D * distIn[θ₀] x.val y.val ^ (p-1)) :
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    (∀ x r, 0 < r → r ≤ 1 → ENNReal.ofReal (c*r^p) ≤ (ν : Measure Carpet) (ballIn[θ₀] x r)) →
    (∀ (C : Set Carpet), IsCompact C → (hC : C ⊆ gridCellInterior interiorModelCell) →
      ∀ a b d e : ℝ, (∀ x (hx : x ∈ C), Φ ⟨x,gridCellInterior_subset _ (hC hx)⟩ ∈ Icc a b ×ˢ Icc d e) →
        (ν : Measure Carpet) C ≤ volume (Icc a b ×ˢ Icc d e)) →
    let A := interiorGrandchild interiorModelCell
    let F := equilibriumOnCarpet Φ
    let O := gridCellInterior A
    let Ω := F '' O
    ∃ T : ConvergentModelTiling (gridCellInCarpet interiorModelCell) F,
      IsOpen Ω ∧
      (∀ x ∈ O, ∀ y ∈ gridCellInCarpet A, F y = F x → y ∈ O ∧ SamePeripheralClass x y) ∧
      ∀ (B : Set (ℝ × ℝ)), IsCompact B → B ⊆ Ω → ∀ N : Set Carpet, IsOpen N →
        (∀ x ∈ gridCellInCarpet A, F x ∈ B → x ∈ N) →
        ∀ᶠ j in atTop, B ⊆ Ioo (T.lo j).1 (T.hi j).1 ×ˢ Ioo (T.lo j).2 (T.hi j).2 ∧
          ∀ e : ↥(edges (T.k j+T.m j)), (T.tile j e ∩ B).Nonempty → T.InModelNeighborhood N j e := by
  let : MeasurableSpace Carpet := borelIn[dCarpet]
  intro hν harea
  let A := interiorGrandchild interiorModelCell
  let F := equilibriumOnCarpet Φ
  let U := gridCellInterior interiorModelCell
  have hU : IsOpen U := isOpen_gridCellInterior _
  have hUK : U ⊆ gridCellInCarpet interiorModelCell := gridCellInterior_subset _
  have hAU : gridCellInCarpet A ⊆ U := interiorGrandchild_subset_gridCellInterior _
  have hF : ContinuousOn F (gridCellInCarpet interiorModelCell) := continuousOn_equilibriumOnCarpet Φ hΦ
  have hfinite (z : ℝ × ℝ) : {y | y ∈ gridCellInCarpet A ∧ F y = z}.Finite := by
    have h := finite_fibre_in_compact_model_region hθ₀ hp hc hL hD interiorModelCell Φ hHolder ν hν harea
      (gridCellInCarpet A) (isCompact_gridCellInCarpet A) hAU z
    refine (h.image Subtype.val).subset fun y hy ↦ ?_
    have hyK := hUK (hAU hy.1)
    exact ⟨⟨y,hyK⟩,⟨hy.1,(equilibriumOnCarpet_eq Φ y hyK).symm.trans hy.2⟩,rfl⟩
  obtain ⟨T⟩ := W.exists_convergent_model_tiling hp hθ
  refine ⟨T,T.isOpen_model_image hF A hU hUK hAU hfinite,?_,?_⟩
  · intro x hx y hy hyF
    exact (T.local_chart_at hF A hU hUK hAU hx (hfinite (F x)) isOpen_univ
      (fun _ _ _ _ ↦ mem_univ _)).1 y hy hyF
  · intro B hB hBO N hN hNB
    exact T.eventually_localize_compact_image hF A hU hUK hAU hfinite hB hBO hN hNB

end AttainmentCarpet
