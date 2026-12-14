module

public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Positive measure comparisons under weak convergence

Closed-set indicators are approximated by bounded continuous functions.
This transfers inequalities of finite measures to their weak limits.
-/

public section

open Filter MeasureTheory Set
open scoped BoundedContinuousFunction NNReal ENNReal Topology

namespace AttainmentCarpet

theorem measure_le_of_boundedContinuous_lintegral_le {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [μ.InnerRegularCompactLTTop]
    (h : ∀ f : X →ᵇ ℝ≥0, (∫⁻ x, (f x : ℝ≥0∞) ∂μ) ≤ ∫⁻ x, (f x : ℝ≥0∞) ∂ν) :
    μ ≤ ν := by
  have hclosed (S : Set X) (hS : IsClosed S) : μ S ≤ ν S := by
    let δ (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)
    have hδ (n : ℕ) : 0 < δ n := by dsimp [δ]; positivity
    have hlim : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    exact le_of_tendsto_of_tendsto
      (tendsto_lintegral_thickenedIndicator_of_isClosed μ hS hδ hlim)
      (tendsto_lintegral_thickenedIndicator_of_isClosed ν hS hδ hlim)
      (Eventually.of_forall fun j ↦ h (thickenedIndicator (hδ j) S))
  refine Measure.le_iff.mpr fun S hS ↦ ?_
  rw [hS.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top μ S)]
  exact iSup_le fun K ↦ iSup_le fun hKS ↦ iSup_le fun hK ↦
    (hclosed K hK.isClosed).trans (measure_mono hKS)

theorem measure_le_of_weakLimits {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ ν : FiniteMeasure X} [(μ : Measure X).InnerRegularCompactLTTop]
    {μj νj : ι → FiniteMeasure X}
    (hμ : Tendsto μj l (𝓝 μ)) (hν : Tendsto νj l (𝓝 ν))
    (h : ∀ᶠ j in l, (μj j : Measure X) ≤ (νj j : Measure X)) :
    (μ : Measure X) ≤ (ν : Measure X) := by
  apply measure_le_of_boundedContinuous_lintegral_le
  intro f
  exact le_of_tendsto_of_tendsto
    (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hμ f)
    (FiniteMeasure.tendsto_iff_forall_lintegral_tendsto.mp hν f)
    (h.mono fun _ hj ↦ lintegral_mono' hj le_rfl)

/-- Weak limiting comparisons are unchanged by adding a sequence of positive
error measures whose total mass tends to zero. -/
theorem measure_le_of_weakLimits_of_vanishing_error {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {ι : Type*} {l : Filter ι} [l.NeBot]
    {μ ν : FiniteMeasure X} [(μ : Measure X).InnerRegularCompactLTTop]
    {μj νj ej : ι → FiniteMeasure X}
    (hμ : Tendsto μj l (𝓝 μ)) (hν : Tendsto νj l (𝓝 ν))
    (he : Tendsto (fun j ↦ (ej j).mass) l (𝓝 0))
    (h : ∀ᶠ j in l, (μj j : Measure X) ≤ (νj j : Measure X) + (ej j : Measure X)) :
    (μ : Measure X) ≤ (ν : Measure X) := by
  have he' := FiniteMeasure.tendsto_zero_of_tendsto_zero_mass he
  have hsum : Tendsto (fun j ↦ νj j + ej j) l (𝓝 ν) := by
    simpa only [add_zero] using hν.add he'
  exact measure_le_of_weakLimits hμ hsum (by simpa only [FiniteMeasure.toMeasure_add])

/-- An eventual upper bound on the measure of an open set passes to a
weak limit of finite measures. -/
theorem measure_open_le_of_eventually_le {X ι : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {l : Filter ι} [l.NeBot]
    {μ : FiniteMeasure X} {μj : ι → FiniteMeasure X}
    (hμ : Tendsto μj l (𝓝 μ)) {U : Set X} (hU : IsOpen U) {K : ℝ≥0∞}
    (h : ∀ᶠ j in l, (μj j : Measure X) U ≤ K) :
    (μ : Measure X) U ≤ K := by
  have hmass : Tendsto (fun j ↦ (μj j : Measure X) univ) l (𝓝 ((μ : Measure X) univ)) := by
    simpa only [Function.comp_def, FiniteMeasure.ennreal_mass] using
      (ENNReal.continuous_coe.tendsto μ.mass).comp ((FiniteMeasure.continuous_mass.tendsto μ).comp hμ)
  let f (j : ι) := (μj j : Measure X) Uᶜ
  have hf : l.limsup f ≤ (μ : Measure X) Uᶜ :=
    FiniteMeasure.limsup_measure_closed_le_of_tendsto hμ hU.isClosed_compl
  have hsum : ∀ᶠ j in l, (μj j : Measure X) univ ≤ K + f j := h.mono fun j hj ↦ by
    rw [← measure_add_measure_compl hU.measurableSet]
    exact add_le_add_left hj _
  have hadd : Monotone ((K + ·) : ℝ≥0∞ → ℝ≥0∞) := fun _ _ hab ↦ add_le_add_right hab K
  have hmap := hadd.map_limsup_of_continuousAt (F := l) f
    (continuous_const.add continuous_id).continuousAt
  have hle : (μ : Measure X) univ ≤ K + (μ : Measure X) Uᶜ := calc
    _ = l.limsup (fun j ↦ (μj j : Measure X) univ) := hmass.limsup_eq.symm
    _ ≤ l.limsup (fun j ↦ K + f j) := Filter.limsup_le_limsup hsum
    _ = K + l.limsup f := hmap.symm
    _ ≤ _ := add_le_add_right hf _
  rw [← measure_add_measure_compl hU.measurableSet] at hle
  exact ENNReal.le_of_add_le_add_right (measure_ne_top (μ : Measure X) _) hle

/-- An eventual lower bound on the measure of a closed set passes to a
weak limit of finite measures. -/
theorem measure_closed_ge_of_eventually_ge {X ι : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {l : Filter ι} [l.NeBot]
    {μ : FiniteMeasure X} {μj : ι → FiniteMeasure X}
    (hμ : Tendsto μj l (𝓝 μ)) {F : Set X} (hF : IsClosed F) {K : ℝ≥0∞}
    (h : ∀ᶠ j in l, K ≤ (μj j : Measure X) F) :
    K ≤ (μ : Measure X) F := by
  have hlim : K ≤ l.limsup (fun j ↦ (μj j : Measure X) F) := by
    have h' := Filter.limsup_le_limsup h
    simpa only [limsup_const] using h'
  exact hlim.trans (FiniteMeasure.limsup_measure_closed_le_of_tendsto hμ hF)

end AttainmentCarpet
