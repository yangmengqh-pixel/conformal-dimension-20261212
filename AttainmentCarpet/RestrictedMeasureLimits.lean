module

public import AttainmentCarpet.EnergyNonSingularity
public import AttainmentCarpet.WeakMeasureComparison
import Mathlib.MeasureTheory.Measure.Sub

/-!
# Weak limits of interior restrictions

For a fixed closed cell, bound any rescaled internal measure from above
by the ambient measure. The open interior gives a lower bound for its
mass. These comparisons leave only the mass on the cell perimeter.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

theorem tendsto_measure_univ_of_weak {X ι : Type*} [TopologicalSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {l : Filter ι}
    {μ : FiniteMeasure X} {μj : ι → FiniteMeasure X} (hμ : Tendsto μj l (𝓝 μ)) :
    Tendsto (fun j ↦ (μj j : Measure X) univ) l (𝓝 ((μ : Measure X) univ)) := by
  simpa only [Function.comp_def, FiniteMeasure.ennreal_mass] using
    (ENNReal.continuous_coe.tendsto μ.mass).comp ((FiniteMeasure.continuous_mass.tendsto μ).comp hμ)

theorem eventually_lt_measure_open_of_lt {X ι : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {l : Filter ι}
    {μ : FiniteMeasure X} {μj : ι → FiniteMeasure X}
    (hμ : Tendsto μj l (𝓝 μ)) {U : Set X} (hU : IsOpen U) {K : ℝ≥0∞}
    (hK : K < (μ : Measure X) U) : ∀ᶠ j in l, K < (μj j : Measure X) U := by
  by_contra hn
  have hfreq : ∃ᶠ j in l, (μj j : Measure X) U ≤ K := by
    simpa only [Filter.Frequently, not_le] using hn
  let l' : Filter ι := l ⊓ 𝓟 {j | (μj j : Measure X) U ≤ K}
  let : l'.NeBot := frequently_iff_neBot.mp hfreq
  have hev : ∀ᶠ j in l', (μj j : Measure X) U ≤ K :=
    eventually_inf_principal.mpr (Eventually.of_forall fun _ h ↦ h)
  exact hK.not_ge (measure_open_le_of_eventually_le (hμ.mono_left inf_le_left) hU hev)

/-- Select a weak limit of model measures whose pushforwards are
dominated by the ambient approximants. Any fixed open set furnishing
a lower mass bound retains that lower bound in the limit. -/
theorem exists_restrictedMeasure_weakLimit {X Y : Type*} [MetricSpace X] [MetricSpace Y]
    [CompactSpace X] [CompactSpace Y] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] [MeasurableSpace Y] [BorelSpace Y]
    {f : X → Y} (hf : Continuous f) (hfm : MeasurableEmbedding f)
    {μ : FiniteMeasure Y} {μj : ℕ → FiniteMeasure Y} (hμ : Tendsto μj atTop (𝓝 μ))
    (ξj : ℕ → FiniteMeasure X) (c : ℝ≥0) {U : Set Y} (hU : IsOpen U)
    (hupper : ∀ᶠ j in atTop, ((ξj j).map f : Measure Y) ≤ c • (μj j : Measure Y))
    (hlower : ∀ᶠ j in atTop, (c • (μj j : Measure Y)) U ≤ (ξj j : Measure X) univ) :
    ∃ (ξ : FiniteMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (ξj ∘ φ) atTop (𝓝 ξ) ∧
      (ξ : Measure X) ≤ (c • (μ : Measure Y)).comap f ∧
      (c • (μ : Measure Y)) U ≤ (ξ : Measure X) univ := by
  have hmass := (FiniteMeasure.continuous_mass.tendsto μ).comp hμ
  have hbounded : ∀ᶠ j in atTop, (ξj j).mass ≤ c * (μ.mass + 1) := by
    filter_upwards [hupper, hmass.eventually_le_const (lt_add_one μ.mass)] with j hj hj'
    apply ENNReal.coe_le_coe.mp
    have hmap := (ξj j).map_apply' hfm.measurable.aemeasurable MeasurableSet.univ
    simp only [preimage_univ] at hmap
    calc
      _ = ((ξj j).map f : Measure Y) univ := FiniteMeasure.ennreal_mass.trans hmap.symm
      _ ≤ (c • (μj j : Measure Y)) univ := Measure.le_iff'.mp hj _
      _ = ((c * (μj j).mass : ℝ≥0) : ℝ≥0∞) := by
        simp only [smul_apply, Measure.nnreal_smul_coe_apply, ENNReal.coe_mul, FiniteMeasure.ennreal_mass]
      _ ≤ _ := ENNReal.coe_le_coe.mpr (mul_le_mul' le_rfl hj')
  obtain ⟨ξ, φ, hφ, hξ⟩ := exists_subseq_weakLimit_of_mass_bound ξj _ hbounded
  have hφt := hφ.tendsto_atTop
  have hc : Continuous (fun q : FiniteMeasure Y ↦ c • q) := continuous_const_smul c
  have hμ' : Tendsto (fun j ↦ c • μj (φ j)) atTop (𝓝 (c • μ)) :=
    (((hc.tendsto μ).comp hμ).comp hφt)
  have hmap : ((ξ.map f : FiniteMeasure Y) : Measure Y) ≤ c • (μ : Measure Y) := by
    have hf' := ((FiniteMeasure.continuous_map hf).tendsto ξ).comp hξ
    have h := measure_le_of_weakLimits hf' hμ' (by
      filter_upwards [hφt.eventually hupper] with j hj
      simpa only [Function.comp_def, FiniteMeasure.toMeasure_smul] using hj)
    simpa only [FiniteMeasure.toMeasure_smul] using h
  refine ⟨ξ, φ, hφ, hξ, ?_, ?_⟩
  · refine Measure.le_iff'.mpr fun S ↦ ?_
    rw [← hfm.comap_map (ξ : Measure X)]
    rw [hfm.comap_apply, hfm.comap_apply]
    exact Measure.le_iff'.mp hmap _
  · by_contra! h
    obtain ⟨K, h₁, h₂⟩ := exists_between h
    have hmass' := tendsto_measure_univ_of_weak hξ
    have hlarge := eventually_lt_measure_open_of_lt hμ' hU
      (show K < ((c • μ : FiniteMeasure Y) : Measure Y) U from h₂)
    obtain ⟨j, hsmall, hb, hlarge'⟩ :=
      ((hmass'.eventually_lt_const h₁).and ((hφt.eventually hlower).and hlarge)).exists
    exact hsmall.not_ge (hlarge'.le.trans hb)

/-- Dominated finite measures have the same weak limit when their
difference in total mass tends to zero. -/
theorem tendsto_of_measure_le_of_mass_sub_tendsto_zero {X ι : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] {l : Filter ι}
    {μ : FiniteMeasure X} {μj ξj : ι → FiniteMeasure X}
    (hμ : Tendsto μj l (𝓝 μ)) (hle : ∀ j, (ξj j : Measure X) ≤ (μj j : Measure X))
    (herr : Tendsto (fun j ↦ (μj j : Measure X) univ - (ξj j : Measure X) univ) l (𝓝 0)) :
    Tendsto ξj l (𝓝 μ) := by
  let e (j : ι) : FiniteMeasure X :=
    ⟨(μj j : Measure X) - (ξj j : Measure X), isFiniteMeasure_of_le _ Measure.sub_le⟩
  have hmass (j : ι) : (e j : Measure X) univ = (μj j : Measure X) univ - (ξj j : Measure X) univ :=
    Measure.sub_apply MeasurableSet.univ (hle j)
  have he : Tendsto e l (𝓝 0) := by
    apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
    apply ENNReal.tendsto_coe.mp
    simpa only [ENNReal.coe_zero, FiniteMeasure.ennreal_mass, hmass] using herr
  have hsplit (j : ι) : e j + ξj j = μj j := by
    apply FiniteMeasure.toMeasure_injective
    exact Measure.sub_add_cancel_of_le (hle j)
  apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  have hμ' := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hμ f
  have he' := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp he f
  have hf (j : ι) : (∫ x, f x ∂(μj j : Measure X)) =
      (∫ x, f x ∂(e j : Measure X)) + ∫ x, f x ∂(ξj j : Measure X) := by
    rw [← hsplit j, FiniteMeasure.toMeasure_add,
      integral_add_measure (f.integrable (μ := (e j : Measure X)))
        (f.integrable (μ := (ξj j : Measure X)))]
  simpa only [hf, FiniteMeasure.toMeasure_zero, integral_zero_measure, sub_zero, add_sub_cancel_left]
    using hμ'.sub he'

end AttainmentCarpet
