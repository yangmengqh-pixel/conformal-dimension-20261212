module

public import AttainmentCarpet.EnergyNonSingularity
public import AttainmentCarpet.WeakMeasureComparison

/-!
# Simultaneous weak limits of approximately comparable finite measures
-/

public section

open Filter MeasureTheory Set
open scoped NNReal ENNReal Topology

namespace AttainmentCarpet

theorem exists_comparable_weakLimits_of_vanishing_error {X : Type*}
    [MetricSpace X] [CompactSpace X] [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (μj νj ej : ℕ → FiniteMeasure X) (a b C : ℝ≥0)
    (hμbound : ∀ᶠ j in atTop, (μj j).mass ≤ C)
    (he : Tendsto (fun j ↦ (ej j).mass) atTop (𝓝 0))
    (h : ∀ᶠ j in atTop, a • (μj j : Measure X) ≤ (νj j : Measure X) + a • (ej j : Measure X) ∧
      (νj j : Measure X) ≤ b • (μj j : Measure X) + (ej j : Measure X)) :
    ∃ (μ ν : FiniteMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (μj ∘ φ) atTop (𝓝 μ) ∧ Tendsto (νj ∘ φ) atTop (𝓝 ν) ∧
      a • (μ : Measure X) ≤ (ν : Measure X) ∧ (ν : Measure X) ≤ b • (μ : Measure X) := by
  have hνbound : ∀ᶠ j in atTop, (νj j).mass ≤ b * C + 1 := by
    filter_upwards [hμbound, he.eventually_le_const zero_lt_one, h] with j hj hj' hcomp
    apply ENNReal.coe_le_coe.mp
    calc
      ((νj j).mass : ℝ≥0∞) = (νj j : Measure X) univ := (νj j).ennreal_mass
      _ ≤ ((b • (μj j : Measure X)) + (ej j : Measure X)) univ := Measure.le_iff'.mp hcomp.2 _
      _ = ((b * (μj j).mass + (ej j).mass : ℝ≥0) : ℝ≥0∞) := by
        simp only [add_apply, smul_apply, Measure.nnreal_smul_coe_apply, FiniteMeasure.ennreal_mass,
          ENNReal.coe_add, ENNReal.coe_mul]
      _ ≤ ↑(b * C + 1) := ENNReal.coe_le_coe.mpr (add_le_add (mul_le_mul' le_rfl hj) hj')
  obtain ⟨μ, f, hf, hμ⟩ := exists_subseq_weakLimit_of_mass_bound μj C hμbound
  obtain ⟨ν, g, hg, hν⟩ := exists_subseq_weakLimit_of_mass_bound (νj ∘ f)
    (b * C + 1) (hf.tendsto_atTop.eventually hνbound)
  let φ := f ∘ g
  have hφ : StrictMono φ := hf.comp hg
  have hμ' : Tendsto (μj ∘ φ) atTop (𝓝 μ) := hμ.comp hg.tendsto_atTop
  have hν' : Tendsto (νj ∘ φ) atTop (𝓝 ν) := hν
  have he' : Tendsto (ej ∘ φ) atTop (𝓝 0) :=
    (FiniteMeasure.tendsto_zero_of_tendsto_zero_mass he).comp hφ.tendsto_atTop
  have hsmul {ξ : ℕ → FiniteMeasure X} {ρ : FiniteMeasure X} (c : ℝ≥0)
      (hξ : Tendsto ξ atTop (𝓝 ρ)) : Tendsto (fun j ↦ c • ξ j) atTop (𝓝 (c • ρ)) := by
    have hc : Continuous (fun q : FiniteMeasure X ↦ c • q) := continuous_const_smul c
    exact (hc.tendsto ρ).comp hξ
  have hνerr : Tendsto (fun j ↦ νj (φ j) + a • ej (φ j)) atTop (𝓝 ν) := by
    simpa only [Function.comp_def, smul_zero, add_zero] using hν'.add (hsmul a he')
  have hμerr : Tendsto (fun j ↦ b • μj (φ j) + ej (φ j)) atTop (𝓝 (b • μ)) := by
    simpa only [Function.comp_def, add_zero] using (hsmul b hμ').add he'
  refine ⟨μ, ν, φ, hφ, hμ', hν', ?_, ?_⟩
  · have hlo := measure_le_of_weakLimits (hsmul a hμ') hνerr (by
      filter_upwards [hφ.tendsto_atTop.eventually h] with j hj
      simpa only [Function.comp_def, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_add] using hj.1)
    simpa only [FiniteMeasure.toMeasure_smul] using hlo
  · have hhi := measure_le_of_weakLimits hν' hμerr (by
      filter_upwards [hφ.tendsto_atTop.eventually h] with j hj
      simpa only [Function.comp_def, FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_add] using hj.2)
    simpa only [FiniteMeasure.toMeasure_smul] using hhi

end AttainmentCarpet
