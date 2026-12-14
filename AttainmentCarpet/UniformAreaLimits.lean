module

public import AttainmentCarpet.RestrictedMeasureLimits
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Area control under uniform and weak limits

For a compact set in a closed target rectangle, use the preimage of
a slightly enlarged open rectangle. Uniform convergence controls its
image and the weak open-set bound transfers the mass estimate.
-/

public section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace AttainmentCarpet

theorem rectangle_area_bound_of_uniform_weak_limits {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    (μj : ℕ → FiniteMeasure X) (μ : FiniteMeasure X) (hμ : Tendsto μj atTop (𝓝 μ))
    (Fj : ℕ → X → ℝ × ℝ) (F : X → ℝ × ℝ) (hF : Continuous F)
    (hconv : TendstoUniformly Fj F atTop)
    (harea : ∀ j (E : Set X), IsCompact E → ∀ u v l h : ℝ,
      (∀ x ∈ E, Fj j x ∈ Icc u v ×ˢ Icc l h) →
      (μj j : Measure X) E ≤ volume (Icc u v ×ˢ Icc l h)) :
    ∀ (E : Set X), IsCompact E → ∀ u v l h : ℝ, (∀ x ∈ E, F x ∈ Icc u v ×ˢ Icc l h) →
      (μ : Measure X) E ≤ volume (Icc u v ×ˢ Icc l h) := by
  intro E _ u v l h hE
  have hbound (ε : ℝ) (hε : 0 < ε) : (μ : Measure X) E ≤
      ENNReal.ofReal ((v-u+4*ε)*(h-l+4*ε)) := by
    by_cases hEn : E.Nonempty
    · obtain ⟨x,hx⟩ := hEn
      have hUv := (hE x hx).1.1.trans (hE x hx).1.2
      have hLh := (hE x hx).2.1.trans (hE x hx).2.2
      let O := F ⁻¹' (Ioo (u-ε) (v+ε) ×ˢ Ioo (l-ε) (h+ε))
      let C := F ⁻¹' (Icc (u-ε) (v+ε) ×ˢ Icc (l-ε) (h+ε))
      have hO : IsOpen O := (isOpen_Ioo.prod isOpen_Ioo).preimage hF
      have hC : IsCompact C := ((isClosed_Icc.prod isClosed_Icc).preimage hF).isCompact
      have hOC : O ⊆ C := preimage_mono (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self)
      have hEO : E ⊆ O := by
        intro x hx
        obtain ⟨⟨h₀,h₁⟩,⟨h₂,h₃⟩⟩ := hE x hx
        exact ⟨⟨(sub_lt_self _ hε).trans_le h₀,h₁.trans_lt (lt_add_of_pos_right _ hε)⟩,
          ⟨(sub_lt_self _ hε).trans_le h₂,h₃.trans_lt (lt_add_of_pos_right _ hε)⟩⟩
      have hcont : ∀ᶠ j in atTop, (μj j : Measure X) O ≤
          ENNReal.ofReal ((v-u+4*ε)*(h-l+4*ε)) := by
        filter_upwards [Metric.tendstoUniformly_iff.mp hconv ε hε] with j hj
        refine (measure_mono hOC).trans ((harea j C hC (u-2*ε) (v+2*ε) (l-2*ε) (h+2*ε) ?_).trans_eq ?_)
        · intro x hx
          have hh := hj x
          rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,abs_lt,abs_lt] at hh
          have hX : F x ∈ Icc (u-ε) (v+ε) ×ˢ Icc (l-ε) (h+ε) := hx
          exact ⟨⟨by linarith only [hh.1.2,hX.1.1],by linarith only [hh.1.1,hX.1.2]⟩,
            ⟨by linarith only [hh.2.2,hX.2.1],by linarith only [hh.2.1,hX.2.2]⟩⟩
        · change ((volume : Measure ℝ).prod volume) _ = _
          rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,← ENNReal.ofReal_mul (by linarith only [hUv,hε])]
          congr 1
          ring
      exact (measure_mono hEO).trans (measure_open_le_of_eventually_le hμ hO hcont)
    · rw [not_nonempty_iff_eq_empty.mp hEn,measure_empty]
      exact zero_le
  by_cases hEn : E.Nonempty
  · obtain ⟨x,hx⟩ := hEn
    have huv : u ≤ v := (hE x hx).1.1.trans (hE x hx).1.2
    change (μ : Measure X) E ≤ ((volume : Measure ℝ).prod volume) _
    rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
      ← ENNReal.ofReal_mul (sub_nonneg.mpr huv)]
    let ε (n : ℕ) := 1/((n:ℝ)+1)
    have hε : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hlim : Tendsto (fun n ↦ ENNReal.ofReal ((v-u+4*ε n)*(h-l+4*ε n))) atTop
        (𝓝 (ENNReal.ofReal ((v-u)*(h-l)))) := by
      have he := (hε.const_mul (4:ℝ))
      simpa only [mul_zero,add_zero] using ENNReal.tendsto_ofReal ((he.const_add (v-u)).mul (he.const_add (h-l)))
    exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ hbound (ε n) (by dsimp [ε]; positivity))
  · rw [not_nonempty_iff_eq_empty.mp hEn,measure_empty]
    exact zero_le

end AttainmentCarpet
