module

public import AttainmentCarpet.ColumnEnergy
public import AttainmentCarpet.VerticalLogEstimate
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Passing the vertical logarithmic estimates to the limit

The subsequence is chosen at a fixed column and regularization. A finite
bound common to all regularizations then forces the two endpoint values
to have the same zero status.
-/

public section

open Set Filter
open scoped Topology ENNReal

namespace AttainmentCarpet

theorem log_endpoint_sq_le_liminf_column_energy
    (u v L : ℕ → ℝ) (E : ℕ → ℝ≥0∞) {x y ℓ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hu : Tendsto u atTop (𝓝 x)) (hv : Tendsto v atTop (𝓝 y))
    (hL : Tendsto L atTop (𝓝 ℓ)) (hE : liminf E atTop < ∞)
    (hfinite : ∀ᶠ n in atTop, (Real.log (v n)-Real.log (u n))^2 ≤ L n*(E n).toReal) :
    (Real.log y-Real.log x)^2 ≤ ℓ*(liminf E atTop).toReal := by
  obtain ⟨σ,hσE,hσ⟩ : ∃ σ : ℕ → ℕ, Tendsto (E ∘ σ) atTop (𝓝 (liminf E atTop)) ∧
      Tendsto σ atTop atTop := exists_seq_tendsto_liminf
  have hlx := (Real.continuousAt_log hx.ne').tendsto.comp (hu.comp hσ)
  have hly := (Real.continuousAt_log hy.ne').tendsto.comp (hv.comp hσ)
  have hLE := (hL.comp hσ).mul ((ENNReal.tendsto_toReal hE.ne).comp hσE)
  exact le_of_tendsto_of_tendsto ((hly.sub hlx).pow 2) hLE (hσ.eventually hfinite)

theorem log_endpoint_sq_le_liminf_column_energy_of_approximations
    (E : ℕ → ℝ≥0∞) {x y ℓ : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hE : liminf E atTop < ∞)
    (hpath : ∀ δ > (0:ℝ), ∀ᶠ n in atTop, ∃ u v L : ℝ,
      |u-x| ≤ δ ∧ |v-y| ≤ δ ∧ |L-ℓ| ≤ δ ∧
      (Real.log v-Real.log u)^2 ≤ L*(E n).toReal) :
    (Real.log y-Real.log x)^2 ≤ ℓ*(liminf E atTop).toReal := by
  obtain ⟨σ,hσE,hσ⟩ : ∃ σ : ℕ → ℕ, Tendsto (E ∘ σ) atTop (𝓝 (liminf E atTop)) ∧
      Tendsto σ atTop atTop := exists_seq_tendsto_liminf
  let r (n : ℕ) := 1/((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hT : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hadd (n : ℕ) : ∃ j ≥ n, ∃ u v L : ℝ,
      |u-x| ≤ r n ∧ |v-y| ≤ r n ∧ |L-ℓ| ≤ r n ∧
      (Real.log v-Real.log u)^2 ≤ L*(E (σ j)).toReal := by
    exact ((eventually_ge_atTop n).and (hσ.eventually (hpath (r n) (hr n)))).exists
  choose τ hτ u v L hu hv hL hlog using hadd
  have hτ' : Tendsto τ atTop atTop := tendsto_atTop_mono hτ tendsto_id
  have hclose (g : ℕ → ℝ) (z : ℝ) (hg : ∀ n, |g n-z| ≤ r n) : Tendsto g atTop (𝓝 z) := by
    refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
    filter_upwards [hT.eventually_lt_const hε] with n hn
    rw [Real.dist_eq]
    exact (hg n).trans_lt hn
  have hlx := (Real.continuousAt_log hx.ne').tendsto.comp (hclose u x hu)
  have hly := (Real.continuousAt_log hy.ne').tendsto.comp (hclose v y hv)
  have hLE := (hclose L ℓ hL).mul ((ENNReal.tendsto_toReal hE.ne).comp (hσE.comp hτ'))
  exact le_of_tendsto_of_tendsto ((hly.sub hlx).pow 2) hLE (Eventually.of_forall hlog)

theorem eq_zero_of_reciprocal_regularized_log_sq_bound {y C : ℝ} (hy : 0 ≤ y)
    (h : ∀ m : ℕ, (Real.log (y + 1/((m:ℝ)+1))-Real.log (1/((m:ℝ)+1)))^2 ≤ C) :
    y = 0 := by
  by_contra hn
  have hy' := lt_of_le_of_ne hy (Ne.symm hn)
  let r (m : ℕ) := 1/((m:ℝ)+1)
  have hr (m : ℕ) : 0 < r m := by dsimp [r]; positivity
  have hT : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hT' : Tendsto r atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨hT,Eventually.of_forall hr⟩
  have hlog₀ := Real.tendsto_log_nhdsGT_zero.comp hT'
  have hyT : Tendsto (fun m ↦ y + r m) atTop (𝓝 y) := by
    simpa only [add_zero] using hT.const_add y
  have hlog₁ := (Real.continuousAt_log hy'.ne').tendsto.comp hyT
  have hlarge : Tendsto (fun m ↦ Real.log (y+r m)-Real.log (r m)) atTop atTop := by
    apply tendsto_atTop.mpr
    intro l
    filter_upwards [hlog₁.eventually_const_lt (show Real.log y-1 < Real.log y by linarith),
      hlog₀.eventually_lt_atBot (Real.log y-1-l)] with m h₁ h₀
    change Real.log y-1 < Real.log (y+r m) at h₁
    change Real.log (r m) < Real.log y-1-l at h₀
    linarith only [h₁,h₀]
  obtain ⟨m,hm⟩ := (hlarge.eventually_gt_atTop (max 1 (C+1))).exists
  have h₀ : 1 < Real.log (y+r m)-Real.log (r m) := (le_max_left _ _).trans_lt hm
  have h₁ : C+1 < Real.log (y+r m)-Real.log (r m) := (le_max_right _ _).trans_lt hm
  exact (not_lt_of_ge (h m)) (by
    change C < (Real.log (y+r m)-Real.log (r m))^2
    nlinarith only [h₀,h₁])

theorem same_zero_status_of_reciprocal_regularized_log_sq_bounds {x y C : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : ∀ m : ℕ,
      (Real.log (y + 1/((m:ℝ)+1))-Real.log (x + 1/((m:ℝ)+1)))^2 ≤ C) :
    x = 0 ↔ y = 0 := by
  constructor
  · intro hx₀
    exact eq_zero_of_reciprocal_regularized_log_sq_bound hy (by simpa only [hx₀,zero_add] using h)
  · intro hy₀
    apply eq_zero_of_reciprocal_regularized_log_sq_bound hx
    intro m
    rw [← neg_sub,neg_sq]
    simpa only [hy₀,zero_add] using h m

end AttainmentCarpet
