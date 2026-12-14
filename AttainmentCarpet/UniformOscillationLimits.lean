module

public import AttainmentCarpet.HolderProfileCompactness

/-!
# Continuum oscillation survives uniform normalization limits

At a fixed pair of input points, pass the lower oscillation estimate
by uniform approximation of both the induced distances and voltages.
-/

public section

open Set Filter
open scoped Topology

namespace AttainmentCarpet

theorem diam_le_mul_voltage_diam_of_uniform_limits {X : Type*} [MetricSpace X]
    (d : ℕ → X → X → ℝ) (D : MetricSpace X)
    (hd : TendstoUniformly (fun j (xy : X × X) ↦ d j xy.1 xy.2)
      (fun xy ↦ @dist X D.toPseudoMetricSpace.toDist xy.1 xy.2) atTop)
    (f : ℕ → X → ℝ) (F : X → ℝ) (hF : Continuous F)
    (hf : TendstoUniformly f F atTop)
    {C : ℝ} (hC : 0 ≤ C) (E : Set X) (hE : IsCompact E)
    (hbound : ∀ j, ∀ x ∈ E, ∀ y ∈ E, d j x y ≤ C*Metric.diam (f j '' E)) :
    @Metric.diam X D.toPseudoMetricSpace E ≤ C*Metric.diam (F '' E) := by
  have hFbd := (hE.image hF).isBounded
  apply @Metric.diam_le_of_forall_dist_le X E D.toPseudoMetricSpace _ (mul_nonneg hC Metric.diam_nonneg)
  intro x hx y hy
  have hdxy := hd.tendsto_at (x,y)
  let r (n : ℕ) := 1/((n:ℝ)+1)
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  have hrlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have htmp (ε : ℝ) (hε : 0 < ε) : @dist X D.toPseudoMetricSpace.toDist x y ≤
      C*(Metric.diam (F '' E)+2*ε) := by
    apply le_of_tendsto hdxy
    filter_upwards [Metric.tendstoUniformly_iff.mp hf ε hε] with j hj
    apply (hbound j x hx y hy).trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply Metric.diam_le_of_forall_dist_le (by positivity)
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩
    have h₀ := Metric.dist_le_diam_of_mem hFbd (mem_image_of_mem F hu) (mem_image_of_mem F hv)
    have h₁ := dist_triangle4 (f j u) (F u) (F v) (f j v)
    rw [dist_comm (f j u) (F u)] at h₁
    linarith only [h₀,h₁,hj u,hj v]
  have hlim : Tendsto (fun n ↦ C*(Metric.diam (F '' E)+2*r n)) atTop (𝓝 (C*Metric.diam (F '' E))) := by
    simpa only [mul_zero,add_zero] using ((hrlim.const_mul (2:ℝ)).const_add (Metric.diam (F '' E))).const_mul C
  exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ htmp (r n) (hr n))

end AttainmentCarpet
