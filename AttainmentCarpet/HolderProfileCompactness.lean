module

public import AttainmentCarpet.LocalUniformLimits
public import AttainmentCarpet.NormalizedGridLimits
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Compactness of centered normalized voltage and stream pairs

Uniform convergence of the normalized metrics gives an eventual
modulus in the Euclidean metric. Centering at one point gives uniform
bounds. The same Hölder inequalities hold for the limiting pair.
-/

public section

open Set Filter
open scoped Topology

namespace AttainmentCarpet

theorem exists_uniform_limit_of_holder_profiles
    {X : Type*} [dX : MetricSpace X] [hX : CompactSpace X]
    [hSep : TopologicalSpace.SeparableSpace X] [hNonempty : Nonempty X]
    (d : ℕ → X → X → ℝ) (D₀ : MetricSpace X)
    (hd : ∀ j x y, d j x y ∈ Icc (0:ℝ) 1)
    (hdlim : TendstoUniformly (fun j (xy : X × X) ↦ d j xy.1 xy.2)
      (fun xy ↦ @dist X D₀.toPseudoMetricSpace.toDist xy.1 xy.2) atTop)
    (htop : @Continuous X X dX.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      D₀.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace id)
    {α L M : ℝ} (hα : 0 < α) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (Φ : ℕ → X → ℝ × ℝ) (x₀ : X) (hcenter : ∀ j, Φ j x₀ = 0)
    (hΦ : ∀ j x y, |(Φ j x).1-(Φ j y).1| ≤ L*d j x y ∧
      |(Φ j x).2-(Φ j y).2| ≤ M*d j x y^α) :
    ∃ (φ : ℕ → ℕ) (Ψ : X → ℝ × ℝ), StrictMono φ ∧
      @Continuous X (ℝ × ℝ) dX.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ Ψ ∧ Ψ x₀ = 0 ∧
      TendstoUniformly (fun j ↦ Φ (φ j)) Ψ atTop ∧
      ∀ x y, |(Ψ x).1-(Ψ y).1| ≤ L*@dist X D₀.toPseudoMetricSpace.toDist x y ∧
        |(Ψ x).2-(Ψ y).2| ≤ M*(@dist X D₀.toPseudoMetricSpace.toDist x y)^α := by
  let : MetricSpace X := dX
  have hbounded (x : X) : Bornology.IsBounded (range (fun j ↦ Φ j x)) := by
    refine (Metric.isBounded_iff_subset_closedBall (0 : ℝ × ℝ)).mpr ⟨max L M,?_⟩
    rintro _ ⟨j,rfl⟩
    rw [Metric.mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
    have h := hΦ j x x₀
    rw [hcenter j] at h
    have h₀ := (h.1.trans (mul_le_mul_of_nonneg_left (hd j x x₀).2 hL))
    have hpow := Real.rpow_le_rpow (hd j x x₀).1 (hd j x x₀).2 hα.le
    rw [Real.one_rpow] at hpow
    have h₁ := h.2.trans (mul_le_mul_of_nonneg_left hpow hM)
    rw [mul_one] at h₀ h₁
    exact ⟨by simpa only [Prod.fst_zero,sub_zero] using h₀.trans (le_max_left L M),
      by simpa only [Prod.snd_zero,sub_zero] using h₁.trans (le_max_right L M)⟩
  have hmod (K : Set X) (hK : IsCompact K) (ε : ℝ) (hε : 0 < ε) :
      ∃ δ > 0, ∀ᶠ n in atTop, ∀ x ∈ K, ∀ y, dist x y < δ → dist (Φ n x) (Φ n y) ≤ ε := by
    let f (z : ℝ) := max (L*z) (M*z^α)
    have hf : Continuous f := (continuous_const.mul continuous_id).max
      (continuous_const.mul (Real.continuous_rpow_const hα.le))
    have hf₀ : f 0 = 0 := by simp [f,Real.zero_rpow hα.ne']
    obtain ⟨r,hr,hclose⟩ := Metric.continuousAt_iff.mp hf.continuousAt ε hε
    have hUni := @CompactSpace.uniformContinuous_of_continuous X X
      dX.toPseudoMetricSpace.toUniformSpace D₀.toPseudoMetricSpace.toUniformSpace hX id htop
    obtain ⟨δ,hδ,hδ'⟩ :=
      (@Metric.uniformContinuous_iff X X dX.toPseudoMetricSpace D₀.toPseudoMetricSpace id).mp
        hUni (r/2) (half_pos hr)
    refine ⟨δ,hδ,?_⟩
    filter_upwards [Metric.tendstoUniformly_iff.mp hdlim (r/2) (half_pos hr)] with n hn
    intro x _ y hxy
    have hD := hδ' hxy
    change @dist X D₀.toPseudoMetricSpace.toDist x y < r/2 at hD
    have h := hn (x,y)
    rw [Real.dist_eq] at h
    have hdr : d n x y < r := by linarith only [hD,(abs_lt.mp h).1,(abs_lt.mp h).2]
    have hF := hclose (show dist (d n x y) 0 < r by
      rw [Real.dist_eq,sub_zero,abs_of_nonneg (hd n x y).1]
      exact hdr)
    rw [hf₀,Real.dist_eq,sub_zero] at hF
    have hΦ' := hΦ n x y
    rw [Prod.dist_eq,Real.dist_eq,Real.dist_eq]
    exact (max_le_max hΦ'.1 hΦ'.2).trans ((le_abs_self _).trans hF.le)
  obtain ⟨φ,Ψ,hφ,hΨ,hlim⟩ := @exists_local_uniform_subseq X (ℝ × ℝ)
    dX.toPseudoMetricSpace hSep hNonempty inferInstance inferInstance Φ hbounded hmod
  have hu : TendstoUniformly (fun j ↦ Φ (φ j)) Ψ atTop :=
    tendstoUniformlyOn_univ.mp (hlim univ isCompact_univ)
  have huu (x : X) := hu.tendsto_at x
  refine ⟨φ,Ψ,hφ,hΨ,?_,hu,?_⟩
  · have h := huu x₀
    simp only [hcenter] at h
    exact tendsto_nhds_unique h tendsto_const_nhds
  · intro x y
    have hD := (hdlim.tendsto_at (x,y)).comp hφ.tendsto_atTop
    have hx := huu x
    have hy := huu y
    have h₀ := (continuous_fst.tendsto (Ψ x)).comp hx
    have h₁ := (continuous_fst.tendsto (Ψ y)).comp hy
    have hs₀ := (continuous_snd.tendsto (Ψ x)).comp hx
    have hs₁ := (continuous_snd.tendsto (Ψ y)).comp hy
    exact ⟨le_of_tendsto_of_tendsto ((h₀.sub h₁).abs) (hD.const_mul L)
        (Eventually.of_forall fun j ↦ (hΦ (φ j) x y).1),
      le_of_tendsto_of_tendsto ((hs₀.sub hs₁).abs)
        (((Real.continuous_rpow_const hα.le).tendsto _ |>.comp hD).const_mul M)
        (Eventually.of_forall fun j ↦ (hΦ (φ j) x y).2)⟩

end AttainmentCarpet
