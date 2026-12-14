module

public import AttainmentCarpet.UniformOscillationLimits
public import AttainmentCarpet.UniformAreaLimits
public import AttainmentCarpet.RegularityLimit
public import AttainmentCarpet.EquilibriumPeripheral

/-!
# Compactness of normalized carpet profiles

Extract the metric, the two continuous functions and the finite
measure in turn, retaining all three convergences on one subsequence.
The regularity, area and continuum oscillation bounds pass to the limit.
-/

public section

noncomputable section

open Set Filter MeasureTheory Function
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]

local instance normalizedProfileLimitsMeasurableSpace : MeasurableSpace Carpet := borelIn[dCarpet]
local instance normalizedProfileLimitsBorelSpace : BorelSpace Carpet := euclideanCarpet_borelSpace

structure NormalizedCarpetProfile (p c C L M K : ℝ) (o : Carpet) where
  metric : MetricSpace Carpet
  mass : FiniteMeasure Carpet
  profile : Carpet → ℝ × ℝ
  diameter : diamIn[metric] (univ : Set Carpet) = 1
  centered : profile o = 0
  regular : ∀ x r, 0 < r → r ≤ 1 →
    ENNReal.ofReal (c*r^p) ≤ (mass : Measure Carpet) (ballIn[metric] x r) ∧
    (mass : Measure Carpet) (ballIn[metric] x r) ≤ ENNReal.ofReal (C*r^p)
  holder : ∀ x y, |(profile x).1-(profile y).1| ≤ L*distIn[metric] x y ∧
    |(profile x).2-(profile y).2| ≤ M*distIn[metric] x y^(p-1)
  oscillation : ∀ E : Set Carpet, IsCompact E → IsPreconnected E →
    diamIn[metric] E ≤ K*Metric.diam ((Prod.fst ∘ profile) '' E)
  area : ∀ E : Set Carpet, IsCompact E → ∀ u v l h : ℝ,
    (∀ x ∈ E, profile x ∈ Icc u v ×ˢ Icc l h) →
    (mass : Measure Carpet) E ≤ volume (Icc u v ×ˢ Icc l h)

theorem exists_normalizedCarpetProfile_limit {p c C L M K A : ℝ} {o : Carpet}
    (hp : 1 < p) (hL : 0 ≤ L) (hM : 0 ≤ M) (hK : 0 ≤ K) (hA : 0 ≤ A)
    (W : ℕ → NormalizedCarpetProfile p c C L M K o)
    (hmass : ∀ j, ((W j).mass : Measure Carpet) univ ≤ ENNReal.ofReal A)
    (hTopW : ∀ j, topIn[(W j).metric] = topIn[dCarpet])
    (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : StrictMono η)
    (hQS : ∀ j x y z (t : ℝ≥0), x ≠ z → dist x y ≤ t*dist x z →
      distIn[(W j).metric] x y ≤ η t*distIn[(W j).metric] x z) :
    ∃ (R : NormalizedCarpetProfile p (c*(1/4:ℝ)^p) (max C A*(2:ℝ)^p) L M K o) (σ : ℕ → ℕ),
      StrictMono σ ∧ IsQuasisymmetricIdentity dCarpet R.metric ∧ Continuous R.profile ∧
      (∀ x y z (t : ℝ≥0), x ≠ z → dist x y ≤ t*dist x z →
        distIn[R.metric] x y ≤ η t*distIn[R.metric] x z) ∧
      TendstoUniformly (fun j (xy : Carpet × Carpet) ↦ distIn[(W (σ j)).metric] xy.1 xy.2)
        (fun xy ↦ distIn[R.metric] xy.1 xy.2) atTop ∧
      TendstoUniformly (fun j ↦ (W (σ j)).profile) R.profile atTop ∧
      Tendsto (fun j ↦ (W (σ j)).mass) atTop (𝓝 R.mass) := by
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  let : Nontrivial Carpet := by
    obtain ⟨x,y,_,_,hxy,_⟩ := euclidean_cell_interior_ball (cornerVertex 0)
    refine ⟨x,y,fun h ↦ ?_⟩
    rw [h,dist_self] at hxy
    norm_num at hxy
  let : Nonempty Carpet := ⟨o⟩
  let d (j : ℕ) := (W j).metric
  obtain ⟨D,σ,hσ,hTop,hD,hqs,hqsη,hlim⟩ :=
    exists_quasisymmetric_uniformMetric_subseq d η hη (fun j ↦ (W j).diameter) hQS
  let : MetricSpace Carpet := dCarpet
  have hDist (j : ℕ) (x y : Carpet) : distIn[d j] x y ∈ Icc (0:ℝ) 1 := by
    refine ⟨@dist_nonneg Carpet pMetric[d j] _ _,?_⟩
    rw [← (W j).diameter]
    have ht : @CompactSpace Carpet topIn[d j] := by
      change @CompactSpace Carpet topIn[(W j).metric]
      rw [hTopW j]
      infer_instance
    exact @Metric.dist_le_diam_of_mem Carpet _ x y pMetric[d j]
      (@IsCompact.isBounded Carpet pMetric[d j] _ (@isCompact_univ Carpet topIn[d j] ht)) (mem_univ _) (mem_univ _)
  have hTop' : @Continuous Carpet Carpet topIn[dCarpet] topIn[D] id := by
    rw [hTop]
    exact continuous_id
  obtain ⟨τ,F,hτ,hF,hFo,hFlim,hH⟩ := @exists_uniform_limit_of_holder_profiles Carpet
    dCarpet ‹CompactSpace Carpet› inferInstance ‹Nonempty Carpet›
    (fun j x y ↦ distIn[d (σ j)] x y) D (fun j ↦ hDist (σ j)) hlim hTop'
    (p-1) L M (sub_pos.mpr hp) hL hM (fun j ↦ (W (σ j)).profile) o (fun j ↦ (W (σ j)).centered)
    (fun j ↦ (W (σ j)).holder)
  let a := Real.toNNReal A
  have hmass' (j : ℕ) : (W (σ (τ j))).mass.mass ≤ a := by
    apply ENNReal.coe_le_coe.mp
    rw [FiniteMeasure.ennreal_mass]
    exact hmass _
  obtain ⟨μ,ρ,hρ,hμ⟩ := exists_subseq_weakLimit_of_mass_bound (fun j ↦ (W (σ (τ j))).mass) a
    (Eventually.of_forall hmass')
  let ψ := σ ∘ τ ∘ ρ
  have hψ := hσ.comp (hτ.comp hρ)
  have hdlim : TendstoUniformly (fun j (xy : Carpet × Carpet) ↦ distIn[d (ψ j)] xy.1 xy.2)
      (fun xy ↦ distIn[D] xy.1 xy.2) atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    exact fun ε hε ↦ (hτ.comp hρ).tendsto_atTop.eventually (Metric.tendstoUniformly_iff.mp hlim ε hε)
  have hΦlim : TendstoUniformly (fun j ↦ (W (ψ j)).profile) F atTop := by
    apply Metric.tendstoUniformly_iff.mpr
    exact fun ε hε ↦ hρ.tendsto_atTop.eventually (Metric.tendstoUniformly_iff.mp hFlim ε hε)
  have hμ' : Tendsto (fun j ↦ (W (ψ j)).mass) atTop (𝓝 μ) := hμ
  have hreg := ball_bounds_of_uniformMetric_weakMeasure_limit (fun j ↦ d (ψ j)) D hTop
    (fun j ↦ (W (ψ j)).mass) μ hdlim hμ' (zero_le_one.trans hp.le) hA
    (fun j ↦ hmass (ψ j)) (fun j ↦ (W (ψ j)).regular)
  have harea := rectangle_area_bound_of_uniform_weak_limits (fun j ↦ (W (ψ j)).mass) μ hμ'
    (fun j ↦ (W (ψ j)).profile) F hF hΦlim (fun j ↦ (W (ψ j)).area)
  have hosc (E : Set Carpet) (hE : IsCompact E) (hEC : IsPreconnected E) :
      diamIn[D] E ≤ K*Metric.diam ((Prod.fst ∘ F) '' E) := by
    have hc : TendstoUniformly (fun j x ↦ ((W (ψ j)).profile x).1) (Prod.fst ∘ F) atTop :=
      uniformContinuous_fst.comp_tendstoUniformly hΦlim
    have hfD : @Continuous Carpet ℝ topIn[D] _ (Prod.fst ∘ F) := by
      rw [hTop]
      exact hF.fst
    have heD : @IsCompact Carpet topIn[D] E := by
      rw [hTop]
      exact hE
    apply diam_le_mul_voltage_diam_of_uniform_limits (fun j x y ↦ distIn[d (ψ j)] x y) D hdlim
      (fun j x ↦ ((W (ψ j)).profile x).1) (Prod.fst ∘ F) hfD hc hK E heD
    intro j x hx y hy
    have he : @IsCompact Carpet topIn[d (ψ j)] E := by
      change @IsCompact Carpet topIn[(W (ψ j)).metric] E
      rw [hTopW (ψ j)]
      exact hE
    exact (@Metric.dist_le_diam_of_mem Carpet E x y pMetric[d (ψ j)]
      (@IsCompact.isBounded Carpet pMetric[d (ψ j)] _ he) hx hy).trans
      ((W (ψ j)).oscillation E hE hEC)
  let R : NormalizedCarpetProfile p (c*(1/4:ℝ)^p) (max C A*(2:ℝ)^p) L M K o :=
    ⟨D,μ,F,hD,hFo,hreg,hH,hosc,harea⟩
  exact ⟨R,ψ,hψ,hqs,hF,hqsη,hdlim,hΦlim,hμ'⟩

end AttainmentCarpet

end
