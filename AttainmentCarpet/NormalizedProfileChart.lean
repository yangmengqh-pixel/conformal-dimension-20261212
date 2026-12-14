module

public import AttainmentCarpet.NormalizedProfileLimits
public import AttainmentCarpet.WholeModelPeripheral
public import AttainmentCarpet.FiniteFibres

/-!
# Chart data for a compactness limit with equilibrium approximants

Area and regularity bound the fibres. The incident approximants give
the horizontal peripheral slits and localize the whole finite tilings.
-/

public section

open Set Filter MeasureTheory Function

namespace AttainmentCarpet

namespace NormalizedCarpetProfile

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "O" => gridCellInterior (cornerVertex 0)

variable {p c C L M K : ℝ} {o : Carpet}
variable (R : NormalizedCarpetProfile p c C L M K o)
variable (hθ : IsQuasisymmetricIdentity dCarpet R.metric)

include hθ

theorem finite_fibre (hp : 1 < p) (hc : 0 < c) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (z : ℝ × ℝ) : (R.profile ⁻¹' {z}).Finite := by
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  have hb : @BorelSpace Carpet topIn[R.metric] borelIn[dCarpet] :=
    @BorelSpace.mk Carpet topIn[R.metric] borelIn[dCarpet] (congrArg (fun t ↦ @borel Carpet t) hθ.topology_eq.symm)
  have hc' : @CompactSpace Carpet topIn[R.metric] := by
    rw [hθ.topology_eq]
    infer_instance
  have h := @finite_fibre_of_local_regular_area Carpet R.metric hc' borelIn[dCarpet] hb p c 1 L M hp hc zero_lt_one hL hM
    R.mass (fun x r hr hr' ↦ (R.regular x r hr hr').1)
    (Prod.fst ∘ R.profile) (Prod.snd ∘ R.profile) univ univ (fun _ _ ↦ subset_univ _)
    (fun x _ y _ ↦ (R.holder y x).1) (fun x _ y _ ↦ (R.holder y x).2)
    (fun E hE _ u v l h hbox ↦ R.area E (by
      change @IsCompact Carpet topIn[R.metric] E at hE
      rwa [hθ.topology_eq] at hE) u v l h hbox) z
  exact h.subset (fun _ hx ↦ ⟨mem_univ _,hx⟩)

theorem light_voltage (E : Set Carpet) (hE : IsCompact E) (hConn : IsPreconnected E)
    (hflat : ∃ t : ℝ, ∀ x ∈ E, (R.profile x).1 = t) : E.Subsingleton := by
  obtain ⟨t,ht⟩ := hflat
  have himg : (Prod.fst ∘ R.profile) '' E ⊆ {t} := by
    rintro _ ⟨x,hx,rfl⟩
    exact ht x hx
  have h := R.oscillation E hE hConn
  rw [Metric.diam_subsingleton (subsingleton_of_subset_singleton himg),mul_zero] at h
  have hE' := hθ.isCompact hE
  intro x hx y hy
  exact (@dist_eq_zero Carpet R.metric x y).mp (le_antisymm
    ((@Metric.dist_le_diam_of_mem Carpet E x y pMetric[R.metric]
      (@IsCompact.isBounded Carpet pMetric[R.metric] _ hE') hx hy).trans h)
    (@dist_nonneg Carpet pMetric[R.metric] _ _))

theorem open_chart (hp : 1 < p) (hc : 0 < c) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hF : Continuous R.profile) (T : ConvergentModelTiling univ R.profile) :
    IsOpen (R.profile '' O) ∧
    ∀ x ∈ O, ∀ y : Carpet, R.profile y = R.profile x → y ∈ O ∧ SamePeripheralClass x y := by
  have hfin (z : ℝ × ℝ) :
      {y | y ∈ gridCellInCarpet (cornerVertex 0) ∧ R.profile y = z}.Finite :=
    (R.finite_fibre hθ hp hc hL hM z).subset (fun _ hy ↦ hy.2)
  refine ⟨T.isOpen_model_image hF.continuousOn (cornerVertex 0) isOpen_univ
    Subset.rfl (subset_univ _) hfin,?_⟩
  intro x hx y hy
  have h := (T.local_chart_at hF.continuousOn _ isOpen_univ Subset.rfl (subset_univ _)
    hx (hfin (R.profile x)) isOpen_univ (fun _ _ _ _ ↦ mem_univ _)).1
  exact h y (gridCellInCarpet_corner_zero.symm ▸ mem_univ y) hy

theorem vertical_segment_meets_slit (hp : 1 < p) (hc : 0 < c) (hL : 0 ≤ L) (hM : 0 ≤ M)
    (hF : Continuous R.profile) {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hm₀ : ∀ j, 0 < m j)
    (W : ModelTilingSource p m) (hW : W.IncidentLimit R.profile)
    {t u v : ℝ} (huv : u < v) (hseg : ∀ s ∈ Ioo u v, (t,s) ∈ R.profile '' O) :
    ∃ (d : ℕ) (w : Vertex d) (l r s : ℝ),
      R.profile '' (MissingBlock.center w.val).perimeter = Icc l r ×ˢ {s} ∧
      t ∈ Ioo l r ∧ s ∈ Ioo u v := by
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  let T := W.toTiling hp hm hm₀ R.profile hW
  have hΩ := R.open_chart hθ hp hc hL hM hF T
  apply open_vertical_segment_meets_slit isCompact_univ (subset_univ O) hF.continuousOn
    (fun x hx y _ hy ↦ (hΩ.2 x hx y hy).2) (fun E _ hE hC ↦ R.light_voltage hθ E hE hC) _ huv hseg
  intro d w hw
  obtain ⟨x,hx,hxP⟩ := hw
  have hP := MissingBlock.center_perimeter_subset_of_meets_interior (cornerVertex 0) w hxP hx
  obtain ⟨l,r,s,hlt,hImg,hMin,hMax,_⟩ := W.peripheral_profile hW hp hm hm₀ hF
    (fun E ↦ R.light_voltage hθ E) (MissingBlock.center w.val) w.property
  exact ⟨l,r,s,hP,hlt,hImg,hMin,hMax⟩

end NormalizedCarpetProfile

end AttainmentCarpet
