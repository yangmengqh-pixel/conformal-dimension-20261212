module

public import AttainmentCarpet.CornerWeights
public import AttainmentCarpet.WeightedQuasisymmetry
public import AttainmentCarpet.WeightedRegularity
public import AttainmentCarpet.RegularExponentUpper

/-!
# Positive crossing capacity at the critical exponent

If the crossing energies at an exponent above one have infimum zero,
the corner construction gives a quasisymmetric regular metric of
strictly smaller exponent. This gives a uniform positive lower bound
at the conformal dimension whenever that dimension exceeds one.
-/

public section

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)

theorem conformalDimension_lt_of_capacity_vanishes {p : ℝ} (hp : 1 < p)
    (hsmall : ∀ ε > (0 : ℝ), ∃ n : ℕ, 0 < n ∧ oppositeColumnCapacity n p < ε) :
    conformalDimension < p := by
  obtain ⟨n,H,r,q,hn,hH,hRange,hmin,hq,hqp,hr,hweight,hsym,hw⟩ :=
    exists_equilibrium_corner_weights hp hsmall
  obtain ⟨F⟩ := nonempty_blockBumpSystem hp hH hRange hmin r hr hw
  let θ := weightedCarpetMetric hn F hr
  have hqs : IsQuasisymmetricIdentity dCarpet θ :=
    weightedCarpetMetric_isQuasisymmetricIdentity hn F hr (fun i ↦ (hsym i).1) (fun i ↦ (hsym i).2)
  have hq₀ : 0 < q := zero_lt_one.trans hq
  have hreg : HasAhlforsRegularMeasure θ q :=
    weightedCarpetMetric_hasAhlforsRegularMeasure hn F hr (fun i ↦ (hsym i).1)
      (fun i ↦ (hsym i).2) hq₀ hweight hqs
  have hB : BddBelow admissibleExponents := ⟨0,fun _ hu ↦ hu.1.le⟩
  have hqmem : q ∈ admissibleExponents := by
    change 0 < q ∧ ∃ θ' : MetricSpace Carpet,
      IsQuasisymmetricIdentity dCarpet θ' ∧ HasAhlforsRegularMeasure θ' q
    exact ⟨hq₀,θ,hqs,hreg⟩
  exact (csInf_le hB hqmem).trans_lt hqp

theorem exists_uniform_positive_capacity_at_conformalDimension (hp : 1 < conformalDimension) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, 0 < n → κ ≤ oppositeColumnCapacity n conformalDimension := by
  by_contra! h
  exact (lt_irrefl conformalDimension) (conformalDimension_lt_of_capacity_vanishes hp h)

theorem attaining_exponent_has_uniform_positive_capacity {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (hreg : HasAhlforsRegularMeasure θ conformalDimension) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ n : ℕ, 0 < n → κ ≤ oppositeColumnCapacity n conformalDimension :=
  exists_uniform_positive_capacity_at_conformalDimension (attaining_exponent_mem_Ioo hθ hreg).1

end AttainmentCarpet
