module

public import AttainmentCarpet.EquilibriumArea
public import AttainmentCarpet.InteriorOscillation
public import AttainmentCarpet.FiniteFibres

/-!
# An interior voltage–stream profile from the equilibrium networks

The same limit and limiting energy measure satisfy the area inequality
and the quantitative lightness estimate on the inner model cell.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]

/-- Original networks, rescalings and convergence for the same interior profile. -/
structure EquilibriumInteriorArrays (θ θ₀ : MetricSpace Carpet) [MeasurableSpace Carpet] [BorelSpace Carpet]
    (ν : FiniteMeasure Carpet) (p : ℝ) (Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ) where
  k : ℕ → ℕ
  m : ℕ → ℕ
  A : ∀ j, Vertex (k j)
  H : ∀ j, Vertex (k j+m j) → ℝ
  S : ℕ → ℕ → ℕ → ℝ
  voltageCenter : ℕ → ℝ
  streamCenter : ℕ → ℝ
  depth : ∀ j, j ≤ k j ∧ j ≤ m j
  positiveDepth : ∀ j, 0 < k j+m j
  wholeState : ∀ j, HasElectrodeValues (H j) ∧ (∀ b, H j b ∈ Icc 0 1) ∧
    voltageEnergy p (H j) = oppositeColumnCapacity (k j+m j) p ∧
    IsGridStream (fun e ↦ signedPower p (H j e.2 - H j e.1)) (S j) ∧
    S j 0 0 = 0 ∧ S j 0 (3 ^ (k j + m j)) = voltageEnergy p (H j) ∧
    MonotoneOn (S j 0) (Iic (3 ^ (k j + m j))) ∧
    MonotoneOn (S j (3 ^ (k j + m j))) (Iic (3 ^ (k j + m j)))
  metricConvergence : TendstoUniformly (fun j (u : Carpet × Carpet) ↦
      distIn[θ] (gridMapOnCarpet (A j) u.1) (gridMapOnCarpet (A j) u.2) /
        diamIn[θ] (gridCellInCarpet (A j))) (fun u ↦ distIn[θ₀] u.1 u.2) atTop
  energyConvergence : Tendsto (fun j ↦
    edgeEnergyFiniteMeasure p (modelVoltage (θ := θ) (A j) (H j)) edgeMidpointInCarpet) atTop (𝓝 ν)
  incidentConvergence : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop,
    ∀ (x : gridCellInCarpet interiorModelCell) (u : Vertex (m j)), x.val ∈ gridCellInCarpet u →
      ∀ {i a : ℕ}, i ≤ 1 → a ≤ 1 →
        let t := diamIn[θ] (gridCellInCarpet (A j))
        let g (v : Vertex (m j)) := (H j (subcellVertex (A j) v) - voltageCenter j) / t
        let F (i a : ℕ) :=
          (S j (3 ^ (m j) * gridIndex (A j) 0 + i) (3 ^ (m j) * gridIndex (A j) 1 + a)
            - streamCenter j) / t ^ (p-1)
        dist (Φ x) (incidentValue g F u i a) < ε

theorem exists_equilibrium_interior_profile_with_arrays {θ : MetricSpace Carpet} {p κ : ℝ}
    (hp : 1 < p) (hp₂ : p < 2) (hκ : 0 < κ) (hθ : IsQuasisymmetricIdentity dCarpet θ)
    (hreg : HasAhlforsRegularMeasure θ p)
    (hcap : ∀ n : ℕ, 0 < n → κ ≤ oppositeColumnCapacity n p) :
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    letI : BorelSpace Carpet := ⟨rfl⟩
    ∃ (θ₀ : MetricSpace Carpet) (ν : FiniteMeasure Carpet) (Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ)
      (c M L D T : ℝ),
      IsQuasisymmetricIdentity dCarpet θ₀ ∧ diamIn[θ₀] (univ : Set Carpet) = 1 ∧ Continuous Φ ∧
      0 < c ∧ 0 < M ∧ 0 < L ∧ 0 < D ∧ 0 < T ∧
      (∀ x r, 0 < r → r ≤ 1 → ENNReal.ofReal (c * r ^ p) ≤ (ν : Measure Carpet) (ballIn[θ₀] x r) ∧
        (ν : Measure Carpet) (ballIn[θ₀] x r) ≤ ENNReal.ofReal (M * r ^ p)) ∧
      (∀ x y, |(Φ y).1 - (Φ x).1| ≤ L * distIn[θ₀] x.val y.val ∧
        |(Φ y).2 - (Φ x).2| ≤ D * distIn[θ₀] x.val y.val ^ (p - 1)) ∧
      (∀ (E : Set Carpet), E ⊆ gridCellInCarpet (interiorGrandchild interiorModelCell) →
        IsCompact E → IsPreconnected E →
        diamIn[θ₀] E ≤ T * Metric.diam ((Prod.fst ∘ Φ) '' {x | x.val ∈ E})) ∧
      (∀ (K : Set Carpet), IsCompact K → (hK : K ⊆ gridCellInterior interiorModelCell) →
        ∀ {a b d e : ℝ},
          (∀ x (hx : x ∈ K), Φ ⟨x, gridCellInterior_subset _ (hK hx)⟩ ∈ Icc a b ×ˢ Icc d e) →
          (ν : Measure Carpet) K ≤ volume (Icc a b ×ˢ Icc d e)) ∧
      Nonempty (EquilibriumInteriorArrays θ θ₀ ν p Φ) := by
  let : MeasurableSpace Carpet := borelIn[dCarpet]
  let : BorelSpace Carpet := ⟨rfl⟩
  obtain ⟨θ₀,ν,k,m,A,H,S,x₀,Φ,c,M,L,D,hdepth,_,hθ₀,hdiam,hH,hmetric,hweak,hc,hM,hν,hΦ,hL,hD,hHolder,hconv⟩ :=
    exists_equilibrium_incident_limits hp hκ hθ hreg hcap
  have hN (j : ℕ) : 0 < k j + m j := by
    by_contra! h
    let a := leftPortVertex (k j + m j) ⟨0, grid_width_pos _⟩
    have h₀ := (hH j).1.1 a rfl
    have h₁ := (hH j).1.2 a (by
      change 0 + 1 = 3 ^ (k j + m j)
      have he : k j + m j = 0 := by omega
      rw [he, pow_zero, zero_add])
    exact zero_ne_one (h₀.symm.trans h₁)
  let c₀ (j : ℕ) := H j (subcellVertex (A j) (sampleCell (m j) x₀.val))
  let s₀ (j : ℕ) := S j (3 ^ (m j) * gridIndex (A j) 0 + gridIndex (sampleCell (m j) x₀.val) 0)
    (3 ^ (m j) * gridIndex (A j) 1 + gridIndex (sampleCell (m j) x₀.val) 1)
  let t (j : ℕ) := diamIn[θ] (gridCellInCarpet (A j))
  let g (j : ℕ) (u : Vertex (m j)) := (H j (subcellVertex (A j) u) - c₀ j) / t j
  let F (j i a : ℕ) :=
    (S j (3 ^ (m j) * gridIndex (A j) 0 + i) (3 ^ (m j) * gridIndex (A j) 1 + a) - s₀ j) / t j ^ (p - 1)
  have hconv' (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop,
      ∀ (x : gridCellInCarpet interiorModelCell) (u : Vertex (m j)), x.val ∈ gridCellInCarpet u →
        ∀ {i a : ℕ}, i ≤ 1 → a ≤ 1 → dist (Φ x) (incidentValue (g j) (F j) u i a) < ε := by
    filter_upwards [hconv ε hε] with j hj
    intro x u hu i a hi ha
    simpa only [incidentValue, modelVoltage, modelStream, Prod.mk_sub_mk, add_zero, g, F, t, c₀, s₀, sub_div]
      using hj x u hu hi ha
  have hslabConv (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop,
      ∀ (x : gridCellInCarpet interiorModelCell) (u : Vertex (m j)), x.val ∈ gridCellInCarpet u →
        |g j u - (Φ x).1| < ε := by
    filter_upwards [hconv' ε hε] with j hj
    intro x u hu
    have h := hj x u hu (i := 0) (a := 0) (by decide) (by decide)
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq] at h
    rw [abs_sub_comm]
    exact h.1
  have hmin (j : ℕ) (G : Vertex (k j + m j) → ℝ) (hG : HasElectrodeValues G) :
      voltageEnergy p (H j) ≤ voltageEnergy p G := by
    rw [(hH j).2.2.1]
    exact oppositeColumnCapacity_le_energy hG
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono (fun j ↦ (hdepth j).2) tendsto_id
  obtain ⟨K,hK,hslab⟩ := exists_measurable_slab_window_bound hθ hθ₀ hp hM.le hreg
    k m A H c₀ hm (fun j ↦ ⟨(hH j).1,hmin j⟩) interiorModelCell (Prod.fst ∘ Φ) hweak
    (fun x r hr hr' ↦ (hν x r hr hr').2) hslabConv
  obtain ⟨T,hT,hlight⟩ := exists_interior_voltage_diam_bound hθ₀ hdiam hp hp₂ hc hK.le hL.le
    (Prod.fst ∘ Φ) (continuous_fst.comp hΦ)
    (fun x y ↦ by rw [@dist_comm Carpet pMetric[θ₀] x.val y.val]; exact (hHolder y x).1)
    (ν : Measure Carpet) (fun x r hr hr' ↦ (hν x r hr hr').1) hslab
  refine ⟨θ₀,ν,Φ,c,M,L,D,T,hθ₀,hdiam,hΦ,hc,hM,hL,hD,hT,hν,hHolder,fun E ↦ @hlight E,?_,?_⟩
  · have hD₀ (j : ℕ) : S j 0 0 ≤ S j 0 (3 ^ (k j + m j)) := by
      rw [(hH j).2.2.2.2.1, (hH j).2.2.2.2.2.1, (hH j).2.2.1]
      exact hκ.le.trans (hcap _ (hN j))
    intro K' hK' hK'B a b d e hbox
    exact measure_compact_le_rectangle_area_of_equilibrium_arrays hθ hp k m A H S c₀ s₀ hN
      (fun j ↦ ⟨(hH j).1,(hH j).2.1,(hH j).2.2.2.1,hD₀ j⟩) interiorModelCell Φ hΦ
      hweak hconv' hK' hK'B hbox
  · exact ⟨⟨k,m,A,H,S,c₀,s₀,hdepth,hN,hH,hmetric,hweak,hconv'⟩⟩

theorem exists_equilibrium_interior_profile {θ : MetricSpace Carpet} {p κ : ℝ}
    (hp : 1 < p) (hp₂ : p < 2) (hκ : 0 < κ) (hθ : IsQuasisymmetricIdentity dCarpet θ)
    (hreg : HasAhlforsRegularMeasure θ p)
    (hcap : ∀ n : ℕ, 0 < n → κ ≤ oppositeColumnCapacity n p) :
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    ∃ (θ₀ : MetricSpace Carpet) (ν : FiniteMeasure Carpet) (Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ)
      (c M L D T : ℝ),
      IsQuasisymmetricIdentity dCarpet θ₀ ∧ diamIn[θ₀] (univ : Set Carpet) = 1 ∧ Continuous Φ ∧
      0 < c ∧ 0 < M ∧ 0 < L ∧ 0 < D ∧ 0 < T ∧
      (∀ x r, 0 < r → r ≤ 1 → ENNReal.ofReal (c * r ^ p) ≤ (ν : Measure Carpet) (ballIn[θ₀] x r) ∧
        (ν : Measure Carpet) (ballIn[θ₀] x r) ≤ ENNReal.ofReal (M * r ^ p)) ∧
      (∀ x y, |(Φ y).1 - (Φ x).1| ≤ L * distIn[θ₀] x.val y.val ∧
        |(Φ y).2 - (Φ x).2| ≤ D * distIn[θ₀] x.val y.val ^ (p - 1)) ∧
      (∀ (E : Set Carpet), E ⊆ gridCellInCarpet (interiorGrandchild interiorModelCell) →
        IsCompact E → IsPreconnected E →
        diamIn[θ₀] E ≤ T * Metric.diam ((Prod.fst ∘ Φ) '' {x | x.val ∈ E})) ∧
      ∀ (K : Set Carpet), IsCompact K → (hK : K ⊆ gridCellInterior interiorModelCell) →
        ∀ {a b d e : ℝ},
          (∀ x (hx : x ∈ K), Φ ⟨x, gridCellInterior_subset _ (hK hx)⟩ ∈ Icc a b ×ˢ Icc d e) →
          (ν : Measure Carpet) K ≤ volume (Icc a b ×ˢ Icc d e) := by
  obtain ⟨θ₀,ν,Φ,c,M,L,D,T,hθ₀,hdiam,hΦ,hc,hM,hL,hD,hT,hν,hHolder,hlight,harea,_⟩ :=
    exists_equilibrium_interior_profile_with_arrays hp hp₂ hκ hθ hreg hcap
  exact ⟨θ₀,ν,Φ,c,M,L,D,T,hθ₀,hdiam,hΦ,hc,hM,hL,hD,hT,hν,hHolder,hlight,harea⟩

end AttainmentCarpet
