module

public import AttainmentCarpet.EnergyNonSingularity
public import AttainmentCarpet.SampleEnergy

/-!
# A non-singular weak limit on the carpet

Apply the energy-limit argument to the exact side networks, with masses
placed at midpoints on the standard carpet.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)

/-- In an Ahlfors regular quasisymmetric metric, a uniform positive lower
bound for the finite capacities gives a weak limit of minimizing energy
measures with a nonzero component absolutely continuous with respect to the
regular measure. The minimizers retain their voltage normalization. -/
theorem exists_carpetEnergyLimit_not_singular {θ : MetricSpace Carpet} {p a : ℝ}
    (hp : 1 < p) (ha : 0 < a) (hθ : IsQuasisymmetricIdentity dCarpet θ)
    (hreg : HasAhlforsRegularMeasure θ p)
    (hcap : ∀ n : ℕ, 0 < n → a ≤ oppositeColumnCapacity n p) :
    letI : MetricSpace Carpet := θ
    letI : PseudoMetricSpace Carpet := θ.toPseudoMetricSpace
    letI : TopologicalSpace Carpet := θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    letI : MeasurableSpace Carpet := borel Carpet
    letI : BorelSpace Carpet := ⟨rfl⟩
    ∃ (σ : Measure Carpet) (ν : FiniteMeasure Carpet) (C : ℝ)
      (h : ∀ j, Vertex (j + 1) → ℝ) (φ : ℕ → ℕ),
      σ.OuterRegular ∧ 1 ≤ C ∧
      (∀ x : Carpet, ∀ r : ℝ, 0 < r → r ≤ Metric.diam (univ : Set Carpet) →
        ENNReal.ofReal (C⁻¹ * r ^ p) ≤ σ (Metric.ball x r) ∧
          σ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ p)) ∧
      (∀ j, HasElectrodeValues (h j) ∧ (∀ b, h j b ∈ Icc 0 1) ∧
        voltageEnergy p (h j) = oppositeColumnCapacity (j + 1) p) ∧
      StrictMono φ ∧
      Tendsto (fun j ↦ edgeEnergyFiniteMeasure p (h (φ j)) edgeMidpointInCarpet) atTop (𝓝 ν) ∧
      ¬ σ ⟂ₘ (ν : Measure Carpet) := by
  classical
  let d : MetricSpace Carpet := dCarpet
  have hBase : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  have hCompact := @IsQuasisymmetricIdentity.isCompact Carpet d θ hθ univ
    (@isCompact_univ Carpet d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace hBase)
  let : MetricSpace Carpet := θ
  let : PseudoMetricSpace Carpet := θ.toPseudoMetricSpace
  let : TopologicalSpace Carpet := θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : MeasurableSpace Carpet := borel Carpet
  let : BorelSpace Carpet := ⟨rfl⟩
  let : CompactSpace Carpet := isCompact_univ_iff.mp hCompact
  have hpoints (j : ℕ) (b : Vertex (j + 1)) : ∃ x, x ∈ gridCellInCarpet b := by
    obtain ⟨x, _, hx, _⟩ := euclidean_cell_interior_ball b
    exact ⟨x, hx⟩
  choose y hy using hpoints
  let : Nonempty Carpet := ⟨y 0 (cornerVertex 1)⟩
  obtain ⟨σ, hσ, C, hC, hball⟩ := hreg
  let : σ.OuterRegular := hσ
  have hp₀ : 0 ≤ p := zero_le_one.trans hp.le
  choose h hh hrange hval using
    (fun j : ℕ ↦ exists_voltageEnergy_minimizer (Nat.succ_pos j) hp₀)
  obtain ⟨L, k, f, hL, hf, helec⟩ := exists_uniform_lipschitz_electrode_samples hθ
  obtain ⟨F, hF, henergy⟩ := exists_sampled_energy_uniformly_bounded hp.le hL hθ
    (show HasAhlforsRegularMeasure θ p from ⟨σ, hσ, C, hC, hball⟩)
  obtain ⟨K, hK, hlocal⟩ := exists_local_sampled_energy_measure_bound
    hp.le hL (zero_lt_one.trans_le hC) hθ σ (fun x r hr hrD ↦ (hball x r hr hrD).1)
  let tests (j : ℕ) (b : Vertex (j + 1)) := f (y j b)
  have htestElec : ∀ᶠ j in atTop, HasElectrodeValues (tests j) := by
    filter_upwards [eventually_ge_atTop k] with j hj
    exact helec (hj.trans (Nat.le_succ j)) (y j) (hy j)
  have hmin (j : ℕ) (g : Vertex (j + 1) → ℝ) (hg : HasElectrodeValues g) :
      voltageEnergy p (h j) ≤ voltageEnergy p g :=
    (hval j).le.trans (oppositeColumnCapacity_le_energy hg)
  have htest (j : ℕ) : voltageEnergy p (tests j) ≤ F :=
    henergy (j + 1) f (y j) (hy j) hf
  have hbounds : ∀ᶠ j in atTop, a ≤ voltageEnergy p (h j) ∧ voltageEnergy p (h j) ≤ F := by
    filter_upwards [htestElec] with j hj
    exact ⟨(hcap _ (Nat.succ_pos j)).trans (hval j).ge, (hmin j (tests j) hj).trans (htest j)⟩
  obtain ⟨ν, φ, hφ, hweak, hsing⟩ := exists_weak_energyLimit_not_singular
    σ hp ha hF hF hK h tests (fun _ ↦ edgeMidpointInCarpet)
    (Eventually.of_forall hh) htestElec (Eventually.of_forall hmin) hbounds
    (Eventually.of_forall htest) (by
      intro δ hδ V W hbuf
      obtain ⟨m, hm⟩ := hlocal δ hδ
      filter_upwards [eventually_ge_atTop m] with j hj
      let x : ↥(edges (j + 1)) → Carpet := edgeMidpointInCarpet
      exact hm (j + 1) (hj.trans (Nat.le_succ j)) f (y j) (hy j) hf
        (edgesAtPoints x V) (edgesAtPoints_subset x V) V W hbuf
        (fun e he ↦ ((mem_edgesAtPoints x).mp he).choose_spec))
  exact ⟨σ, ν, C, h, φ, hσ, hC, hball, fun j ↦ ⟨hh j, hrange j, hval j⟩, hφ, hweak, hsing⟩

end AttainmentCarpet
