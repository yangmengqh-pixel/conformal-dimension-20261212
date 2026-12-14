module

public import AttainmentCarpet.CarpetEnergyLimit
public import AttainmentCarpet.NormalizedDensityLimits
public import AttainmentCarpet.SubcellEnergyMeasure
import Mathlib.Tactic.Positivity

/-!
# Fine equilibrium networks on the positive-density cells

Select original minimizing networks and rescale their internal midpoint
energies on the chosen cells. The resulting weak limit is regular in the
limiting metric. The voltage and stream limits require the separate
oscillation estimates.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]
local notation "topologyIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topologyIn[θ]

private theorem electrode_energy_cast {n m : ℕ} (e : n = m) (p : ℝ)
    {h : Vertex m → ℝ} (hh : HasElectrodeValues h) (hr : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    (he : voltageEnergy p h = oppositeColumnCapacity m p) :
    HasElectrodeValues (fun a ↦ h (cast (congrArg Vertex e) a)) ∧
      (∀ a, h (cast (congrArg Vertex e) a) ∈ Icc (0 : ℝ) 1) ∧
      voltageEnergy p (fun a ↦ h (cast (congrArg Vertex e) a)) = oppositeColumnCapacity n p := by
  subst m
  exact ⟨hh, hr, he⟩

private theorem edgeEnergyFiniteMeasure_depth_cast {θ : MetricSpace Carpet} {n m : ℕ}
    (e : n = m) (p : ℝ) (h : Vertex m → ℝ) :
    @edgeEnergyFiniteMeasure Carpet borelIn[θ] n p
      (fun a ↦ h (cast (congrArg Vertex e) a)) edgeMidpointInCarpet =
      @edgeEnergyFiniteMeasure Carpet borelIn[θ] m p h edgeMidpointInCarpet := by
  subst m
  rfl

/-- Under a uniform positive capacity bound, the rescaled internal energies
of minimizing networks converge along the positive-density cells to an
Ahlfors regular measure in the limiting quasisymmetric metric. -/
theorem exists_equilibriumCell_energy_limits {θ : MetricSpace Carpet} {p a : ℝ}
    (hp : 1 < p) (ha : 0 < a) (hθ : IsQuasisymmetricIdentity dCarpet θ)
    (hreg : HasAhlforsRegularMeasure θ p)
    (hcap : ∀ n : ℕ, 0 < n → a ≤ oppositeColumnCapacity n p) :
    letI : TopologicalSpace Carpet := topologyIn[dCarpet]
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    letI : BorelSpace Carpet := ⟨rfl⟩
    ∃ (θ₀ : MetricSpace Carpet) (ν : FiniteMeasure Carpet) (k m : ℕ → ℕ)
      (A : ∀ j, Vertex (k j)) (H : ∀ j, Vertex (k j + m j) → ℝ) (c M : ℝ),
      (∀ j, j ≤ k j ∧ j ≤ m j) ∧ StrictMono (fun j ↦ k j + m j) ∧
      IsQuasisymmetricIdentity dCarpet θ₀ ∧ diamIn[θ₀] (univ : Set Carpet) = 1 ∧
      (∀ j, HasElectrodeValues (H j) ∧ (∀ b, H j b ∈ Icc 0 1) ∧
        voltageEnergy p (H j) = oppositeColumnCapacity (k j + m j) p) ∧
      TendstoUniformly (fun j (u : Carpet × Carpet) ↦
        distIn[θ] (gridMapOnCarpet (A j) u.1) (gridMapOnCarpet (A j) u.2) /
          diamIn[θ] (gridCellInCarpet (A j))) (fun u ↦ distIn[θ₀] u.1 u.2) atTop ∧
      Tendsto (fun j ↦ edgeEnergyFiniteMeasure p
        (fun b ↦ H j (subcellVertex (A j) b) / diamIn[θ] (gridCellInCarpet (A j)))
        edgeMidpointInCarpet) atTop (𝓝 ν) ∧
      0 < c ∧ 0 < M ∧ (∀ x r, 0 < r → r ≤ 1 →
        ENNReal.ofReal (c * r ^ p) ≤ (ν : Measure Carpet) (ballIn[θ₀] x r) ∧
        (ν : Measure Carpet) (ballIn[θ₀] x r) ≤ ENNReal.ofReal (M * r ^ p)) := by
  let d : MetricSpace Carpet := dCarpet
  let : TopologicalSpace Carpet := topologyIn[d]
  let : MeasurableSpace Carpet := borelIn[d]
  let : BorelSpace Carpet := ⟨rfl⟩
  have hp₀ : 0 ≤ p := zero_le_one.trans hp.le
  obtain ⟨σ, τ, C, h, ψ, _, hC, hball, hh, hψ, hweak, hsing⟩ :=
    exists_carpetEnergyLimit_not_singular hp ha hθ hreg hcap
  obtain ⟨θ₀, σ₀, τ₀, k, A, E, σj, τj, a₀, b₀, c₀, M₀, hk, hqs, hdiam, hE, _, _,
    herror, hd, hrepr, _, hτ, ha₀, hlo, hhi, hc₀, hM₀, hreg₀⟩ :=
    exists_normalized_densityCell_limits_of_not_singular hp₀ hC hθ σ τ.val τ.property hsing hball
  obtain ⟨_, _, K, _, hK, hcell⟩ := exists_gridCell_measure_diam_bounds hp₀ hC hθ σ hball
  obtain ⟨_, _, _, hinner⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  have hD (j : ℕ) : 0 < diamIn[θ] (gridCellInCarpet (A j)) := (hinner (k j) (A j)).1
  have hMass (j : ℕ) : normalizedGridMeasure σ p (A j) univ ≤ ENNReal.ofReal K :=
    normalizedGridMeasure_mass_le_of_mass_le hθ σ hK.le (A j) (hD j) (hcell (A j)).2
  have hboundary := tendsto_normalized_perimeter_mass_zero hθ σ τ.val p k A hE hMass
    (fun j ↦ (herror j).le)
  let μj (j : ℕ) := @edgeEnergyFiniteMeasure Carpet borelIn[θ] (ψ j + 1) p (h (ψ j)) edgeMidpointInCarpet
  obtain ⟨φ, hφ, hdepth, happrox⟩ := exists_normalizedInteriorGrid_weakApproximation
    hθ (μ := τ) (μj := μj) hweak p k A hD τj τ₀ (fun j ↦ (hrepr j).2) hτ hboundary
  have hfull (j : ℕ) : k j + j ≤ ψ (φ j) + 1 :=
    (hdepth j).trans ((hψ.id_le (φ j)).trans (Nat.le_succ _))
  let m (j : ℕ) := ψ (φ j) + 1 - k j
  have hm (j : ℕ) : j ≤ m j := by
    have h := hfull j
    dsimp only [m]
    omega
  have hEq (j : ℕ) : k j + m j = ψ (φ j) + 1 := Nat.add_sub_of_le (by have h := hfull j; omega)
  let H (j : ℕ) (b : Vertex (k j + m j)) :=
    h (ψ (φ j)) (cast (congrArg Vertex (hEq j)) b)
  have hH (j : ℕ) : HasElectrodeValues (H j) ∧ (∀ b, H j b ∈ Icc 0 1) ∧
      voltageEnergy p (H j) = oppositeColumnCapacity (k j + m j) p :=
    electrode_energy_cast (hEq j) p (hh (ψ (φ j))).1 (hh (ψ (φ j))).2.1 (hh (ψ (φ j))).2.2
  have hmono : StrictMono (fun j ↦ k j + m j) := by
    intro i j hij
    change k i + m i < k j + m j
    rw [hEq i, hEq j]
    exact Nat.succ_lt_succ (hψ (hφ hij))
  have hrestrict (j : ℕ) :
      normalizedInteriorGridFiniteMeasure hθ (μj (φ j)) p (A j) (hD j) =
        edgeEnergyFiniteMeasure p
          (fun b ↦ H j (subcellVertex (A j) b) / diamIn[θ] (gridCellInCarpet (A j)))
          edgeMidpointInCarpet := by
    rw [← normalizedInteriorGridFiniteMeasure_edgeEnergy hθ p (A j) (hD j) (H j)]
    rw [show @edgeEnergyFiniteMeasure Carpet borelIn[θ] (k j + m j) p (H j) edgeMidpointInCarpet =
      μj (φ j) from edgeEnergyFiniteMeasure_depth_cast (θ := θ) (hEq j) p (h (ψ (φ j)))]
  refine ⟨θ₀, τ₀, k, m, A, H, (a₀ : ℝ) * c₀, 1 + (b₀ : ℝ) * M₀,
    fun j ↦ ⟨hk j, hm j⟩, hmono, hqs, hdiam, hH, hd, ?_, ?_, ?_, ?_⟩
  · simpa only [hrestrict] using happrox
  · exact mul_pos (NNReal.coe_pos.mpr ha₀) hc₀
  · exact add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg b₀.coe_nonneg hM₀.le)
  · intro x r hr hr₁
    let S := ballIn[θ₀] x r
    obtain ⟨hlo₀, hhi₀⟩ := hreg₀ x r hr hr₁
    constructor
    · calc
        _ = (a₀ : ℝ≥0∞) * ENNReal.ofReal (c₀ * r ^ p) := by
          rw [mul_assoc, ENNReal.ofReal_mul a₀.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        _ ≤ (a₀ • (σ₀ : Measure Carpet)) S := mul_le_mul' le_rfl hlo₀
        _ ≤ _ := Measure.le_iff'.mp hlo _
    · calc
        _ ≤ (b₀ • (σ₀ : Measure Carpet)) S := Measure.le_iff'.mp hhi _
        _ ≤ (b₀ : ℝ≥0∞) * ENNReal.ofReal (M₀ * r ^ p) := mul_le_mul' le_rfl hhi₀
        _ = ENNReal.ofReal (((b₀ : ℝ) * M₀) * r ^ p) := by
          rw [mul_assoc, ENNReal.ofReal_mul b₀.coe_nonneg, ENNReal.ofReal_coe_nnreal]
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one)
          (Real.rpow_nonneg hr.le _))

end AttainmentCarpet
