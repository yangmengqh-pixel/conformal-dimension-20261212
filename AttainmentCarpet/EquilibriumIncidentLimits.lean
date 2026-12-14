module

public import AttainmentCarpet.EquilibriumCellLimits
public import AttainmentCarpet.LimitHolder

/-!
# Actual equilibrium voltage and stream limits on a compact interior cell

The metric, midpoint measures, voltage labels and all incident stream
labels use a common subsequence of the original minimizing networks.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]
local notation "borelIn[" θ "]" =>
  @borel Carpet (@UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ]))

/-- Voltage pulled back to a model cell and divided by its diameter. -/
@[expose] noncomputable def modelVoltage {θ : MetricSpace Carpet} {k m : ℕ}
    (A : Vertex k) (H : Vertex (k + m) → ℝ) (u : Vertex m) : ℝ :=
  H (subcellVertex A u) / diamIn[θ] (gridCellInCarpet A)

/-- Stream pulled back to a model cell with its inherited exterior wedges. -/
@[expose] noncomputable def modelStream {θ : MetricSpace Carpet} {k : ℕ} (m : ℕ)
    (A : Vertex k) (p : ℝ) (S : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ :=
  S (3 ^ m * gridIndex A 0 + i) (3 ^ m * gridIndex A 1 + j) / diamIn[θ] (gridCellInCarpet A) ^ (p - 1)

theorem exists_equilibrium_incident_limits {θ : MetricSpace Carpet} {p κ : ℝ}
    (hp : 1 < p) (hκ : 0 < κ) (hθ : IsQuasisymmetricIdentity dCarpet θ)
    (hreg : HasAhlforsRegularMeasure θ p)
    (hcap : ∀ n : ℕ, 0 < n → κ ≤ oppositeColumnCapacity n p) :
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    letI : BorelSpace Carpet := ⟨rfl⟩
    ∃ (θ₀ : MetricSpace Carpet) (ν : FiniteMeasure Carpet) (k m : ℕ → ℕ)
      (A : ∀ j, Vertex (k j)) (H : ∀ j, Vertex (k j + m j) → ℝ) (S : ℕ → ℕ → ℕ → ℝ)
      (x₀ : gridCellInCarpet interiorModelCell) (Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ)
      (c M C D : ℝ),
      (∀ j, j ≤ k j ∧ j ≤ m j) ∧ StrictMono (fun j ↦ k j + m j) ∧
      IsQuasisymmetricIdentity dCarpet θ₀ ∧ diamIn[θ₀] (univ : Set Carpet) = 1 ∧
      (∀ j, HasElectrodeValues (H j) ∧ (∀ b, H j b ∈ Icc 0 1) ∧
        voltageEnergy p (H j) = oppositeColumnCapacity (k j + m j) p ∧
        IsGridStream (fun e ↦ signedPower p (H j e.2 - H j e.1)) (S j) ∧
        S j 0 0 = 0 ∧ S j 0 (3 ^ (k j + m j)) = voltageEnergy p (H j) ∧
        MonotoneOn (S j 0) (Iic (3 ^ (k j + m j))) ∧
        MonotoneOn (S j (3 ^ (k j + m j))) (Iic (3 ^ (k j + m j)))) ∧
      TendstoUniformly (fun j (u : Carpet × Carpet) ↦
        distIn[θ] (gridMapOnCarpet (A j) u.1) (gridMapOnCarpet (A j) u.2) /
          diamIn[θ] (gridCellInCarpet (A j))) (fun u ↦ distIn[θ₀] u.1 u.2) atTop ∧
      Tendsto (fun j ↦ edgeEnergyFiniteMeasure p (modelVoltage (θ := θ) (A j) (H j)) edgeMidpointInCarpet)
        atTop (𝓝 ν) ∧
      0 < c ∧ 0 < M ∧ (∀ x r, 0 < r → r ≤ 1 →
        ENNReal.ofReal (c * r ^ p) ≤ (ν : Measure Carpet) (ballIn[θ₀] x r) ∧
        (ν : Measure Carpet) (ballIn[θ₀] x r) ≤ ENNReal.ofReal (M * r ^ p)) ∧
      Continuous Φ ∧ 0 < C ∧ 0 < D ∧ (∀ x y,
        |(Φ y).1 - (Φ x).1| ≤ C * distIn[θ₀] x.val y.val ∧
        |(Φ y).2 - (Φ x).2| ≤ D * distIn[θ₀] x.val y.val ^ (p-1)) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ (x : gridCellInCarpet interiorModelCell) (u : Vertex (m j)),
        x.val ∈ gridCellInCarpet u → ∀ {i l : ℕ}, i ≤ 1 → l ≤ 1 →
        let V := incidentValue (modelVoltage (θ := θ) (A j) (H j)) (modelStream (θ := θ) (m j) (A j) p (S j))
        dist (Φ x) (V u i l - V (sampleCell (m j) x₀.val) 0 0) < ε := by
  let : MeasurableSpace Carpet := borelIn[dCarpet]
  let : BorelSpace Carpet := ⟨rfl⟩
  obtain ⟨θ₀, ν, k, m, A, H, c, M, hdepth, hmono, hθ₀, hdiam, hH, hu, hweak, hc, hM, hν⟩ :=
    exists_equilibriumCell_energy_limits hp hκ hθ hreg hcap
  have hpos (j : ℕ) : 0 < k j + m j := by
    by_contra! h
    let a := leftPortVertex (k j + m j) ⟨0, grid_width_pos _⟩
    have h₀ := (hH j).1.1 a rfl
    have h₁ := (hH j).1.2 a (by
      change 0 + 1 = 3 ^ (k j + m j)
      have he : k j + m j = 0 := by omega
      rw [he, pow_zero, zero_add])
    exact zero_ne_one (h₀.symm.trans h₁)
  have hmin (j : ℕ) (g : Vertex (k j + m j) → ℝ) (hg : HasElectrodeValues g) :
      voltageEnergy p (H j) ≤ voltageEnergy p g := by
    rw [(hH j).2.2]
    exact oppositeColumnCapacity_le_energy hg
  have hs (j : ℕ) := exists_normalized_voltage_stream (hpos j) hp (hH j).1 (hH j).2.1 (hmin j)
  choose S hS hS₀ hS₁ hSL hSR using hs
  have hm : Tendsto m atTop atTop := tendsto_atTop_mono (fun j ↦ (hdepth j).2) tendsto_id
  obtain ⟨C₀, D₀, hC₀, hD₀, hosc⟩ := exists_eventually_fixedScale_oscillation hθ hθ₀ hp hκ hM.le hreg hcap
    k m A H S (fun _ ↦ 0) (fun _ ↦ 0) hm
    (fun j ↦ ⟨(hH j).1, (hH j).2.1, hmin j, hS j⟩) (fun x r hr hr' ↦ (hν x r hr hr').2) hweak
  let g (j : ℕ) := modelVoltage (θ := θ) (A j) (H j)
  let s (j : ℕ) := modelStream (θ := θ) (m j) (A j) p (S j)
  simp only [sub_zero] at hosc
  obtain ⟨x₀, φ, Φ, hφ, hΦ, hscale, hinc⟩ := exists_uniform_incident_subseq_on_cell
    hθ₀ hp interiorModelCell interiorModelCell_buffer m g s hosc
  obtain ⟨C, D, hC, hD, hHolder⟩ := exists_limit_Holder_of_triadic_bounds hθ₀ (sub_pos.mpr hp)
    hC₀.le hD₀.le (isCompact_gridCellInCarpet interiorModelCell) hΦ 6 hscale
  refine ⟨θ₀, ν, k ∘ φ, m ∘ φ, fun j ↦ A (φ j), fun j ↦ H (φ j), S ∘ φ, x₀, Φ, c, M, C, D,
    fun j ↦ ⟨(hφ.id_le j).trans (hdepth (φ j)).1, (hφ.id_le j).trans (hdepth (φ j)).2⟩,
    hmono.comp hφ, hθ₀, hdiam, ?_, ?_, hweak.comp hφ.tendsto_atTop, hc, hM, hν,
    hΦ, hC, hD, hHolder, hinc⟩
  · intro j
    exact ⟨(hH (φ j)).1, (hH (φ j)).2.1, (hH (φ j)).2.2, hS (φ j), hS₀ (φ j), hS₁ (φ j),
      hSL (φ j), hSR (φ j)⟩
  · apply Metric.tendstoUniformly_iff.mpr
    intro ε hε
    exact hφ.tendsto_atTop.eventually (Metric.tendstoUniformly_iff.mp hu ε hε)

end AttainmentCarpet
