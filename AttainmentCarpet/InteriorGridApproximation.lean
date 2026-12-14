module

public import AttainmentCarpet.CellBoundaries
public import AttainmentCarpet.DiagonalApproximation
public import AttainmentCarpet.NormalizedMeasures
public import AttainmentCarpet.RestrictedMeasureLimits
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Positivity

/-!
# Approximation by restrictions to open grid cells

The normalized measures on selected cells admit simultaneous approximants
from the original weakly convergent sequence. A perimeter error tends to
zero along the selection, so the approximants can use only the open part
of each square.
-/

public section

open Filter Function MeasureTheory Set TopologicalSpace
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "topologyIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topologyIn[θ]

/-- Normalize only the mass in the open part of the cell square. -/
@[expose] noncomputable def normalizedInteriorGridFiniteMeasure {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (μ : @FiniteMeasure Carpet borelIn[θ])
    (p : ℝ) {k : ℕ} (a : Vertex k) (hD : 0 < diamIn[θ] (gridCellInCarpet a)) :
    @FiniteMeasure Carpet borelIn[dCarpet] := by
  let : IsFiniteMeasure μ.val := μ.property
  exact ⟨normalizedGridMeasure (μ.val.restrict (gridCellInterior a)) p a,
    normalizedGridMeasure_isFinite hθ _ p a hD⟩

theorem exists_normalizedInteriorGrid_weakLimit {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ)
    {μ : @FiniteMeasure Carpet borelIn[θ]} {μj : ℕ → @FiniteMeasure Carpet borelIn[θ]}
    (hμ : letI : TopologicalSpace Carpet := topologyIn[θ]
      letI : MeasurableSpace Carpet := borelIn[θ]
      letI : BorelSpace Carpet := ⟨rfl⟩
      Tendsto μj atTop (𝓝 μ))
    (p : ℝ) {k : ℕ} (a : Vertex k) (hD : 0 < diamIn[θ] (gridCellInCarpet a)) :
    letI : TopologicalSpace Carpet := topologyIn[dCarpet]
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    letI : BorelSpace Carpet := ⟨rfl⟩
    ∃ (ξ : FiniteMeasure Carpet) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j ↦ normalizedInteriorGridFiniteMeasure hθ (μj (φ j)) p a hD)
        atTop (𝓝 ξ) ∧
      (ξ : Measure Carpet) ≤ normalizedGridMeasure μ.val p a ∧
      normalizedGridMeasure μ.val p a univ - (ξ : Measure Carpet) univ ≤
        μ.val (gridPerimeterInCarpet a) / ENNReal.ofReal (diamIn[θ] (gridCellInCarpet a) ^ p) := by
  let d : MetricSpace Carpet := dCarpet
  let : MetricSpace Carpet := d
  let : PseudoMetricSpace Carpet := pMetric[d]
  let : TopologicalSpace Carpet := topologyIn[d]
  let : MeasurableSpace Carpet := borelIn[d]
  let : BorelSpace Carpet := ⟨rfl⟩
  have hBase : @CompactSpace Carpet topologyIn[d] := isCompact_iff_compactSpace.mp isCompact_carpet
  have hθC : @CompactSpace Carpet topologyIn[θ] := hθ.topology_eq.symm ▸ hBase
  obtain ⟨x, _, _, _⟩ := euclidean_cell_interior_ball a
  have hNE : Nonempty Carpet := ⟨x⟩
  let F := gridMapOnCarpet a
  let A := gridCellInCarpet a
  let U := gridCellInterior a
  let D := diamIn[θ] A
  let factor : ℝ≥0∞ := (ENNReal.ofReal (D ^ p))⁻¹
  let c := factor.toNNReal
  have hfactor : factor ≠ ⊤ :=
    ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hD _)).ne'
  have hc : (c : ℝ≥0∞) = factor := ENNReal.coe_toNNReal hfactor
  have hF : @Continuous Carpet Carpet topologyIn[d] topologyIn[θ] F := by
    rw [hθ.topology_eq]
    exact continuous_gridMapOnCarpet a
  have hFm := measurableEmbedding_gridMapOnCarpet hθ a
  have hU : @IsOpen Carpet topologyIn[θ] U := hθ.topology_eq.symm ▸ isOpen_gridCellInterior a
  have hUm : @MeasurableSet Carpet borelIn[θ] U := by
    let : TopologicalSpace Carpet := topologyIn[θ]
    let : MeasurableSpace Carpet := borelIn[θ]
    let : BorelSpace Carpet := ⟨rfl⟩
    exact hU.measurableSet
  let ξj (i : ℕ) := normalizedInteriorGridFiniteMeasure hθ (μj i) p a hD
  have hpush (i : ℕ) :
      (@FiniteMeasure.map Carpet Carpet borelIn[d] borelIn[θ] (ξj i) F).val ≤ c • (μj i).val := by
    refine Measure.le_iff'.mpr fun S ↦ ?_
    change @Measure.map Carpet Carpet borelIn[d] borelIn[θ] F (ξj i).val S ≤ _
    rw [hFm.map_apply]
    change normalizedGridMeasure ((μj i).val.restrict U) p a (F ⁻¹' S) ≤ _
    rw [normalizedGridMeasure_apply hθ, div_eq_mul_inv, smul_apply, Measure.nnreal_smul_coe_apply, hc]
    exact (mul_le_mul'
      ((Measure.restrict_apply_le _ _).trans (measure_mono (image_preimage_subset F S))) le_rfl).trans_eq
      (mul_comm _ _)
  have hlow (i : ℕ) : (c • (μj i).val) U ≤ (ξj i : Measure Carpet) univ := by
    change _ ≤ normalizedGridMeasure ((μj i).val.restrict U) p a univ
    rw [normalizedGridMeasure_univ hθ, Measure.restrict_apply' hUm,
      inter_eq_right.mpr (gridCellInterior_subset a), smul_apply, Measure.nnreal_smul_coe_apply, hc]
    rw [div_eq_mul_inv, mul_comm]
  have hb : @BorelSpace Carpet topologyIn[θ] borelIn[θ] := by
    let : TopologicalSpace Carpet := topologyIn[θ]
    let : MeasurableSpace Carpet := borelIn[θ]
    exact ⟨rfl⟩
  obtain ⟨ξ, φ, hφ, hξ, hdom, hmass⟩ :=
    @exists_restrictedMeasure_weakLimit Carpet Carpet d θ hBase hθC hNE
      borelIn[d] inferInstance borelIn[θ] hb F hF hFm μ μj hμ ξj c U hU
      (Eventually.of_forall hpush) (Eventually.of_forall hlow)
  have hmap : @Measure.comap Carpet Carpet borelIn[d] borelIn[θ] F (c • μ.val) =
      normalizedGridMeasure μ.val p a := by
    apply @Measure.ext Carpet borelIn[d]
    intro S _
    rw [hFm.comap_apply, normalizedGridMeasure_apply hθ, smul_apply, Measure.nnreal_smul_coe_apply,
      hc, div_eq_mul_inv, mul_comm]
  have hsplit : μ.val A = μ.val U + μ.val (gridPerimeterInCarpet a) := by
    rw [← gridCell_sdiff_interior_eq_gridPerimeter]
    have h := measure_inter_add_sdiff (μ := μ.val) A hUm
    rw [inter_eq_right.mpr (gridCellInterior_subset a)] at h
    exact h.symm
  refine ⟨ξ, φ, hφ, hξ, hmap ▸ hdom, tsub_le_iff_right.mpr ?_⟩
  have hmass' : (μ.val U) / ENNReal.ofReal (D ^ p) ≤ (ξ : Measure Carpet) univ := by
    rw [div_eq_mul_inv, mul_comm]
    change factor * μ.val U ≤ _
    have hh : (c • μ.val) U ≤ (ξ : Measure Carpet) univ := hmass
    rw [smul_apply, Measure.nnreal_smul_coe_apply, hc] at hh
    exact hh
  rw [normalizedGridMeasure_univ hθ, hsplit, ENNReal.add_div]
  exact (add_le_add hmass' le_rfl).trans_eq (add_comm _ _)

/-- Choose increasingly fine indices of the ambient approximants. The
normalized mass on the perimeters is the only error used in the choice. -/
theorem exists_normalizedInteriorGrid_weakApproximation {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ)
    {μ : @FiniteMeasure Carpet borelIn[θ]} {μj : ℕ → @FiniteMeasure Carpet borelIn[θ]}
    (hμ : letI : TopologicalSpace Carpet := topologyIn[θ]
      letI : MeasurableSpace Carpet := borelIn[θ]
      letI : BorelSpace Carpet := ⟨rfl⟩
      Tendsto μj atTop (𝓝 μ))
    (p : ℝ) (k : ℕ → ℕ) (A : ∀ j, Vertex (k j))
    (hD : ∀ j, 0 < diamIn[θ] (gridCellInCarpet (A j)))
    (νj : ℕ → @FiniteMeasure Carpet borelIn[dCarpet]) (ν : @FiniteMeasure Carpet borelIn[dCarpet])
    (hνj : ∀ j, (νj j).val = normalizedGridMeasure μ.val p (A j))
    (hν : letI : TopologicalSpace Carpet := topologyIn[dCarpet]
      letI : MeasurableSpace Carpet := borelIn[dCarpet]
      letI : BorelSpace Carpet := ⟨rfl⟩
      Tendsto νj atTop (𝓝 ν))
    (hboundary : Tendsto (fun j ↦ μ.val (gridPerimeterInCarpet (A j)) /
      ENNReal.ofReal (diamIn[θ] (gridCellInCarpet (A j)) ^ p)) atTop (𝓝 0)) :
    letI : TopologicalSpace Carpet := topologyIn[dCarpet]
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    letI : BorelSpace Carpet := ⟨rfl⟩
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ j, k j + j ≤ φ j) ∧
      Tendsto (fun j ↦ normalizedInteriorGridFiniteMeasure hθ (μj (φ j)) p (A j) (hD j))
        atTop (𝓝 ν) := by
  classical
  let d : MetricSpace Carpet := dCarpet
  let : MetricSpace Carpet := d
  let : PseudoMetricSpace Carpet := d.toPseudoMetricSpace
  let : UniformSpace Carpet := d.toPseudoMetricSpace.toUniformSpace
  let : TopologicalSpace Carpet := topologyIn[d]
  let : MeasurableSpace Carpet := borelIn[d]
  let : BorelSpace Carpet := ⟨rfl⟩
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  obtain ⟨x, _, _, _⟩ := euclidean_cell_interior_ball (cornerVertex 0)
  let : Nonempty Carpet := ⟨x⟩
  let : MetrizableSpace (FiniteMeasure Carpet) := finiteMeasure_metrizable
  let u (j i : ℕ) := normalizedInteriorGridFiniteMeasure hθ (μj i) p (A j) (hD j)
  choose ξ ψ hψ hweak hdom herr using fun j ↦
    exists_normalizedInteriorGrid_weakLimit hθ hμ p (A j) (hD j)
  have hle (j : ℕ) : (ξ j : Measure Carpet) ≤ (νj j : Measure Carpet) := by
    change (ξ j).val ≤ (νj j).val
    rw [hνj j]
    exact hdom j
  have hgap (j : ℕ) : (νj j : Measure Carpet) univ - (ξ j : Measure Carpet) univ ≤
      μ.val (gridPerimeterInCarpet (A j)) / ENNReal.ofReal (diamIn[θ] (gridCellInCarpet (A j)) ^ p) := by
    change (νj j).val univ - (ξ j).val univ ≤ _
    rw [hνj j]
    exact herr j
  have hξ : Tendsto ξ atTop (𝓝 ν) :=
    tendsto_of_measure_le_of_mass_sub_tendsto_zero hν hle
      (tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hboundary (fun _ ↦ zero_le) hgap)
  refine exists_strictMono_diagonal_subseq u ξ ν (fun j ↦ k j + j) hξ ?_
  intro j W hW hn
  have hev : ∀ᶠ i in atTop, u j (ψ j i) ∈ W := hweak j hW
  obtain ⟨i, hi, hi'⟩ := (hev.and ((hψ j).tendsto_atTop.eventually hn)).exists
  exact hi' hi

/-- The perimeter mass is a vanishing normalized error when the cells
concentrate on a compact set avoiding all perimeters. -/
theorem tendsto_normalized_perimeter_mass_zero {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (σ τ : @Measure Carpet borelIn[θ])
    (p : ℝ) (k : ℕ → ℕ) (A : ∀ j, Vertex (k j))
    {E : Set Carpet} (hE : E ⊆ cellPerimetersᶜ) {M : ℝ}
    (hM : ∀ j, normalizedGridMeasure σ p (A j) univ ≤ ENNReal.ofReal M)
    (herr : ∀ j, (σ + τ) (gridCellInCarpet (A j) \ E) ≤
      ENNReal.ofReal (((j : ℝ) + 1)⁻¹) * σ (gridCellInCarpet (A j))) :
    Tendsto (fun j ↦ τ (gridPerimeterInCarpet (A j)) /
      ENNReal.ofReal (diamIn[θ] (gridCellInCarpet (A j)) ^ p)) atTop (𝓝 0) := by
  let r (j : ℕ) : ℝ := ((j : ℝ) + 1)⁻¹
  have hr (j : ℕ) : 0 ≤ r j := by dsimp only [r]; positivity
  have hlim : Tendsto r atTop (𝓝 0) := by
    simpa only [r, one_div] using
      (tendsto_one_div_add_atTop_nhds_zero_nat :
        Tendsto (fun j : ℕ ↦ (1 : ℝ) / ((j : ℝ) + 1)) atTop (𝓝 0))
  have hlim' : Tendsto (fun j ↦ ENNReal.ofReal (r j * M)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, zero_mul, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto (0 * M)).comp (hlim.mul_const M)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim' (fun _ ↦ zero_le) fun j ↦ ?_
  let D := ENNReal.ofReal (diamIn[θ] (gridCellInCarpet (A j)) ^ p)
  have hsub : gridPerimeterInCarpet (A j) ⊆ gridCellInCarpet (A j) \ E := by
    intro x hx
    exact ⟨gridPerimeter_subset_gridCell (A j) hx,
      fun hxE ↦ hE hxE (mem_iUnion.mpr ⟨k j, mem_iUnion.mpr ⟨A j, hx⟩⟩)⟩
  have hle : τ (gridPerimeterInCarpet (A j)) ≤ (σ + τ) (gridCellInCarpet (A j) \ E) := by
    refine (measure_mono hsub).trans ?_
    rw [add_apply]
    exact le_add_self
  calc
    _ ≤ (ENNReal.ofReal (r j) * σ (gridCellInCarpet (A j))) / D :=
      ENNReal.div_le_div_right (hle.trans (herr j)) _
    _ = ENNReal.ofReal (r j) * normalizedGridMeasure σ p (A j) univ := by
      rw [normalizedGridMeasure_univ hθ, div_eq_mul_inv, div_eq_mul_inv, mul_assoc]
    _ ≤ ENNReal.ofReal (r j) * ENNReal.ofReal M := mul_le_mul' le_rfl (hM j)
    _ = _ := (ENNReal.ofReal_mul (hr j)).symm

end AttainmentCarpet
