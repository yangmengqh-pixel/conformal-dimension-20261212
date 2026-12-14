module

public import AttainmentCarpet.EdgeEnergyMeasure
public import AttainmentCarpet.InteriorGridApproximation
public import AttainmentCarpet.SubcellEmbedding

/-!
# Midpoint energy under restriction and rescaling

The internal midpoint measure of the full network agrees exactly with
the midpoint energy measure of the pulled-back voltage.
-/

public section

open Filter Function MeasureTheory Set
open scoped BigOperators ENNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "topologyIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topologyIn[θ]

private theorem edgesAtPoints_subcellInterior {k m : ℕ} (a : Vertex k) (S : Set Carpet) :
    edgesAtPoints (n := k + m) edgeMidpointInCarpet (gridMapOnCarpet a '' S ∩ gridCellInterior a) =
      (edgesAtPoints (n := m) edgeMidpointInCarpet S).map (subcellEdgeEmbedding a) := by
  classical
  ext e
  constructor
  · intro he
    obtain ⟨hem, hE⟩ := (mem_edgesAtPoints edgeMidpointInCarpet).mp he
    let b : ↥(edges (k + m)) := ⟨e, hem⟩
    obtain ⟨b', hb'⟩ := (mem_range_subcellEdge_iff a b).mpr hE.2
    obtain ⟨x, hx, hEq⟩ := hE.1
    have hmid : x = edgeMidpointInCarpet b' := by
      apply injective_gridMapOnCarpet a
      change gridMapOnCarpet a x = edgeMidpointInCarpet b at hEq
      rw [hEq, ← hb', edgeMidpoint_subcellEdge]
    refine Finset.mem_map.mpr ⟨b'.val, (mem_edgesAtPoints edgeMidpointInCarpet).mpr ?_, ?_⟩
    · exact ⟨b'.property, hmid ▸ hx⟩
    · exact congrArg Subtype.val hb'
  · intro he
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp he
    obtain ⟨hbm, hbS⟩ := (mem_edgesAtPoints edgeMidpointInCarpet).mp hb
    let e := subcellEdge a (⟨b, hbm⟩ : ↥(edges m))
    refine (mem_edgesAtPoints edgeMidpointInCarpet).mpr ⟨e.property, ?_⟩
    change edgeMidpointInCarpet e ∈ gridMapOnCarpet a '' S ∩ gridCellInterior a
    exact ⟨⟨_, hbS, (edgeMidpoint_subcellEdge a _).symm⟩, edgeMidpoint_subcellEdge_mem_interior a _⟩

theorem normalizedInteriorGridFiniteMeasure_edgeEnergy {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (p : ℝ) {k m : ℕ} (a : Vertex k)
    (hD : 0 < diamIn[θ] (gridCellInCarpet a)) (h : Vertex (k + m) → ℝ) :
    normalizedInteriorGridFiniteMeasure hθ
      (@edgeEnergyFiniteMeasure Carpet borelIn[θ] (k + m) p h edgeMidpointInCarpet) p a hD =
      @edgeEnergyFiniteMeasure Carpet borelIn[dCarpet] m p
        (fun b ↦ h (subcellVertex a b) / diamIn[θ] (gridCellInCarpet a)) edgeMidpointInCarpet := by
  let d : MetricSpace Carpet := dCarpet
  let : TopologicalSpace Carpet := topologyIn[d]
  let : MeasurableSpace Carpet := borelIn[d]
  let D := diamIn[θ] (gridCellInCarpet a)
  let g (b : Vertex m) := h (subcellVertex a b) / D
  let μ := @edgeEnergyFiniteMeasure Carpet borelIn[θ] (k + m) p h edgeMidpointInCarpet
  let ν := @edgeEnergyFiniteMeasure Carpet borelIn[d] m p g edgeMidpointInCarpet
  change normalizedInteriorGridFiniteMeasure hθ μ p a hD = ν
  apply FiniteMeasure.toMeasure_injective
  apply @Measure.ext Carpet borelIn[d]
  intro S hS
  have hUm : @MeasurableSet Carpet borelIn[θ] (gridCellInterior a) := by
    have hU : @IsOpen Carpet topologyIn[θ] (gridCellInterior a) :=
      hθ.topology_eq.symm ▸ isOpen_gridCellInterior a
    let : TopologicalSpace Carpet := topologyIn[θ]
    let : MeasurableSpace Carpet := borelIn[θ]
    let : BorelSpace Carpet := ⟨rfl⟩
    exact hU.measurableSet
  have hSm : @MeasurableSet Carpet borelIn[θ] (gridMapOnCarpet a '' S) :=
    @MeasurableEmbedding.measurableSet_image' Carpet Carpet borelIn[d] borelIn[θ]
      (gridMapOnCarpet a) (measurableEmbedding_gridMapOnCarpet hθ a) S hS
  have hSU : @MeasurableSet Carpet borelIn[θ] (gridMapOnCarpet a '' S ∩ gridCellInterior a) :=
    @MeasurableSet.inter Carpet borelIn[θ] _ _ hSm hUm
  change normalizedGridMeasure (μ.val.restrict (gridCellInterior a)) p a S = ν.val S
  rw [normalizedGridMeasure_apply hθ, Measure.restrict_apply' hUm,
    show μ.val (gridMapOnCarpet a '' S ∩ gridCellInterior a) = _ from
      @edgeEnergyFiniteMeasure_apply Carpet borelIn[θ] (k + m) p h edgeMidpointInCarpet _ hSU,
    show ν.val S = _ from edgeEnergyFiniteMeasure_apply _ _ _ hS,
    edgesAtPoints_subcellInterior]
  let t := edgesAtPoints (n := m) edgeMidpointInCarpet S
  change ENNReal.ofReal (edgeEnergyOn p h (t.map (subcellEdgeEmbedding a))) /
      ENNReal.ofReal (D ^ p) = ENNReal.ofReal (edgeEnergyOn p g t)
  rw [← ENNReal.ofReal_div_of_pos (Real.rpow_pos_of_pos hD _)]
  congr 1
  unfold edgeEnergyOn
  rw [Finset.sum_map, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  change |h (subcellVertex a e.2) - h (subcellVertex a e.1)| ^ p / D ^ p =
    |h (subcellVertex a e.2) / D - h (subcellVertex a e.1) / D| ^ p
  rw [← sub_div, abs_div, abs_of_nonneg hD.le, Real.div_rpow (abs_nonneg _) hD.le]

end AttainmentCarpet
