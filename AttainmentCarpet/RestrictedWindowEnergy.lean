module

public import AttainmentCarpet.SubcellIncidence
public import AttainmentCarpet.WindowEnergyLimits

/-!
# Local energy in a fixed window of the rescaled model

Compare the physical window of each whole minimizing network with its
internal midpoint measure in the model. The same fixed window can be
tested at every sufficiently fine depth.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]
local notation "topologyIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topologyIn[θ]

theorem normalized_subcell_window_energy_le {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (p : ℝ) {k n m : ℕ}
    (A : Vertex k) (a : Vertex n) (H : Vertex (k + (n + m)) → ℝ)
    (hD : 0 < diamIn[θ] (gridCellInCarpet A))
    (ha : ∀ j, (20 : ℝ) < gridIndex a j ∧ (gridIndex a j : ℝ) + 20 < (3 : ℝ) ^ n) :
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    let t := gridWindowEdges (subcellVertex A a) m 20
    let h := H ∘ vertexDepthEquiv (Nat.add_assoc k n m)
    let g (b : Vertex (n + m)) := H (subcellVertex A b) / diamIn[θ] (gridCellInCarpet A)
    ENNReal.ofReal (edgeEnergyOn p h t / diamIn[θ] (gridCellInCarpet A) ^ p) ≤
      (edgeEnergyFiniteMeasure p g edgeMidpointInCarpet : Measure Carpet) (GridWindow a 20) := by
  let : MeasurableSpace Carpet := borelIn[dCarpet]
  let e := Nat.add_assoc k n m
  let t := gridWindowEdges (subcellVertex A a) m 20
  let t' := t.map (edgeDepthEmbedding e)
  let D := diamIn[θ] (gridCellInCarpet A)
  let g (b : Vertex (n + m)) := H (subcellVertex A b) / D
  have hW := image_gridWindow_of_buffer A a (fun j ↦ (ha j).1) (fun j ↦ (ha j).2)
  have hWin : gridMapOnCarpet A '' GridWindow a 20 ⊆ gridCellInterior A :=
    hW.symm ▸ gridWindow_subcell_subset_interior A a (fun j ↦ (ha j).1) (fun j ↦ (ha j).2)
  have ht (w : Vertex (k + (n + m)) × Vertex (k + (n + m))) (hw : w ∈ t') :
      ∃ hw' : w ∈ edges (k + (n + m)), edgeMidpointInCarpet ⟨w, hw'⟩ ∈
        gridMapOnCarpet A '' GridWindow a 20 := by
    obtain ⟨v, hv, rfl⟩ := Finset.mem_map.mp hw
    have hmem := gridWindowEdges_subset (subcellVertex A a) m 20 hv
    refine ⟨(mem_edges_edgeDepthEmbedding e v).mpr hmem, ?_⟩
    rw [edgeMidpoint_edgeDepthEmbedding e ⟨v, hmem⟩, hW]
    exact edgeMidpoint_mem_gridWindow_of_mem_gridWindowEdges ⟨v, hmem⟩ hv
  change ENNReal.ofReal (edgeEnergyOn p (H ∘ vertexDepthEquiv e) t / D ^ p) ≤
    (edgeEnergyFiniteMeasure p g edgeMidpointInCarpet : Measure Carpet) (GridWindow a 20)
  rw [← edgeEnergyOn_map_edgeDepthEmbedding]
  exact normalized_localEnergy_le_internalMeasure hθ p A H hD (isClosed_gridWindow a 20) hWin t' ht

end AttainmentCarpet
