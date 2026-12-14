module

public import AttainmentCarpet.RestrictedProfileLabels

/-!
# Energy of descendant rows

The internal edges of a descendant inject into the original model.
Their midpoints are inside the closed descendant. Its parent-model
weak energy bound therefore also bounds each restricted row.
-/

public section

noncomputable section

open Set Filter MeasureTheory Function
open scoped ENNReal BigOperators

namespace AttainmentCarpet

local instance restrictedModelEnergyMeasurableSpace : MeasurableSpace Carpet := borel Carpet
local instance restrictedModelEnergyBorelSpace : BorelSpace Carpet := euclideanCarpet_borelSpace

theorem voltageEnergy_subcell_le_midpoint_energy
    {n m : ℕ} (a : Vertex n) (p : ℝ) (g : Vertex (n+m) → ℝ) :
    ENNReal.ofReal (voltageEnergy p (g ∘ subcellVertex a)) ≤
      (edgeEnergyFiniteMeasure p g edgeMidpointInCarpet : Measure Carpet) (gridCellInCarpet a) := by
  classical
  rw [edgeEnergyFiniteMeasure_apply p g edgeMidpointInCarpet (isCompact_gridCellInCarpet a).isClosed.measurableSet]
  apply ENNReal.ofReal_le_ofReal
  let E := (edges m).map (subcellEdgeEmbedding a)
  have hE : E ⊆ edgesAtPoints edgeMidpointInCarpet (gridCellInCarpet a) := by
    intro w hw
    obtain ⟨e,he,rfl⟩ := Finset.mem_map.mp hw
    refine (mem_edgesAtPoints edgeMidpointInCarpet).mpr ⟨subcellEdgeEmbedding_mem_edges a he,?_⟩
    change edgeMidpointInCarpet (subcellEdge a ⟨e,he⟩) ∈ gridCellInCarpet a
    rw [edgeMidpoint_subcellEdge,← range_gridMapOnCarpet]
    exact mem_range_self _
  have hsum : voltageEnergy p (g ∘ subcellVertex a) = edgeEnergyOn p g E := by
    simp only [voltageEnergy,edgeEnergyOn,E,Finset.sum_map,Function.comp_apply,
      subcellEdgeEmbedding,Function.Embedding.coeFn_mk]
  rw [hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg hE (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)

theorem voltageEnergy_rescale_subtract {n : ℕ} (p v : ℝ) {t : ℝ} (ht : 0 < t)
    (g : Vertex n → ℝ) :
    voltageEnergy p (fun u ↦ (g u-v)/t) = voltageEnergy p g / t^p := by
  rw [voltageEnergy,voltageEnergy,Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos ht,Real.div_rpow (abs_nonneg _) ht.le]

theorem ModelTilingSource.stream_energy_eq_voltageEnergy {p : ℝ} (hp : 1 < p)
    {m : ℕ → ℕ} (W : ModelTilingSource p m) (j : ℕ) :
    (∑ e ∈ edges (m j), |(dualFaceGraph (m j)).increment (W.streamLabel j) e|^(p/(p-1))) =
      voltageEnergy p (W.voltageLabel j) := by
  apply Finset.sum_congr rfl
  intro e he
  rw [W.conjugate j e he,abs_signedPower_rpow_conjugate hp]

theorem voltageEnergy_subcell_depth_le_midpoint_energy
    {n m N : ℕ} (he : n+m = N) (a : Vertex n) (p : ℝ) (g : Vertex N → ℝ) :
    ENNReal.ofReal (voltageEnergy p (fun u ↦ g (vertexDepthEquiv he (subcellVertex a u)))) ≤
      (edgeEnergyFiniteMeasure p g edgeMidpointInCarpet : Measure Carpet) (gridCellInCarpet a) := by
  subst N
  exact voltageEnergy_subcell_le_midpoint_energy a p g

theorem ModelTilingSource.restrictNormalized_voltageEnergy_le
    {p : ℝ} {M : ℕ → ℕ} (W : ModelTilingSource p M)
    (σ n m : ℕ → ℕ) (h : ∀ j, n j+m j = M (σ j))
    (a : ∀ j, Vertex (n j)) (v s t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (j : ℕ)
    {C : ℝ} (hC : 0 ≤ C)
    (hE : (edgeEnergyFiniteMeasure p (W.voltageLabel (σ j)) edgeMidpointInCarpet : Measure Carpet)
        (gridCellInCarpet (a j)) ≤ ENNReal.ofReal (C * (t j)^p)) :
    voltageEnergy p ((W.restrictNormalized σ n m h a v s t ht).voltageLabel j) ≤ C := by
  rw [show (W.restrictNormalized σ n m h a v s t ht).voltageLabel j =
      fun u ↦ (W.voltageLabel (σ j) (vertexDepthEquiv (h j) (subcellVertex (a j) u))-v j)/t j from
    funext (W.restrictNormalized_voltageLabel σ n m h a v s t ht j)]
  rw [voltageEnergy_rescale_subtract p (v j) (ht j)]
  apply (div_le_iff₀ (Real.rpow_pos_of_pos (ht j) _)).mpr
  apply (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC (Real.rpow_nonneg (ht j).le _))).mp
  exact (voltageEnergy_subcell_depth_le_midpoint_energy (h j) (a j) p (W.voltageLabel (σ j))).trans hE

end AttainmentCarpet

end
