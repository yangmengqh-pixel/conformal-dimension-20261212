module

public import AttainmentCarpet.NormalizedSlab

/-!
# Slab testing on a fixed window in the restricted network

A fine midpoint in the inner window has both endpoint cells in the
region where the sampled cutoff is one. Test the original minimizing
network on those internal edges and rescale their energies.
-/

public section

open Function Set
open scoped BigOperators

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "diamIn[" θ "]" => @Metric.diam Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ)

theorem normalized_energyOn_subcellEdges_eq {k m : ℕ} (p : ℝ) (A : Vertex k)
    (H : Vertex (k + m) → ℝ) {t : ℝ} (ht : 0 < t) (c : ℝ)
    (w : Finset (Vertex m × Vertex m)) :
    edgeEnergyOn p H (w.map (subcellEdgeEmbedding A)) / t ^ p =
      edgeEnergyOn p (fun b ↦ (H (subcellVertex A b) - c) / t) w := by
  unfold edgeEnergyOn
  rw [Finset.sum_map, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  change |H (subcellVertex A e.2) - H (subcellVertex A e.1)| ^ p / t ^ p =
    |(H (subcellVertex A e.2) - c) / t - (H (subcellVertex A e.1) - c) / t| ^ p
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos ht,
    Real.div_rpow (abs_nonneg _) ht.le]

theorem vertexDepthEquiv_cancel {n m : ℕ} (e : n = m) (a : Vertex m) :
    vertexDepthEquiv e (vertexDepthEquiv e.symm a) = a := by
  subst m
  rfl

theorem exists_uniform_fixedWindow_slab_energy_of_restriction {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {p : ℝ} (hp : 1 < p)
    (hreg : HasAhlforsRegularMeasure θ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {k n m : ℕ} (A : Vertex k) (a : Vertex n),
      (∀ j, 25 ≤ gridIndex a j ∧ gridIndex a j + 25 < 3 ^ n) →
      ∀ {H : Vertex (k + (n + m)) → ℝ}, HasElectrodeValues H →
      (∀ G : Vertex (k + (n + m)) → ℝ, HasElectrodeValues G → voltageEnergy p H ≤ voltageEnergy p G) →
      ∀ (c : ℝ) {r z : ℝ}, 0 ≤ r →
      ∀ (w : Finset (Vertex (n + m) × Vertex (n + m))),
      (∀ e ∈ w, ∃ he : e ∈ edges (n + m), edgeMidpointInCarpet ⟨e, he⟩ ∈ GridWindow a 2) →
      let t := diamIn[θ] (gridCellInCarpet A)
      let g (b : Vertex (n + m)) := (H (subcellVertex A b) - c) / t
      (∀ e ∈ w, |g e.1 - z| ≤ r ∧ |g e.2 - z| ≤ r) →
      let J := H ∘ vertexDepthEquiv (Nat.add_assoc k n m)
      let E := edgeEnergyOn p J (gridWindowEdges (subcellVertex A a) m 20) / t ^ p
      edgeEnergyOn p g w ≤ r * (K * E ^ (1 / (p / (p - 1)))) := by
  classical
  obtain ⟨K, hK, hcut⟩ := exists_uniform_window_cutoff hθ hp hreg
  obtain ⟨_, _, _, hpos⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  refine ⟨K ^ (1 / p), Real.rpow_pos_of_pos hK _, ?_⟩
  intro k n m A a ha H hH hmin c r z hr w hw
  dsimp only
  intro hslab
  let e := Nat.add_assoc k n m
  let a' := subcellVertex A a
  let J := H ∘ vertexDepthEquiv e
  let t := diamIn[θ] (gridCellInCarpet A)
  let g (b : Vertex (n + m)) := (H (subcellVertex A b) - c) / t
  let s := gridWindowEdges a' m 20
  let W := (w.map (subcellEdgeEmbedding A)).map (edgeDepthEmbedding e.symm)
  have ht := (hpos k A).1
  have ha' := buffer_subcellVertex_of_model_buffer A a ha
  obtain ⟨ψ, hp₀, hpL, hpR, hψ, hsupport, henergy⟩ :=
    hcut (k + n) m a' (ha' 0).1 (ha' 0).2
  have hW (v : Vertex ((k + n) + m) × Vertex ((k + n) + m)) (hv : v ∈ W) :
      ∃ (f : Vertex (n + m) × Vertex (n + m)) (hf : f ∈ w), ∃ hf' : f ∈ edges (n + m),
        v = edgeDepthEmbedding e.symm (subcellEdge A ⟨f,hf'⟩).val ∧
        edgeMidpointInCarpet ⟨f,hf'⟩ ∈ GridWindow a 2 := by
    obtain ⟨v', hv', rfl⟩ := Finset.mem_map.mp hv
    obtain ⟨f, hf, rfl⟩ := Finset.mem_map.mp hv'
    obtain ⟨hf', hm⟩ := hw f hf
    exact ⟨f, hf, hf', rfl, hm⟩
  have hWedge : W ⊆ edges ((k + n) + m) := by
    intro v hv
    obtain ⟨f, _, hf, rfl, _⟩ := hW v hv
    exact (mem_edges_edgeDepthEmbedding e.symm _).mpr (subcellEdge A ⟨f,hf⟩).property
  have hslab' (v : Vertex ((k + n) + m) × Vertex ((k + n) + m)) (hv : v ∈ W) :
      ψ v.1 = 1 ∧ ψ v.2 = 1 ∧ |(J v.1 - c) / t - z| ≤ r ∧ |(J v.2 - c) / t - z| ≤ r := by
    obtain ⟨f, hf, hf', rfl, hmid⟩ := hW v hv
    let F : ↥(edges (n + m)) := ⟨f,hf'⟩
    let F' := subcellEdge A F
    let q : ↥(edges ((k + n) + m)) := ⟨edgeDepthEmbedding e.symm F'.val,
      (mem_edges_edgeDepthEmbedding e.symm _).mpr F'.property⟩
    have hm : edgeMidpointInCarpet q ∈ GridWindow a' 2 := by
      rw [show edgeMidpointInCarpet q = edgeMidpointInCarpet F' from edgeMidpoint_edgeDepthEmbedding _ _,
        edgeMidpoint_subcellEdge]
      exact (mem_gridWindow_subcell_iff A a 2 _).mpr hmid
    have hψ' := window_cutoff_one_at_midpoint_endpoints a' hψ q hm
    have hJ₁ : J q.val.1 = H (subcellVertex A f.1) := by
      change H (vertexDepthEquiv e (vertexDepthEquiv e.symm (subcellVertex A f.1))) = _
      rw [vertexDepthEquiv_cancel]
    have hJ₂ : J q.val.2 = H (subcellVertex A f.2) := by
      change H (vertexDepthEquiv e (vertexDepthEquiv e.symm (subcellVertex A f.2))) = _
      rw [vertexDepthEquiv_cancel]
    change ψ q.val.1 = 1 ∧ ψ q.val.2 = 1 ∧ |(J q.val.1 - c) / t - z| ≤ r ∧ |(J q.val.2 - c) / t - z| ≤ r
    rw [hJ₁, hJ₂]
    exact ⟨hψ'.1, hψ'.2, (hslab f hf).1, (hslab f hf).2⟩
  have hnorm := normalized_edgeEnergyOn_le_slab_cutoff hp
    (hasElectrodeValues_depthEquiv e hH) (voltageEnergy_minimizes_depthEquiv e p hmin)
    hp₀ hpL hpR hr ht c (gridWindowEdges_subset a' m 20) hWedge hsupport hslab'
  have hE : 0 ≤ edgeEnergyOn p J s / t ^ p := div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg ht.le _)
  have hψE : 0 ≤ edgeEnergyOn p ψ s := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hcompose : J ∘ vertexDepthEquiv e.symm = H := by
    funext b
    change H (vertexDepthEquiv e (vertexDepthEquiv e.symm b)) = H b
    rw [vertexDepthEquiv_cancel]
  have hwEq : edgeEnergyOn p J W / t ^ p = edgeEnergyOn p g w := by
    dsimp only [W]
    rw [edgeEnergyOn_map_edgeDepthEmbedding, hcompose, normalized_energyOn_subcellEdges_eq p A H ht c]
  rw [← hwEq]
  exact hnorm.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow hψE henergy (one_div_nonneg.mpr (zero_lt_one.trans hp).le))
    (Real.rpow_nonneg hE _)) hr)

end AttainmentCarpet
