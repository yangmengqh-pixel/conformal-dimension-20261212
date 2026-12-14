module

public import AttainmentCarpet.RestrictedWindowEnergy
public import AttainmentCarpet.BufferedEstimates
public import AttainmentCarpet.SubcellStream

/-!
# Voltage and stream oscillation after restricting a whole network

The cutoffs and currents are used in the original network. The
oscillation bounds then rescale with the corresponding powers of the
model diameter, so both involve its normalized midpoint energies.
-/

public section

open Function Set
open scoped ENNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "diamIn[" θ "]" => @Metric.diam Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ)

theorem abs_sub_normalized_le {x y c t p β K E : ℝ} (ht : 0 < t) (hE : 0 ≤ E)
    (hxy : |x - y| ≤ K * E ^ β) :
    |(x - c) / t ^ (p*β) - (y - c) / t ^ (p*β)| ≤ K * (E / t ^ p) ^ β := by
  have ht' : 0 < t ^ (p*β) := Real.rpow_pos_of_pos ht _
  have ht'' : 0 ≤ t ^ p := Real.rpow_nonneg ht.le _
  rw [← sub_div, sub_sub_sub_cancel_right, abs_div, abs_of_pos ht',
    Real.div_rpow hE ht'', ← Real.rpow_mul ht.le, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right hxy ht'.le

theorem hasElectrodeValues_depthEquiv {n m : ℕ} (e : n = m) {H : Vertex m → ℝ}
    (hH : HasElectrodeValues H) : HasElectrodeValues (H ∘ vertexDepthEquiv e) := by
  subst m
  exact hH

theorem voltageEnergy_depthEquiv {n m : ℕ} (e : n = m) (p : ℝ) (H : Vertex m → ℝ) :
    voltageEnergy p (H ∘ vertexDepthEquiv e) = voltageEnergy p H := by
  subst m
  rfl

theorem voltageEnergy_minimizes_depthEquiv {n m : ℕ} (e : n = m) (p : ℝ) {H : Vertex m → ℝ}
    (hH : ∀ G : Vertex m → ℝ, HasElectrodeValues G → voltageEnergy p H ≤ voltageEnergy p G) :
    ∀ G : Vertex n → ℝ, HasElectrodeValues G → voltageEnergy p (H ∘ vertexDepthEquiv e) ≤ voltageEnergy p G := by
  subst m
  exact hH

theorem isGridStream_depthEquiv {n m : ℕ} (e : n = m) (p : ℝ) {H : Vertex m → ℝ}
    {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (H e.2 - H e.1)) S) :
    IsGridStream (fun t ↦ signedPower p ((H ∘ vertexDepthEquiv e) t.2 - (H ∘ vertexDepthEquiv e) t.1)) S := by
  subst m
  exact hS

theorem exists_uniform_restricted_oscillation {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {p κ : ℝ} (hp : 1 < p) (hκ : 0 < κ)
    (hreg : HasAhlforsRegularMeasure θ p)
    (hcap : ∀ m : ℕ, 0 < m → κ ≤ oppositeColumnCapacity m p) :
    ∃ C D : ℝ, 0 < C ∧ 0 < D ∧
      ∀ {k n m : ℕ} (A : Vertex k) {a b : Vertex n}, 2 ≤ k + n → 0 < m →
      TouchingNeighborhood a b →
      (∀ j, 25 ≤ gridIndex a j ∧ gridIndex a j + 25 < 3 ^ n) →
      ∀ {H : Vertex (k + (n + m)) → ℝ} {S : ℕ → ℕ → ℝ},
      HasElectrodeValues H → (∀ z, H z ∈ Icc (0 : ℝ) 1) →
      (∀ G : Vertex (k + (n + m)) → ℝ, HasElectrodeValues G → voltageEnergy p H ≤ voltageEnergy p G) →
      IsGridStream (fun e ↦ signedPower p (H e.2 - H e.1)) S →
      ∀ (c₀ s₀ : ℝ) {u v : Vertex (n + m)},
      InFineBlocks (fun c ↦ TouchingNeighborhood a c ∨ TouchingNeighborhood b c) u →
      InFineBlocks (fun c ↦ TouchingNeighborhood a c ∨ TouchingNeighborhood b c) v →
      let h := H ∘ vertexDepthEquiv (Nat.add_assoc k n m)
      let t := diamIn[θ] (gridCellInCarpet A)
      let E := edgeEnergyOn p h (gridWindowEdges (subcellVertex A a) m 20) / t ^ p
      let g (w : Vertex (n + m)) := (H (subcellVertex A w) - c₀) / t
      let s (i j : ℕ) := (S (3 ^ (n + m) * gridIndex A 0 + i) (3 ^ (n + m) * gridIndex A 1 + j) - s₀) / t ^ (p - 1)
      |g v - g u| ≤ C * E ^ (1 / p) ∧
      ∀ {i j i' j' : ℕ}, i ≤ 1 → j ≤ 1 → i' ≤ 1 → j' ≤ 1 →
        |s (gridIndex u 0 + i) (gridIndex u 1 + j) - s (gridIndex v 0 + i') (gridIndex v 1 + j')| ≤
          D * E ^ (1 / (p / (p - 1))) := by
  obtain ⟨C, hC, hvoltage⟩ := exists_uniform_buffered_voltage_bound hp hκ hcap
  obtain ⟨D, hD, hstream⟩ := exists_uniform_buffered_stream_bound hθ hp hreg
  obtain ⟨_, _, _, hpos⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  have hvoltage' {n m : ℕ} (hn : 2 ≤ n) (hm : 0 < m)
      {a b : Vertex n} (hab : TouchingNeighborhood a b)
      (hbound : ∀ j, 25 ≤ gridIndex a j ∧ gridIndex a j + 25 < 3 ^ n)
      {h : Vertex (n + m) → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ z, h z ∈ Icc (0 : ℝ) 1)
      (hmin : ∀ g : Vertex (n + m) → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
      {u v : Vertex (n + m)}
      (hu : InFineBlocks (fun c ↦ TouchingNeighborhood a c ∨ TouchingNeighborhood b c) u)
      (hv : InFineBlocks (fun c ↦ TouchingNeighborhood a c ∨ TouchingNeighborhood b c) v) :
      |h v - h u| ≤ C * edgeEnergyOn p h (gridWindowEdges a m 20) ^ (1 / p) := by
    match n with
    | 0 | 1 => omega
    | n + 2 => exact hvoltage hm hab hbound hh hrange hmin hu hv
  refine ⟨C, D, hC, hD, ?_⟩
  intro k n m A a b hkn hm hab ha H S hh hrange hmin hS c₀ s₀ u v hu hv
  let e := Nat.add_assoc k n m
  let t := diamIn[θ] (gridCellInCarpet A)
  let h := H ∘ vertexDepthEquiv e
  let a' := subcellVertex A a
  let b' := subcellVertex A b
  let E := edgeEnergyOn p h (gridWindowEdges a' m 20)
  let P (c : Vertex (k + n)) := TouchingNeighborhood a' c ∨ TouchingNeighborhood b' c
  have ht : 0 < t := (hpos k A).1
  have hE : 0 ≤ E := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hratio : p * (1 / (p / (p - 1))) = p - 1 := by
    field_simp [hp₀.ne', (sub_pos.mpr hp).ne']
  have hbuffer := buffer_subcellVertex_of_model_buffer A a ha
  have hlift (z : Vertex (n + m))
      (hz : InFineBlocks (fun c ↦ TouchingNeighborhood a c ∨ TouchingNeighborhood b c) z) :
      ∃ z' : Vertex ((k + n) + m), InFineBlocks P z' ∧ vertexDepthEquiv e z' = subcellVertex A z := by
    obtain ⟨c, d, hc, rfl⟩ := hz
    refine ⟨subcellVertex (subcellVertex A c) d, ⟨subcellVertex A c, d, ?_, rfl⟩,
      vertexDepthEquiv_subcellVertex_assoc A c d⟩
    exact hc.elim (fun h ↦ Or.inl (h.subcellVertex A)) (fun h ↦ Or.inr (h.subcellVertex A))
  obtain ⟨u', hu', hU⟩ := hlift u hu
  obtain ⟨v', hv', hV⟩ := hlift v hv
  have hh' : HasElectrodeValues h := hasElectrodeValues_depthEquiv e hh
  have hr' (z : Vertex ((k + n) + m)) : h z ∈ Icc (0 : ℝ) 1 := hrange _
  have hm' := voltageEnergy_minimizes_depthEquiv e p hmin
  have hS' := isGridStream_depthEquiv e p hS
  have hvol := hvoltage' hkn hm (hab.subcellVertex A) hbuffer hh' hr' hm' hu' hv'
  have hvEq : h v' = H (subcellVertex A v) := congrArg H hV
  have huEq : h u' = H (subcellVertex A u) := congrArg H hU
  have hscale_v := abs_sub_normalized_le (t := t) (p := p) (β := 1/p) (c := c₀) ht hE hvol
  rw [mul_one_div_cancel hp₀.ne', Real.rpow_one, hvEq, huEq] at hscale_v
  refine ⟨hscale_v, ?_⟩
  intro i j i' j' hi hj hi' hj'
  have hstr := hstream (k + n) m (hab.subcellVertex A) (hbuffer 0).1 (hbuffer 0).2
    hS' hu' hv' hi hj hi' hj'
  have huIdx (l : Fin 2) : gridIndex u' l = 3 ^ (n + m) * gridIndex A l + gridIndex u l := by
    rw [← gridIndex_vertexDepthEquiv e, hU, gridIndex_subcellVertex]
  have hvIdx (l : Fin 2) : gridIndex v' l = 3 ^ (n + m) * gridIndex A l + gridIndex v l := by
    rw [← gridIndex_vertexDepthEquiv e, hV, gridIndex_subcellVertex]
  have hstr' : |S (gridIndex u' 0 + i) (gridIndex u' 1 + j) -
      S (gridIndex v' 0 + i') (gridIndex v' 1 + j')| ≤ D * E ^ (1 / (p / (p - 1))) := hstr
  rw [huIdx 0, huIdx 1, hvIdx 0, hvIdx 1] at hstr'
  have hscale_s := abs_sub_normalized_le (t := t) (p := p) (c := s₀) ht hE hstr'
  rw [hratio] at hscale_s
  simpa only [Nat.add_assoc] using hscale_s

end AttainmentCarpet
