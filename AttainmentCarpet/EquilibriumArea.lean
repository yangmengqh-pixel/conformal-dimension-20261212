module

public import AttainmentCarpet.EquilibriumIncidentLimits
public import AttainmentCarpet.RestrictedTiles
public import AttainmentCarpet.LimitTileArea
public import AttainmentCarpet.TileCounting

/-!
# Area control for the actual equilibrium arrays

The centered internal midpoint energies have the same weak limit.
Conjugacy and disjointness of the original tiles pass to the rescaled
tiles with their inherited incident labels.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "borelIn[" θ "]" =>
  @borel Carpet (@UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ]))

theorem edgeEnergyFiniteMeasure_sub_const {X : Type*} [MeasurableSpace X] {n : ℕ}
    (p c : ℝ) (H : Vertex n → ℝ) (x : ↥(edges n) → X) :
    edgeEnergyFiniteMeasure p (fun v ↦ H v - c) x = edgeEnergyFiniteMeasure p H x := by
  apply FiniteMeasure.toMeasure_injective
  ext V hV
  rw [edgeEnergyFiniteMeasure_apply _ _ _ hV, edgeEnergyFiniteMeasure_apply _ _ _ hV]
  simp only [edgeEnergyOn, sub_sub_sub_cancel_right]

theorem measure_compact_le_rectangle_area_of_equilibrium_arrays {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {p : ℝ} (hp : 1 < p)
    (k m : ℕ → ℕ) (A : ∀ j, Vertex (k j)) (H : ∀ j, Vertex (k j + m j) → ℝ)
    (S : ℕ → ℕ → ℕ → ℝ) (c₀ s₀ : ℕ → ℝ)
    (hN : ∀ j, 0 < k j + m j)
    (hH : ∀ j, HasElectrodeValues (H j) ∧ (∀ b, H j b ∈ Icc 0 1) ∧
      IsGridStream (fun e ↦ signedPower p (H j e.2 - H j e.1)) (S j) ∧
      S j 0 0 ≤ S j 0 (3 ^ (k j + m j)))
    {l : ℕ} (B : Vertex l) (Φ : gridCellInCarpet B → ℝ × ℝ) (hΦ : Continuous Φ) :
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    letI : BorelSpace Carpet := ⟨rfl⟩
    ∀ {ν : FiniteMeasure Carpet},
    Tendsto (fun j ↦ edgeEnergyFiniteMeasure p (modelVoltage (θ := θ) (A j) (H j)) edgeMidpointInCarpet)
      atTop (𝓝 ν) →
    (∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ (x : gridCellInCarpet B) (u : Vertex (m j)),
      x.val ∈ gridCellInCarpet u → ∀ {i a : ℕ}, i ≤ 1 → a ≤ 1 →
      let t := diamIn[θ] (gridCellInCarpet (A j))
      let g (v : Vertex (m j)) := (H j (subcellVertex (A j) v) - c₀ j) / t
      let F (i a : ℕ) :=
        (S j (3 ^ (m j) * gridIndex (A j) 0 + i) (3 ^ (m j) * gridIndex (A j) 1 + a) - s₀ j) /
          t ^ (p - 1)
      dist (Φ x) (incidentValue g F u i a) < ε) →
    ∀ {K : Set Carpet}, IsCompact K → (hK : K ⊆ gridCellInterior B) →
    ∀ {a b c d : ℝ}, (∀ x (hx : x ∈ K), Φ ⟨x, gridCellInterior_subset B (hK hx)⟩ ∈ Icc a b ×ˢ Icc c d) →
      (ν : Measure Carpet) K ≤ volume (Icc a b ×ˢ Icc c d) := by
  classical
  let : MeasurableSpace Carpet := borelIn[dCarpet]
  let : BorelSpace Carpet := ⟨rfl⟩
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  intro ν hweak hconv K hK hKB a b c d hbox
  obtain ⟨_, _, _, hpos⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  let t (j : ℕ) := diamIn[θ] (gridCellInCarpet (A j))
  have ht (j : ℕ) : 0 < t j := (hpos (k j) (A j)).1
  let g (j : ℕ) (v : Vertex (m j)) := (H j (subcellVertex (A j) v) - c₀ j) / t j
  let F (j i a : ℕ) :=
    (S j (3 ^ (m j) * gridIndex (A j) 0 + i) (3 ^ (m j) * gridIndex (A j) 1 + a) - s₀ j) /
      t j ^ (p - 1)
  let T (j : ℕ) := cornerTile (g j) (F j)
  let O := gridCellInterior B
  let Ψ (x : Carpet) : ℝ × ℝ := if h : x ∈ gridCellInCarpet B then Φ ⟨x,h⟩ else 0
  have hΨ : ContinuousOn Ψ (gridCellInCarpet B) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    have h : (gridCellInCarpet B).domRestrict Ψ = Φ := by
      funext x
      change (if h : x.val ∈ gridCellInCarpet B then Φ ⟨x.val,h⟩ else 0) = Φ x
      rw [dite_eq_left x.property]
    rwa [h]
  have hweak' : Tendsto (fun j ↦ edgeEnergyFiniteMeasure p (g j) edgeMidpointInCarpet) atTop (𝓝 ν) := by
    have h (j : ℕ) : g j = fun v ↦ modelVoltage (θ := θ) (A j) (H j) v - c₀ j / t j := by
      funext v
      exact sub_div _ _ _
    simp_rw [h, edgeEnergyFiniteMeasure_sub_const]
    exact hweak
  have hdisj (j : ℕ) : PairwiseDisjoint (↑(edges (m j))) (interior ∘ T j) := by
    obtain ⟨hh, hrange, hS, hheight⟩ := hH j
    exact restricted_cornerTiles_disjoint_interiors (A j) p (ht j) (c₀ j) (s₀ j) (H j) (S j) hS
      (fun _ he _ hf hne ↦ edgeTiles_disjoint_interiors (hN j) hp hh hrange hS hheight he hf hne)
  have harea (j : ℕ) (e : Vertex (m j) × Vertex (m j)) (he : e ∈ edges (m j)) :
      volume (T j e) = ENNReal.ofReal (|g j e.2 - g j e.1| ^ p) :=
    restricted_cornerTile_volume (A j) (zero_lt_one.trans hp) (ht j) (c₀ j) (s₀ j) (H j) (S j)
      (hH j).2.2.1 ⟨e,he⟩
  have hclose (L : Set Carpet) (_ : IsCompact L) (hLO : L ⊆ O) (ε : ℝ) (hε : 0 < ε) :
      ∀ᶠ j in atTop, ∀ e : ↥(edges (m j)), edgeMidpointInCarpet e ∈ L →
        T j e.val ⊆ Metric.closedBall (Ψ (edgeMidpointInCarpet e)) ε := by
    filter_upwards [hconv ε hε] with j hj
    intro e he
    let x := edgeMidpointInCarpet e
    have hx : x ∈ gridCellInCarpet B := gridCellInterior_subset B (hLO he)
    let w : gridCellInCarpet B := ⟨x,hx⟩
    have hΨx : Ψ (edgeMidpointInCarpet e) = Φ w := dite_eq_left hx
    have hm := edgeMidpointInCarpet_mem_cells e
    rw [hΨx]
    apply cornerTile_subset_closedBall_of_limits
    · have h₁ := hj w e.val.1 hm.1 (i := 0) (a := 0) (by decide) (by decide)
      have h₂ := hj w e.val.2 hm.2 (i := 0) (a := 0) (by decide) (by decide)
      change dist (Φ w) (incidentValue (g j) (F j) e.val.1 0 0) < ε at h₁
      change dist (Φ w) (incidentValue (g j) (F j) e.val.2 0 0) < ε at h₂
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h₁ h₂
      change |(Φ w).1 - g j e.val.1| < ε ∧ _ at h₁
      change |(Φ w).1 - g j e.val.2| < ε ∧ _ at h₂
      rw [abs_sub_comm (g j e.val.1), abs_sub_comm (g j e.val.2)]
      exact ⟨h₁.1.le, h₂.1.le⟩
    · intro i a hi ha
      have h₁ := hj w e.val.1 hm.1 hi ha
      change dist (Φ w) (incidentValue (g j) (F j) e.val.1 i a) < ε at h₁
      rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at h₁
      change _ ∧ |(Φ w).2 - F j (gridIndex e.val.1 0 + i) (gridIndex e.val.1 1 + a)| < ε at h₁
      rw [abs_sub_comm (F j _ _)]
      exact h₁.2.le
  exact @measure_compact_le_rectangle_area_of_tile_limit Carpet dCarpet (by infer_instance) _ _ p m
    g (fun _ ↦ edgeMidpointInCarpet) T ν
    hweak' harea (fun j e _ ↦ volume_interior_cornerTile (g j) (F j) e) hdisj
    O (isOpen_gridCellInterior B) Ψ (hΨ.mono (gridCellInterior_subset B)) hclose K hK hKB a b c d
    (fun x hx ↦ by
      have hx' := gridCellInterior_subset B (hKB hx)
      simpa only [Ψ, dite_eq_left hx'] using hbox x hx)

end AttainmentCarpet
