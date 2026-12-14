module

public import AttainmentCarpet.RestrictedSlab
public import AttainmentCarpet.EquilibriumArea

/-!
# Limiting slab estimate in the inner window of a model cell

All fine midpoints in the open slab are tested at once. Uniform
voltage convergence allows an arbitrarily small increase in slab width.
The open-set inequality for weak convergence then gives the limit bound.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]
local notation "borelIn[" θ "]" =>
  @borel Carpet (@UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ]))

theorem exists_measurable_slab_window_bound {θ θ₀ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (hθ₀ : IsQuasisymmetricIdentity dCarpet θ₀)
    {p M : ℝ} (hp : 1 < p) (hM : 0 ≤ M) (hreg : HasAhlforsRegularMeasure θ p)
    (k m : ℕ → ℕ) (A : ∀ j, Vertex (k j)) (H : ∀ j, Vertex (k j + m j) → ℝ)
    (c₀ : ℕ → ℝ) (hm : Tendsto m atTop atTop)
    (hH : ∀ j, HasElectrodeValues (H j) ∧ ∀ G : Vertex (k j + m j) → ℝ,
      HasElectrodeValues G → voltageEnergy p (H j) ≤ voltageEnergy p G)
    {l : ℕ} (B : Vertex l) (U : gridCellInCarpet B → ℝ) :
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    letI : BorelSpace Carpet := ⟨rfl⟩
    ∀ {ν : FiniteMeasure Carpet},
      Tendsto (fun j ↦ edgeEnergyFiniteMeasure p (modelVoltage (θ := θ) (A j) (H j)) edgeMidpointInCarpet)
        atTop (𝓝 ν) →
      (∀ x r, 0 < r → r ≤ 1 → (ν : Measure Carpet) (ballIn[θ₀] x r) ≤ ENNReal.ofReal (M * r ^ p)) →
      (∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ (x : gridCellInCarpet B) (u : Vertex (m j)),
        x.val ∈ gridCellInCarpet u →
        |(H j (subcellVertex (A j) u) - c₀ j) / diamIn[θ] (gridCellInCarpet (A j)) - U x| < ε) →
      ∃ C : ℝ, 0 < C ∧ ∀ {n : ℕ} (a : Vertex n),
        (∀ l, 25 ≤ gridIndex a l ∧ gridIndex a l + 25 < 3 ^ n) →
        ∀ {V : Set Carpet}, IsOpen V → (hVB : V ⊆ gridCellInCarpet B) →
          V ⊆ GridWindow a 2 → ∀ {r z : ℝ}, 0 ≤ r →
          (∀ x (hx : x ∈ V), |U ⟨x,hVB hx⟩ - z| ≤ r) →
          (ν : Measure Carpet) V ≤ ENNReal.ofReal (r * (C * diamIn[θ₀] (gridCellInCarpet a) ^ (p - 1))) := by
  let : MeasurableSpace Carpet := borelIn[dCarpet]
  let : BorelSpace Carpet := ⟨rfl⟩
  intro ν hweak hν hconv
  obtain ⟨K, hK, hcut⟩ := exists_uniform_fixedWindow_slab_energy_of_restriction hθ hp hreg
  obtain ⟨_, _, _, hpos⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  have hp₀ : 0 < p := zero_lt_one.trans hp
  let q := p / (p - 1)
  have hq : 0 < q := div_pos hp₀ (sub_pos.mpr hp)
  have hpq : p * (1 / q) = p - 1 := by dsimp [q]; field_simp [hp₀.ne', (sub_pos.mpr hp).ne']
  obtain ⟨L, hL, hmass⟩ := exists_eventually_window_mass_le_cell_diam hθ₀ hp₀ hM hweak hν
  let C := K * L ^ (1 / q)
  have hC : 0 < C := mul_pos hK (Real.rpow_pos_of_pos hL _)
  let t (j : ℕ) := diamIn[θ] (gridCellInCarpet (A j))
  let g (j : ℕ) (v : Vertex (m j)) := (H j (subcellVertex (A j) v) - c₀ j) / t j
  have hweak' : Tendsto (fun j ↦ edgeEnergyFiniteMeasure p (g j) edgeMidpointInCarpet) atTop (𝓝 ν) := by
    have hg (j : ℕ) : g j = fun v ↦ modelVoltage (θ := θ) (A j) (H j) v - c₀ j / t j := by
      funext v
      exact sub_div _ _ _
    simp_rw [hg, edgeEnergyFiniteMeasure_sub_const]
    exact hweak
  refine ⟨C, hC, ?_⟩
  intro n a ha V hV hVB hWin r z hr hslab
  let d := diamIn[θ₀] (gridCellInCarpet a)
  have hd : 0 ≤ d := @Metric.diam_nonneg Carpet _ θ₀.toPseudoMetricSpace
  have ha' (j : Fin 2) : (20 : ℝ) < gridIndex a j ∧ (gridIndex a j : ℝ) + 20 < (3 : ℝ) ^ n := by
    have hlo : 20 < gridIndex a j := (by decide : 20 < 25).trans_le (ha j).1
    have hhi : gridIndex a j + 20 < 3 ^ n := by have hh := (ha j).2; omega
    exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
  have hfinite {K D : ℕ} (hD : n ≤ D) (A' : Vertex K)
      (H' : Vertex (K + D) → ℝ) (c : ℝ)
      (hHa : HasElectrodeValues H')
      (hmin : ∀ G : Vertex (K + D) → ℝ, HasElectrodeValues G → voltageEnergy p H' ≤ voltageEnergy p G)
      (hM' : (edgeEnergyFiniteMeasure p (modelVoltage (θ := θ) A' H') edgeMidpointInCarpet : Measure Carpet)
        (GridWindow a 20) ≤ ENNReal.ofReal (L * d ^ p))
      (δ : ℝ) (hδ : 0 < δ)
      (hε : ∀ (x : gridCellInCarpet B) (u : Vertex D), x.val ∈ gridCellInCarpet u →
        |(H' (subcellVertex A' u) - c) / diamIn[θ] (gridCellInCarpet A') - U x| < δ) :
      let G (v : Vertex D) := (H' (subcellVertex A' v) - c) / diamIn[θ] (gridCellInCarpet A')
      (edgeEnergyFiniteMeasure p G edgeMidpointInCarpet : Measure Carpet) V ≤
        ENNReal.ofReal ((r + δ) * (C * d ^ (p - 1))) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hD
    let T := diamIn[θ] (gridCellInCarpet A')
    let G (v : Vertex (n + m)) := (H' (subcellVertex A' v) - c) / T
    let w := edgesAtPoints (n := n + m) edgeMidpointInCarpet V
    let E := edgeEnergyOn p (H' ∘ vertexDepthEquiv (Nat.add_assoc K n m))
      (gridWindowEdges (subcellVertex A' a) m 20) / T ^ p
    have hT : 0 < T := (hpos K A').1
    have hE : 0 ≤ E := div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Real.rpow_nonneg hT.le _)
    have hnorm : ENNReal.ofReal E ≤ ENNReal.ofReal (L * d ^ p) :=
      (normalized_subcell_window_energy_le hθ p A' a H' hT ha').trans hM'
    have hle : E ≤ L * d ^ p := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hnorm
    have hEp : E ^ (1 / q) ≤ L ^ (1 / q) * d ^ (p - 1) := by
      refine (Real.rpow_le_rpow hE hle (one_div_nonneg.mpr hq.le)).trans_eq ?_
      rw [Real.mul_rpow hL.le (Real.rpow_nonneg hd _), ← Real.rpow_mul hd, hpq]
    have hw (e : Vertex (n + m) × Vertex (n + m)) (he : e ∈ w) :
        ∃ he' : e ∈ edges (n + m), edgeMidpointInCarpet ⟨e,he'⟩ ∈ GridWindow a 2 := by
      obtain ⟨he', hx⟩ := (mem_edgesAtPoints _).mp he
      exact ⟨he', hWin hx⟩
    have hslab' (e : Vertex (n + m) × Vertex (n + m)) (he : e ∈ w) :
        |G e.1 - z| ≤ r + δ ∧ |G e.2 - z| ≤ r + δ := by
      obtain ⟨hem, hmem⟩ := (mem_edgesAtPoints _).mp he
      let F : ↥(edges (n + m)) := ⟨e,hem⟩
      let x : gridCellInCarpet B := ⟨edgeMidpointInCarpet F, hVB hmem⟩
      obtain ⟨h₁,h₂⟩ := edgeMidpointInCarpet_mem_cells F
      have ha₁ := hε x e.1 h₁
      have ha₂ := hε x e.2 h₂
      have h := hslab x.val hmem
      refine ⟨(abs_sub_le (G e.1) (U x) z).trans ?_, (abs_sub_le (G e.2) (U x) z).trans ?_⟩
      · exact (add_le_add ha₁.le h).trans_eq (add_comm _ _)
      · exact (add_le_add ha₂.le h).trans_eq (add_comm _ _)
    have h := hcut A' a ha hHa hmin c (add_nonneg hr hδ.le) w hw hslab'
    change (edgeEnergyFiniteMeasure p G edgeMidpointInCarpet : Measure Carpet) V ≤ _
    rw [edgeEnergyFiniteMeasure_apply _ _ _ hV.measurableSet]
    apply ENNReal.ofReal_le_ofReal
    refine h.trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hEp hK.le) (add_nonneg hr hδ.le) |>.trans_eq ?_)
    dsimp only [C]
    rw [mul_assoc]
  have hU (δ : ℝ) (hδ : 0 < δ) :
      (ν : Measure Carpet) V ≤ ENNReal.ofReal ((r + δ) * (C * d ^ (p - 1))) := by
    apply @measure_open_le_of_eventually_le Carpet ℕ dCarpet _ _ _ _ _ _ hweak' V hV
    filter_upwards [hconv δ hδ, hm.eventually (eventually_ge_atTop n), hmass n a] with j hj hmj hmassj
    exact hfinite hmj (A j) (H j) (c₀ j) (hH j).1 (hH j).2 hmassj δ hδ hj
  let f (δ : ℝ) := ENNReal.ofReal ((r + δ) * (C * d ^ (p - 1)))
  have hfcont : Continuous f := ENNReal.continuous_ofReal.comp (by fun_prop)
  have hf₀ : f 0 = ENNReal.ofReal (r * (C * d ^ (p - 1))) := by simp [f]
  have hlim := (hfcont.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Ioi (0 : ℝ)))
  have hδ : ∀ᶠ δ : ℝ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  rw [← hf₀]
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (hδ.mono hU)

end AttainmentCarpet
