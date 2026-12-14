module

public import AttainmentCarpet.SimultaneousRestrictions
public import AttainmentCarpet.EquilibriumSlits
public import AttainmentCarpet.BankBottomFaces

/-!
# Descendants of the actual equilibrium profile

The retained whole networks supply the joint approximation of any
two selected descendants. The finite energy bound uses the same
model midpoint measures as the original limit.
-/

public section

open Set Filter MeasureTheory Function
open scoped ENNReal BigOperators Topology

noncomputable section

namespace AttainmentCarpet

namespace EquilibriumInteriorArrays

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]

local instance equilibriumRestrictionsMeasurableSpace : MeasurableSpace Carpet := borelIn[dCarpet]
local instance equilibriumRestrictionsBorelSpace : BorelSpace Carpet := euclideanCarpet_borelSpace

theorem exists_equilibrium_simultaneous_restrictions {θ θ₀ : MetricSpace Carpet}
    {ν : FiniteMeasure Carpet} {p M : ℝ} {Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ}
    (W : EquilibriumInteriorArrays θ θ₀ ν p Φ) (hp : 1 < p)
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (hθ₀ : IsQuasisymmetricIdentity dCarpet θ₀)
    (hM : 0 ≤ M) (hreg : ∀ x r, 0 < r → r ≤ 1 →
      (ν : Measure Carpet) (ballIn[θ₀] x r) ≤ ENNReal.ofReal (M*r^p))
    {d : ℕ} (B : MissingBlock d) (hB : B.Valid)
    (n : ℕ → ℕ) (a : Fin 2 → ∀ j, Vertex (n j))
    (ha : ∀ i j, gridCellInCarpet (a i j) ⊆ gridCellInCarpet interiorModelCell)
    (hn : ∀ j, d ≤ n j) (hbank : ∀ i j, B.TopBankCell (hn j) (a i j))
    (v s t : Fin 2 → ℕ → ℝ) (ht : ∀ i j, 0 < t i j)
    (R : ℝ) (hR : 0 < R) (hscale : ∀ i j, diamIn[θ₀] (gridCellInCarpet (a i j)) ≤ R*t i j)
    (G : Fin 2 → Carpet → ℝ × ℝ)
    (hG : ∀ i, TendstoUniformly (fun j x ↦
      (((equilibriumOnCarpet Φ (gridMapOnCarpet (a i j) x)).1-v i j)/t i j,
      ((equilibriumOnCarpet Φ (gridMapOnCarpet (a i j) x)).2-s i j)/(t i j)^(p-1))) (G i) atTop) :
    ∃ (m : ℕ → ℕ) (T : Fin 2 → ModelTilingSource p m) (C : ℝ),
      (∀ j, j+1 ≤ m j) ∧ 0 ≤ C ∧
      (∀ i, (T i).IncidentLimit (G i)) ∧
      (∀ i j, voltageEnergy p ((T i).voltageLabel j) ≤ C) ∧
      (∀ i j, ∃ d : ℝ, ∀ z : GridCorner (m j), z.val.2 = 0 →
        (T i).streamLabel j (Quot.mk _ z) = d) := by
  let W₀ := W.toModelTilingSource hp hθ
  let F := equilibriumOnCarpet Φ
  have hM₀ : Tendsto W.m atTop atTop := tendsto_atTop_mono (fun j ↦ (W.depth j).2) tendsto_id
  have hWeak : Tendsto (fun j ↦ edgeEnergyFiniteMeasure p (W₀.voltageLabel j) edgeMidpointInCarpet) atTop (𝓝 ν) := by
    have hEq (j : ℕ) : edgeEnergyFiniteMeasure p (W₀.voltageLabel j) edgeMidpointInCarpet =
        edgeEnergyFiniteMeasure p (modelVoltage (θ := θ) (W.A j) (W.H j)) edgeMidpointInCarpet := by
      change edgeEnergyFiniteMeasure p (fun u ↦
        (W.H j (subcellVertex (W.A j) u)-W.voltageCenter j)/diamIn[θ] (gridCellInCarpet (W.A j)))
        edgeMidpointInCarpet = _
      simp_rw [sub_div]
      exact edgeEnergyFiniteMeasure_sub_const p _ _ _
    exact W.energyConvergence.congr (fun j ↦ (hEq j).symm)
  obtain ⟨C,hC,hE⟩ := exists_eventually_window_mass_le_cell_diam hθ₀ (zero_lt_one.trans hp) hM hWeak hreg
  let E (N : ℕ) := (edgeEnergyFiniteMeasure p (W₀.voltageLabel N) edgeMidpointInCarpet : Measure Carpet)
  let A := C*R^p
  have hA : 0 ≤ A := mul_nonneg hC.le (Real.rpow_nonneg hR.le _)
  let Good (j N : ℕ) := ∀ i : Fin 2, E N (gridCellInCarpet (a i j)) ≤ ENNReal.ofReal (A*(t i j)^p)
  have hGood (j : ℕ) : ∀ᶠ N in atTop, Good j N := by
    have h (i : Fin 2) : ∀ᶠ N in atTop, E N (gridCellInCarpet (a i j)) ≤ ENNReal.ofReal (A*(t i j)^p) := by
      filter_upwards [hE (n j) (a i j)] with N hN
      apply (measure_mono ((gridCellInCarpet_subset_gridWindow (a i j)).trans
        (gridWindow_mono (a i j) (by norm_num : (1:ℝ) ≤ 20)))).trans (hN.trans ?_)
      apply ENNReal.ofReal_le_ofReal
      have h := Real.rpow_le_rpow
        (@Metric.diam_nonneg Carpet (gridCellInCarpet (a i j)) pMetric[θ₀]) (hscale i j) (zero_le_one.trans hp.le)
      rw [Real.mul_rpow hR.le (ht i j).le] at h
      simpa only [A,mul_assoc] using mul_le_mul_of_nonneg_left h hC.le
    filter_upwards [h 0,h 1] with N h₀ h₁ i
    fin_cases i
    · exact h₀
    · exact h₁
  have hV : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ x ∈ gridCellInCarpet interiorModelCell, ∀ u : Vertex (W.m j),
      x ∈ gridCellInCarpet u → |W₀.voltageLabel j u-(F x).1| < ε := by
    intro ε hε
    filter_upwards [W.modelTilingSource_incident_on_interior hp hθ ε hε] with j hj x hx u hxu
    change |W₀.voltageLabel j u-(equilibriumOnCarpet Φ x).1| < ε
    rw [equilibriumOnCarpet_eq Φ x hx]
    exact (hj ⟨x,hx⟩ u hxu).1
  have hS : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ x ∈ gridCellInCarpet interiorModelCell, ∀ u : Vertex (W.m j),
      ∀ f : GridFace (W.m j), x ∈ gridCellInCarpet u → CellTouchesFace u f → |W₀.streamLabel j f-(F x).2| < ε := by
    intro ε hε
    filter_upwards [W.modelTilingSource_incident_on_interior hp hθ ε hε] with j hj x hx u f hxu huf
    change |W₀.streamLabel j f-(equilibriumOnCarpet Φ x).2| < ε
    rw [equilibriumOnCarpet_eq Φ x hx]
    exact (hj ⟨x,hx⟩ u hxu).2 f huf
  obtain ⟨σ,m,he,_,hm,hσ,hlim⟩ := W₀.exists_simultaneous_restrictions hM₀ F hV hS n a ha v s t ht G hG Good hGood
  let T (i : Fin 2) := W₀.restrictNormalized σ n m he (a i) (v i) (s i) (t i) (ht i)
  refine ⟨m,T,A,hm,hA,hlim,?_ ,?_⟩
  · intro i j
    exact W₀.restrictNormalized_voltageEnergy_le σ n m he (a i) (v i) (s i) (t i) (ht i) j hA (hσ j i)
  · intro i j
    exact W₀.restrictNormalized_stream_bottom_constant σ n m he (a i) (v i) (s i) (t i) (ht i) B hB hn (hbank i) j

end EquilibriumInteriorArrays

end AttainmentCarpet

end
