module

public import AttainmentCarpet.RestrictedOscillation

/-!
# Eventual oscillation of normalized voltage and stream on fixed model cells

All fine cells meeting a model cell have coarse prefixes touching that
cell. This includes fine cells whose only contact is at a corner.
-/

public section

open Filter Function MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]
local notation "borelIn[" θ "]" =>
  @borel Carpet (@UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ]))

theorem gridCellInCarpet_subcellVertex_subset {k m : ℕ} (a : Vertex k) (b : Vertex m) :
    gridCellInCarpet (subcellVertex a b) ⊆ gridCellInCarpet a := by
  rintro x ⟨y, hy, hx⟩
  have h := hx
  change gridMap (subcellVertex a b) y = x.val at h
  rw [gridMap_subcellVertex] at h
  exact ⟨(gridMapOnCarpet b ⟨y, hy⟩).val, (gridMapOnCarpet b ⟨y, hy⟩).property, h⟩

theorem inFineBlocks_of_nonempty_inter {n m : ℕ} (a : Vertex n) (u : Vertex (n + m))
    (h : (gridCellInCarpet u ∩ gridCellInCarpet a).Nonempty) :
    InFineBlocks (TouchingNeighborhood a) u := by
  obtain ⟨⟨b, c⟩, hbc⟩ := (bijective_subcellVertex_prod n m).2 u
  change subcellVertex b c = u at hbc
  refine ⟨b, c, ?_, hbc⟩
  by_cases hab : b = a
  · exact Or.inl hab
  · refine Or.inr ⟨Ne.symm hab, ?_⟩
    obtain ⟨z, hzu, hza⟩ := h
    exact ⟨z.val, hza, gridCellInCarpet_subcellVertex_subset b c (hbc.symm ▸ hzu)⟩

theorem exists_eventually_fixedScale_oscillation {θ θ₀ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (hθ₀ : IsQuasisymmetricIdentity dCarpet θ₀)
    {p κ M : ℝ} (hp : 1 < p) (hκ : 0 < κ) (hM : 0 ≤ M) (hreg : HasAhlforsRegularMeasure θ p)
    (hcap : ∀ m : ℕ, 0 < m → κ ≤ oppositeColumnCapacity m p) :
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    letI : BorelSpace Carpet := ⟨rfl⟩
    ∀ {ν : FiniteMeasure Carpet} (k m : ℕ → ℕ) (A : ∀ j, Vertex (k j))
      (H : ∀ j, Vertex (k j + m j) → ℝ) (S : ℕ → ℕ → ℕ → ℝ)
      (c₀ s₀ : ℕ → ℝ),
      Tendsto m atTop atTop →
      (∀ j, HasElectrodeValues (H j) ∧ (∀ z, H j z ∈ Icc (0 : ℝ) 1) ∧
        (∀ G : Vertex (k j + m j) → ℝ, HasElectrodeValues G → voltageEnergy p (H j) ≤ voltageEnergy p G) ∧
        IsGridStream (fun e ↦ signedPower p (H j e.2 - H j e.1)) (S j)) →
      (∀ x r, 0 < r → r ≤ 1 → (ν : Measure Carpet) (ballIn[θ₀] x r) ≤ ENNReal.ofReal (M * r ^ p)) →
      Tendsto (fun j ↦ edgeEnergyFiniteMeasure p
        (fun v ↦ H j (subcellVertex (A j) v) / diamIn[θ] (gridCellInCarpet (A j)))
        edgeMidpointInCarpet) atTop (𝓝 ν) →
      let g (j : ℕ) (w : Vertex (m j)) :=
        (H j (subcellVertex (A j) w) - c₀ j) / diamIn[θ] (gridCellInCarpet (A j))
      let s (j i l : ℕ) :=
        (S j (3 ^ (m j) * gridIndex (A j) 0 + i) (3 ^ (m j) * gridIndex (A j) 1 + l) - s₀ j) /
          diamIn[θ] (gridCellInCarpet (A j)) ^ (p - 1)
      ∃ C D : ℝ, 0 < C ∧ 0 < D ∧ ∀ {n : ℕ}, 2 ≤ n →
        ∀ {a b : Vertex n}, TouchingNeighborhood a b →
        (∀ l, 25 ≤ gridIndex a l ∧ gridIndex a l + 25 < 3 ^ n) →
        ∀ᶠ j in atTop, ∀ {u v : Vertex (m j)},
          (gridCellInCarpet u ∩ gridCellInCarpet a).Nonempty →
          (gridCellInCarpet v ∩ gridCellInCarpet b).Nonempty →
          |g j v - g j u| ≤ C * diamIn[θ₀] (gridCellInCarpet a) ∧
          ∀ {i₁ i₂ l₁ l₂ : ℕ}, i₁ ≤ 1 → i₂ ≤ 1 → l₁ ≤ 1 → l₂ ≤ 1 →
            |s j (gridIndex u 0 + i₁) (gridIndex u 1 + i₂) -
              s j (gridIndex v 0 + l₁) (gridIndex v 1 + l₂)| ≤
            D * diamIn[θ₀] (gridCellInCarpet a) ^ (p - 1) := by
  let : MeasurableSpace Carpet := borelIn[dCarpet]
  let : BorelSpace Carpet := ⟨rfl⟩
  intro ν k m A H S c₀ s₀ hm hHS hν hweak
  obtain ⟨C₀, D₀, hC₀, hD₀, hosc⟩ := exists_uniform_restricted_oscillation hθ hp hκ hreg hcap
  have hp₀ : 0 < p := zero_lt_one.trans hp
  let q := p / (p - 1)
  have hq : 0 < q := div_pos hp₀ (sub_pos.mpr hp)
  have hpq : p * (1 / q) = p - 1 := by dsimp [q]; field_simp [hp₀.ne', (sub_pos.mpr hp).ne']
  obtain ⟨B, hB, hmass⟩ := exists_eventually_window_mass_le_cell_diam hθ₀ hp₀ hM hweak hν
  obtain ⟨_, _, _, hpos⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  refine ⟨C₀ * B ^ (1 / p), D₀ * B ^ (1 / q), mul_pos hC₀ (Real.rpow_pos_of_pos hB _),
    mul_pos hD₀ (Real.rpow_pos_of_pos hB _), ?_⟩
  intro n hn a b hab ha
  have ha' (l : Fin 2) : (20 : ℝ) < gridIndex a l ∧ (gridIndex a l : ℝ) + 20 < (3 : ℝ) ^ n := by
    have hn₁ : 20 < gridIndex a l := (by decide : 20 < 25).trans_le (ha l).1
    have hn₂ : gridIndex a l + 20 < 3 ^ n := by have h := (ha l).2; omega
    exact ⟨by exact_mod_cast hn₁, by exact_mod_cast hn₂⟩
  filter_upwards [hm.eventually (eventually_gt_atTop n), hmass n a] with j hj hmassj
  let d := diamIn[θ₀] (gridCellInCarpet a)
  have d₀ : 0 ≤ d := @Metric.diam_nonneg Carpet _ θ₀.toPseudoMetricSpace
  have aux {K N : ℕ} (hj : n < N) (A' : Vertex K)
      (H' : Vertex (K + N) → ℝ) (S' : ℕ → ℕ → ℝ) (c s : ℝ)
      (hh : HasElectrodeValues H') (hrange : ∀ z, H' z ∈ Icc (0 : ℝ) 1)
      (hmin : ∀ G : Vertex (K + N) → ℝ, HasElectrodeValues G → voltageEnergy p H' ≤ voltageEnergy p G)
      (hS : IsGridStream (fun e ↦ signedPower p (H' e.2 - H' e.1)) S')
      (hM' : (edgeEnergyFiniteMeasure p
        (fun v ↦ H' (subcellVertex A' v) / diamIn[θ] (gridCellInCarpet A'))
        edgeMidpointInCarpet : Measure Carpet) (GridWindow a 20) ≤ ENNReal.ofReal (B * d ^ p)) :
      let t := diamIn[θ] (gridCellInCarpet A')
      let g (w : Vertex N) := (H' (subcellVertex A' w) - c) / t
      let F (i l : ℕ) :=
        (S' (3 ^ N * gridIndex A' 0 + i) (3 ^ N * gridIndex A' 1 + l) - s) / t ^ (p - 1)
      ∀ {u v : Vertex N}, (gridCellInCarpet u ∩ gridCellInCarpet a).Nonempty →
        (gridCellInCarpet v ∩ gridCellInCarpet b).Nonempty →
        |g v - g u| ≤ C₀ * B ^ (1 / p) * d ∧
        ∀ {i₁ i₂ l₁ l₂ : ℕ}, i₁ ≤ 1 → i₂ ≤ 1 → l₁ ≤ 1 → l₂ ≤ 1 →
          |F (gridIndex u 0 + i₁) (gridIndex u 1 + i₂) -
            F (gridIndex v 0 + l₁) (gridIndex v 1 + l₂)| ≤
          D₀ * B ^ (1 / q) * d ^ (p - 1) := by
    obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj.le
    have hl : 0 < l := by omega
    let t := diamIn[θ] (gridCellInCarpet A')
    have ht : 0 < t := (hpos K A').1
    let J := H' ∘ vertexDepthEquiv (Nat.add_assoc K n l)
    let E := edgeEnergyOn p J (gridWindowEdges (subcellVertex A' a) l 20) / t ^ p
    have hE : 0 ≤ E := div_nonneg
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (Real.rpow_nonneg ht.le _)
    have hnorm : ENNReal.ofReal E ≤ ENNReal.ofReal (B * d ^ p) :=
      (normalized_subcell_window_energy_le hθ p A' a H' ht ha').trans hM'
    have hle : E ≤ B * d ^ p := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hnorm
    have hpow {β : ℝ} (hβ : 0 ≤ β) : E ^ β ≤ B ^ β * d ^ (p * β) := by
      calc
        _ ≤ (B * d ^ p) ^ β := Real.rpow_le_rpow hE hle hβ
        _ = _ := by rw [Real.mul_rpow hB.le (Real.rpow_nonneg d₀ _), ← Real.rpow_mul d₀]
    dsimp only
    intro u v hu hv
    have hLiftU : InFineBlocks (fun c ↦ TouchingNeighborhood a c ∨ TouchingNeighborhood b c) u := by
      obtain ⟨c, x, hc, he⟩ := inFineBlocks_of_nonempty_inter a u hu
      exact ⟨c, x, Or.inl hc, he⟩
    have hLiftV : InFineBlocks (fun c ↦ TouchingNeighborhood a c ∨ TouchingNeighborhood b c) v := by
      obtain ⟨c, x, hc, he⟩ := inFineBlocks_of_nonempty_inter b v hv
      exact ⟨c, x, Or.inr hc, he⟩
    obtain ⟨hV, hStream⟩ := hosc A' (hn.trans (Nat.le_add_left n K)) hl hab ha
      hh hrange hmin hS c s hLiftU hLiftV
    refine ⟨hV.trans ?_, ?_⟩
    · have h := hpow (one_div_nonneg.mpr hp₀.le)
      rw [mul_one_div_cancel hp₀.ne', Real.rpow_one] at h
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h hC₀.le
    · intro i₁ i₂ l₁ l₂ hi₁ hi₂ hl₁ hl₂
      refine (hStream hi₁ hi₂ hl₁ hl₂).trans ?_
      have h := hpow (one_div_nonneg.mpr hq.le)
      rw [hpq] at h
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h hD₀.le
  obtain ⟨hh, hrange, hmin, hS⟩ := hHS j
  intro u v hu hv
  exact aux hj (A j) (H j) (S j) (c₀ j) (s₀ j) hh hrange hmin hS hmassj hu hv

end AttainmentCarpet
