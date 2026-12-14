module

public import AttainmentCarpet.FineGridWindows
public import AttainmentCarpet.IncidentStreamSteps

/-!
# Uniform local stream estimates from quasisymmetric cutoffs

The sampled cutoff is one throughout the buffered core and its neighbors.
Its energy is uniformly bounded by packing the fine cells in a ball.
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "diamIn[" θ "]" => @Metric.diam Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ)

theorem sample_on_left_column_outside_gridWindow {k m : ℕ} {a : Vertex k} {u : Vertex (k + m)}
    (ha : 25 ≤ gridIndex a 0) (hu : u.val.1.val = 0)
    {z : Carpet} (hz : z ∈ gridCellInCarpet u) : z ∉ GridWindow a 10 := by
  intro hw
  have hc := coarse_scaled_cell_coordinate_bounds hz 0
  change gridIndex u 0 = 0 at hu
  rw [hu, Nat.cast_zero, zero_add] at hc
  have hM : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
  have he : (25 : ℝ) ≤ gridIndex a 0 := by exact_mod_cast ha
  have h := (abs_le.mp (hw 0)).1
  have hpos : (2 : ℝ) ≤ (3 : ℝ) ^ k * z.val 0 := by linarith only [he, h]
  have hs := mul_le_mul hM hpos zero_le_two (by positivity : 0 ≤ (3 : ℝ) ^ m)
  nlinarith only [hc.2, hs, he, h, hM, hpos]

theorem sample_on_right_column_outside_gridWindow {k m : ℕ} {a : Vertex k} {u : Vertex (k + m)}
    (ha : gridIndex a 0 + 25 < 3 ^ k) (hu : u.val.1.val + 1 = 3 ^ (k + m))
    {z : Carpet} (hz : z ∈ gridCellInCarpet u) : z ∉ GridWindow a 10 := by
  intro hw
  have hc := (coarse_scaled_cell_coordinate_bounds hz 0).1
  have hu' : (gridIndex u 0 : ℝ) + 1 = (3 : ℝ) ^ m * (3 : ℝ) ^ k := by
    change gridIndex u 0 + 1 = _ at hu
    rw [pow_add, mul_comm] at hu
    exact_mod_cast hu
  have ha' : (gridIndex a 0 : ℝ) + 25 < (3 : ℝ) ^ k := by exact_mod_cast ha
  have h := (abs_le.mp (hw 0)).2
  have hx : (3 : ℝ) ^ k * z.val 0 ≤ (3 : ℝ) ^ k - 2 := by linarith only [ha', h]
  have hM : (1 : ℝ) ≤ 3 ^ m := one_le_pow₀ (by norm_num)
  have hs := mul_le_mul_of_nonneg_left hx (by positivity : (0 : ℝ) ≤ 3 ^ m)
  rw [mul_sub] at hs
  nlinarith only [hc, hu', hs, hM]

theorem exists_uniform_window_cutoff {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {p : ℝ} (hp : 1 < p)
    (hreg : HasAhlforsRegularMeasure θ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (k m : ℕ) (a : Vertex k),
      25 ≤ gridIndex a 0 → gridIndex a 0 + 25 < 3 ^ k →
      ∃ φ : Vertex (k + m) → ℝ, (∀ z, 0 ≤ φ z) ∧
        (∀ z : Vertex (k + m), z.val.1.val = 0 → φ z = 0) ∧
        (∀ z : Vertex (k + m), z.val.1.val + 1 = 3 ^ (k + m) → φ z = 0) ∧
        (∀ v, gridCellInCarpet v ⊆ GridWindow a 4 → φ v = 1) ∧
        (∀ e ∈ edges (k + m) \ gridWindowEdges a m 20, φ e.2 = φ e.1) ∧
        edgeEnergyOn p φ (gridWindowEdges a m 20) ≤ K := by
  classical
  obtain ⟨c, hc, hcut⟩ := exists_quasisymmetric_gridWindow_cutoff hθ
  obtain ⟨B, hB, hball⟩ := exists_quasisymmetric_gridWindow_ball hθ
  obtain ⟨Kp, hKp, hpacking⟩ := exists_ahlfors_gridCell_packing (zero_lt_one.trans hp) hθ hreg
  obtain ⟨_, _, _, hpos⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  let K := ((B / c) ^ p * (2 : ℝ) ^ (p - 1) * 18) * Kp
  have hK : 0 < K := by dsimp [K]; positivity
  refine ⟨K, hK, fun k m a hlo hhi ↦ ?_⟩
  let d := diamIn[θ] (gridCellInCarpet a)
  have hd : 0 < d := (hpos k a).1
  obtain ⟨f, hf₀, hf₁, hfzero, hLip⟩ := hcut k a
  obtain ⟨y, _, hy⟩ := hball k a
  have hx (v : Vertex (k + m)) : ∃ w ∈ gridCellInCarpet v, True := by
    obtain ⟨w, _, hw, _, _, _⟩ := euclidean_cell_interior_ball v
    exact ⟨w, hw, trivial⟩
  choose x hx _ using hx
  let φ (v : Vertex (k + m)) := f (x v)
  let t := gridWindowEdges a m 20
  refine ⟨φ, fun v ↦ hf₀ _, fun v hv ↦ hfzero _ (sample_on_left_column_outside_gridWindow hlo hv (hx v)),
    fun v hv ↦ hfzero _ (sample_on_right_column_outside_gridWindow hhi hv (hx v)), ?_, ?_, ?_⟩
  · intro v hv
    exact hf₁ _ (hv (hx v))
  · intro e he
    obtain ⟨hee, het⟩ := Finset.mem_sdiff.mp he
    have hAdj : (sideGraph (k + m)).Adj e.1 e.2 := Or.inl (Finset.mem_filter.mp hee).2
    have hwindow (u v : Vertex (k + m)) (huv : u = v ∨ (sideGraph (k + m)).Adj u v)
        (hu : x u ∈ GridWindow a 10) : gridCellInCarpet v ⊆ GridWindow a 20 :=
      (gridCell_subset_enlarged_gridWindow huv (hx u) hu).trans (gridWindow_mono a (by norm_num))
    have h₁ : x e.1 ∉ GridWindow a 10 := fun h ↦ het (Finset.mem_filter.mpr
      ⟨hee, hwindow _ _ (Or.inl rfl) h, hwindow _ _ (Or.inr hAdj) h⟩)
    have h₂ : x e.2 ∉ GridWindow a 10 := fun h ↦ het (Finset.mem_filter.mpr
      ⟨hee, hwindow _ _ (Or.inr hAdj.symm) h, hwindow _ _ (Or.inl rfl) h⟩)
    exact (hfzero _ h₂).trans (hfzero _ h₁).symm
  · let s := (Finset.univ : Finset (Vertex (k + m))).filter fun v ↦ gridCellInCarpet v ⊆ GridWindow a 20
    have hcell (e : Vertex (k + m) × Vertex (k + m)) (he : e ∈ t) : e.1 ∈ s ∧ e.2 ∈ s := by
      have h := (Finset.mem_filter.mp he).2
      exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.2⟩⟩
    have hL : 0 ≤ (c * d)⁻¹ := inv_nonneg.mpr (mul_nonneg hc.le hd.le)
    have he := sampled_energy_le_diam_sum hθ hp.le hL f hLip x hx t (gridWindowEdges_subset a m 20) s hcell
    have hpck := hpacking (k + m) s y (B * d) (mul_pos hB hd)
      (fun v hv ↦ (Finset.mem_filter.mp hv).2.trans hy)
    let L := (c * d)⁻¹
    change edgeEnergyOn p φ t ≤ K
    calc
      _ ≤ (L ^ p * (2 : ℝ) ^ (p - 1) * 18) *
        ∑ v ∈ s, (diamIn[θ] (gridCellInCarpet v)) ^ p := he
      _ ≤ (L ^ p * (2 : ℝ) ^ (p - 1) * 18) * (Kp * (B * d) ^ p) :=
        mul_le_mul_of_nonneg_left hpck (by positivity)
      _ = K := by
        have hprod : L * (B * d) = B / c := by
          unfold L
          field_simp [hc.ne', hd.ne']
        have hpow := Real.mul_rpow hL (mul_nonneg hB.le hd.le) (z := p)
        rw [hprod] at hpow
        unfold K
        rw [hpow]
        ring

theorem exists_uniform_buffered_cutoff {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {p : ℝ} (hp : 1 < p)
    (hreg : HasAhlforsRegularMeasure θ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (k m : ℕ) {a b : Vertex k}, TouchingNeighborhood a b →
      25 ≤ gridIndex a 0 → gridIndex a 0 + 25 < 3 ^ k →
      ∃ φ : Vertex (k + m) → ℝ, (∀ z, 0 ≤ φ z) ∧
        (∀ z : Vertex (k + m), z.val.1.val = 0 → φ z = 0) ∧
        (∀ z : Vertex (k + m), z.val.1.val + 1 = 3 ^ (k + m) → φ z = 0) ∧
        (∀ u, InFineBlocks (fun c ↦ TouchingNeighborhood a c ∨ TouchingNeighborhood b c) u →
          ∀ v, u = v ∨ (sideGraph (k + m)).Adj u v → φ v = 1) ∧
        (∀ e ∈ edges (k + m) \ gridWindowEdges a m 20, φ e.2 = φ e.1) ∧
        edgeEnergyOn p φ (gridWindowEdges a m 20) ≤ K := by
  obtain ⟨K, hK, hcut⟩ := exists_uniform_window_cutoff hθ hp hreg
  refine ⟨K, hK, ?_⟩
  intro k m a b hab hlo hhi
  obtain ⟨φ, hφ, hφ₀, hφ₁, hwindow, hsupp, henergy⟩ := hcut k m a hlo hhi
  exact ⟨φ, hφ, hφ₀, hφ₁, fun u hu v huv ↦ hwindow v
    (gridCell_subset_inner_gridWindow_of_buffered hab hu huv), hsupp, henergy⟩

theorem window_cutoff_one_at_midpoint_endpoints {k m : ℕ} (a : Vertex k)
    {φ : Vertex (k + m) → ℝ} (hφ : ∀ v, gridCellInCarpet v ⊆ GridWindow a 4 → φ v = 1)
    (e : ↥(edges (k + m))) (he : edgeMidpointInCarpet e ∈ GridWindow a 2) :
    φ e.val.1 = 1 ∧ φ e.val.2 = 1 := by
  obtain ⟨h₁, h₂⟩ := edgeMidpointInCarpet_mem_cells e
  constructor
  · apply hφ
    simpa only [show (2 : ℝ) + 2 = 4 by norm_num] using
      gridCell_subset_enlarged_gridWindow (Or.inl rfl) h₁ he
  · apply hφ
    simpa only [show (2 : ℝ) + 2 = 4 by norm_num] using
      gridCell_subset_enlarged_gridWindow (Or.inl rfl) h₂ he

theorem exists_uniform_buffered_stream_bound {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {p : ℝ} (hp : 1 < p)
    (hreg : HasAhlforsRegularMeasure θ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (k m : ℕ) {a b : Vertex k}, TouchingNeighborhood a b →
      25 ≤ gridIndex a 0 → gridIndex a 0 + 25 < 3 ^ k →
      ∀ {h : Vertex (k + m) → ℝ} {S : ℕ → ℕ → ℝ},
      IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S →
      ∀ {u v : Vertex (k + m)},
      InFineBlocks (fun c ↦ TouchingNeighborhood a c ∨ TouchingNeighborhood b c) u →
      InFineBlocks (fun c ↦ TouchingNeighborhood a c ∨ TouchingNeighborhood b c) v →
      ∀ {i j i' j' : ℕ}, i ≤ 1 → j ≤ 1 → i' ≤ 1 → j' ≤ 1 →
      |S (u.val.1.val + i) (u.val.2.val + j) - S (v.val.1.val + i') (v.val.2.val + j')| ≤
        K * edgeEnergyOn p h (gridWindowEdges a m 20) ^ (1 / (p / (p - 1))) := by
  obtain ⟨K, hK, hcut⟩ := exists_uniform_buffered_cutoff hθ hp hreg
  refine ⟨K ^ (1 / p), Real.rpow_pos_of_pos hK _, ?_⟩
  intro k m a b hab hlo hhi h S hS u v hu hv i j i' j' hi hj hi' hj'
  obtain ⟨φ, hφ, hφ₀, hφ₁, hcover, hsupp, henergy⟩ := hcut k m hab hlo hhi
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hpath := sideConnected_fineBlocks (m := m) (sideConnected_union_touchingNeighborhoods hab) u v hu hv
  have hsteps := streamSteps_of_connected_vertices hS (fun u hu ↦ hcover u hu u (Or.inl rfl))
    (fun u hu v huv ↦ hcover u hu v (Or.inr huv)) hφ₀ hφ₁ hu hv hpath hi hj hi' hj'
  have he : 0 ≤ edgeEnergyOn p h (gridWindowEdges a m 20) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have heφ : 0 ≤ edgeEnergyOn p φ (gridWindowEdges a m 20) :=
    Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  exact (abs_stream_sub_le_localEnergy hp hS hφ hφ₀ hφ₁ (gridWindowEdges_subset a m 20)
    hsupp hsteps).trans (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow heφ henergy (one_div_nonneg.mpr hp₀.le)) (Real.rpow_nonneg he _))

end AttainmentCarpet
