module

public import AttainmentCarpet.TileAreaBudget
public import AttainmentCarpet.WeakMeasureComparison
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.ContinuousOn

/-!
# The area bound on compact parts of the local voltage–stream limit

Enlarge the rectangle, then use an open neighborhood with compact
closure inside the region of tile convergence. The open-set inequality
for weak convergence transfers the finite tile area bound.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

theorem measure_compact_le_rectangle_area_of_tile_limit {X : Type*} [MetricSpace X]
    [LocallyCompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {p : ℝ} {m : ℕ → ℕ} (H : ∀ j, Vertex (m j) → ℝ)
    (x : ∀ j, ↥(edges (m j)) → X)
    (T : ∀ j, Vertex (m j) × Vertex (m j) → Set (ℝ × ℝ))
    {ν : FiniteMeasure X} (hν : Tendsto (fun j ↦ edgeEnergyFiniteMeasure p (H j) (x j)) atTop (𝓝 ν))
    (harea : ∀ j e, e ∈ edges (m j) → volume (T j e) =
      ENNReal.ofReal (|H j e.2 - H j e.1| ^ p))
    (hinterior : ∀ j e, e ∈ edges (m j) → volume (interior (T j e)) = volume (T j e))
    (hdisj : ∀ j, PairwiseDisjoint (↑(edges (m j))) (interior ∘ T j))
    {O : Set X} (hO : IsOpen O) {Φ : X → ℝ × ℝ} (hΦ : ContinuousOn Φ O)
    (hclose : ∀ L : Set X, IsCompact L → L ⊆ O → ∀ ε > (0 : ℝ),
      ∀ᶠ j in atTop, ∀ e : ↥(edges (m j)), x j e ∈ L →
        T j e.val ⊆ Metric.closedBall (Φ (x j e)) ε)
    {K : Set X} (hK : IsCompact K) (hKO : K ⊆ O)
    {a b c d : ℝ} (hKR : ∀ z ∈ K, Φ z ∈ Icc a b ×ˢ Icc c d) :
    (ν : Measure X) K ≤ volume (Icc a b ×ˢ Icc c d) := by
  let R (ε : ℝ) : Set (ℝ × ℝ) := Icc (a - 2*ε) (b + 2*ε) ×ˢ Icc (c - 2*ε) (d + 2*ε)
  have hevery (ε : ℝ) (hε : 0 < ε) : (ν : Measure X) K ≤ volume (R ε) := by
    let B : Set (ℝ × ℝ) := Ioo (a - ε) (b + ε) ×ˢ Ioo (c - ε) (d + ε)
    let U := O ∩ Φ ⁻¹' B
    have hU : IsOpen U := hΦ.isOpen_inter_preimage hO (isOpen_Ioo.prod isOpen_Ioo)
    have hKU : K ⊆ U := by
      intro z hz
      have h := hKR z hz
      exact ⟨hKO hz, ⟨⟨by linarith only [h.1.1, hε], by linarith only [h.1.2, hε]⟩,
        ⟨by linarith only [h.2.1, hε], by linarith only [h.2.2, hε]⟩⟩⟩
    obtain ⟨V, hV, hKV, hVU, hVC⟩ := exists_open_between_and_isCompact_closure hK hU hKU
    refine (measure_mono hKV).trans (measure_open_le_of_eventually_le hν hV ?_)
    filter_upwards [hclose (closure V) hVC (hVU.trans inter_subset_left) ε hε] with j hj
    let t := edgesAtPoints (x j) V
    have ht : t ⊆ edges (m j) := edgesAtPoints_subset _ _
    have hTile (e : Vertex (m j) × Vertex (m j)) (he : e ∈ t) : T j e ⊆ R ε := by
      obtain ⟨hem, hx⟩ := (mem_edgesAtPoints (x j)).mp he
      let g : ↥(edges (m j)) := ⟨e, hem⟩
      have hy : Φ (x j g) ∈ B := (hVU (subset_closure hx)).2
      intro w hw
      have hn := Metric.mem_closedBall.mp (hj g (subset_closure hx) hw)
      rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq] at hn
      obtain ⟨hh₀, hh₁⟩ := hn
      obtain ⟨l₀, r₀⟩ := abs_le.mp hh₀
      obtain ⟨l₁, r₁⟩ := abs_le.mp hh₁
      have h₀ : a - ε < (Φ (x j g)).1 ∧ (Φ (x j g)).1 < b + ε := hy.1
      have h₁ : c - ε < (Φ (x j g)).2 ∧ (Φ (x j g)).2 < d + ε := hy.2
      exact ⟨⟨by linarith only [l₀, h₀.1], by linarith only [r₀, h₀.2]⟩,
        ⟨by linarith only [l₁, h₁.1], by linarith only [r₁, h₁.2]⟩⟩
    change (edgeEnergyFiniteMeasure p (H j) (x j) : Measure X) V ≤ volume (R ε)
    rw [edgeEnergyFiniteMeasure_apply _ _ _ hV.measurableSet,
      edgeEnergyOn, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    calc
      _ = ∑ e ∈ t, volume (T j e) := Finset.sum_congr rfl fun e he ↦ (harea j e (ht he)).symm
      _ ≤ _ := sum_volume_le_of_disjoint_tile_interiors t (T j)
        (fun e he ↦ hinterior j e (ht he))
        (fun i hi k hk hik ↦ hdisj j (ht hi) (ht hk) hik) hTile
  have hvolume (ε : ℝ) : volume (R ε) =
      ENNReal.ofReal ((b + 2*ε) - (a - 2*ε)) * ENNReal.ofReal ((d + 2*ε) - (c - 2*ε)) := by
    change ((volume : Measure ℝ).prod volume) (R ε) = _
    dsimp only [R]
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]
  have hc : Continuous (fun ε ↦ volume (R ε)) := by
    simp_rw [hvolume]
    have h₁ : Continuous (fun ε : ℝ ↦ (b + 2*ε) - (a - 2*ε)) := by fun_prop
    have h₂ : Continuous (fun ε : ℝ ↦ (d + 2*ε) - (c - 2*ε)) := by fun_prop
    exact (ENNReal.continuous_ofReal.comp h₁).ennreal_mul (ENNReal.continuous_ofReal.comp h₂)
      (fun _ ↦ Or.inr ENNReal.ofReal_ne_top) (fun _ ↦ Or.inr ENNReal.ofReal_ne_top)
  have hlim : Tendsto (fun ε ↦ volume (R ε)) (𝓝[>] (0 : ℝ))
      (𝓝 (volume (Icc a b ×ˢ Icc c d))) := by
    have h := hc.continuousAt.continuousWithinAt (s := Ioi 0) (x := 0)
    change Tendsto (fun ε ↦ volume (R ε)) (𝓝[>] (0 : ℝ)) (𝓝 (volume (R 0))) at h
    simpa only [R, mul_zero, sub_zero, add_zero] using h
  have hpos : ∀ᶠ ε : ℝ in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  exact le_of_tendsto_of_tendsto tendsto_const_nhds hlim (hpos.mono hevery)

end AttainmentCarpet
