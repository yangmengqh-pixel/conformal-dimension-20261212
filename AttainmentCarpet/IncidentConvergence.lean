module

public import AttainmentCarpet.ModelCellSamples
public import AttainmentCarpet.CarpetConnected
public import AttainmentCarpet.CenteredBounds

/-!
# Uniform convergence at every incident corner on an interior cell

Center the arrays at one fixed physical point. The estimates on
touching coarse cells give a uniform modulus on the compact interior
cell, including all fine labels of boundary points.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "diamIn[" θ "]" => @Metric.diam Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ)

/-- The voltage label of a cell paired with the stream label at a specified corner. -/
@[expose] def incidentValue {n : ℕ} (g : Vertex n → ℝ) (s : ℕ → ℕ → ℝ)
    (u : Vertex n) (i j : ℕ) : ℝ × ℝ :=
  (g u, s (gridIndex u 0 + i) (gridIndex u 1 + j))

theorem exists_uniform_incident_subseq_on_cell {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {p C D : ℝ} (hp : 1 < p)
    {k : ℕ} (A : Vertex k) (hA : ∀ l, 1 ≤ gridIndex A l ∧ gridIndex A l + 1 < 3 ^ k)
    (m : ℕ → ℕ) (g : ∀ j, Vertex (m j) → ℝ) (s : ℕ → ℕ → ℕ → ℝ)
    (hosc : ∀ {n : ℕ}, 2 ≤ n → ∀ {a b : Vertex n}, TouchingNeighborhood a b →
      (∀ l, 25 ≤ gridIndex a l ∧ gridIndex a l + 25 < 3 ^ n) →
      ∀ᶠ j in atTop, ∀ {u v : Vertex (m j)},
        (gridCellInCarpet u ∩ gridCellInCarpet a).Nonempty →
        (gridCellInCarpet v ∩ gridCellInCarpet b).Nonempty →
        |g j v - g j u| ≤ C * diamIn[θ] (gridCellInCarpet a) ∧
        ∀ {i₁ i₂ l₁ l₂ : ℕ}, i₁ ≤ 1 → i₂ ≤ 1 → l₁ ≤ 1 → l₂ ≤ 1 →
          |s j (gridIndex u 0 + i₁) (gridIndex u 1 + i₂) -
            s j (gridIndex v 0 + l₁) (gridIndex v 1 + l₂)| ≤
          D * diamIn[θ] (gridCellInCarpet a) ^ (p - 1)) :
    ∃ (x₀ : gridCellInCarpet A) (φ : ℕ → ℕ) (Φ : gridCellInCarpet A → ℝ × ℝ),
      StrictMono φ ∧ Continuous Φ ∧
      (∀ n ≥ k + 4, ∀ {x y : gridCellInCarpet A}, dist x y < ((3 : ℝ) ^ n)⁻¹ →
        |(Φ y).1 - (Φ x).1| ≤ C * diamIn[θ] (gridCellInCarpet (sampleCell n x.val)) ∧
        |(Φ y).2 - (Φ x).2| ≤ D * diamIn[θ] (gridCellInCarpet (sampleCell n x.val)) ^ (p - 1)) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ (x : gridCellInCarpet A) (u : Vertex (m (φ j))),
        x.val ∈ gridCellInCarpet u → ∀ {i l : ℕ}, i ≤ 1 → l ≤ 1 →
        dist (Φ x) (incidentValue (g (φ j)) (s (φ j)) u i l -
          incidentValue (g (φ j)) (s (φ j)) (sampleCell (m (φ j)) x₀.val) 0 0) < ε := by
  let X := gridCellInCarpet A
  let : SeparableSpace X := inferInstanceAs (SeparableSpace (gridCellInCarpet A))
  obtain ⟨x₀', _, hx₀, _, _, _⟩ := euclidean_cell_interior_ball A
  let x₀ : X := ⟨x₀', hx₀⟩
  let : Nonempty X := ⟨x₀⟩
  let : CompactSpace X := isCompact_iff_compactSpace.mp (isCompact_gridCellInCarpet A)
  let : PreconnectedSpace X := Subtype.preconnectedSpace (isPreconnected_gridCellInCarpet A)
  let V (j : ℕ) := incidentValue (g j) (s j)
  let v (j : ℕ) (x : X) := V j (sampleCell (m j) x.val) 0 0
  let f (j : ℕ) (x : X) := v j x - v j x₀
  have hfcenter (j : ℕ) : f j x₀ = 0 := sub_self _
  have hnear (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ j in atTop,
      ∀ x y : X, dist x y < δ → ∀ u v : Vertex (m j),
        x.val ∈ gridCellInCarpet u → y.val ∈ gridCellInCarpet v →
        ∀ {i₁ i₂ l₁ l₂ : ℕ}, i₁ ≤ 1 → i₂ ≤ 1 → l₁ ≤ 1 → l₂ ≤ 1 →
          dist (V j u i₁ i₂) (V j v l₁ l₂) ≤ ε := by
    let W (r : ℝ) := max (C * r) (D * r ^ (p - 1))
    have hW : Continuous W := (continuous_const.mul continuous_id).max
      (continuous_const.mul (Real.continuous_rpow_const (sub_nonneg.mpr hp.le)))
    have hW₀ : W 0 = 0 := by
      simp only [W, mul_zero, Real.zero_rpow (sub_pos.mpr hp).ne', max_self]
    obtain ⟨δ, hδ, hWnear⟩ := Metric.continuousAt_iff.mp (hW.continuousAt (x := 0)) ε hε
    obtain ⟨N, hN⟩ := exists_uniform_gridCell_diam_lt hθ δ hδ
    let n := max (k + 4) N
    have hn : 2 ≤ n := (by omega : 2 ≤ k + 4).trans (le_max_left _ _)
    have hsmall (a : Vertex n) :
        W (diamIn[θ] (gridCellInCarpet a)) ≤ ε := by
      have hd := hN n (le_max_right _ _) a
      have h := hWnear (x := diamIn[θ] (gridCellInCarpet a)) (by rw [Real.dist_eq, sub_zero, abs_of_nonneg (@Metric.diam_nonneg Carpet _ θ.toPseudoMetricSpace)]; exact hd)
      rw [hW₀, Real.dist_eq, sub_zero] at h
      exact (le_abs_self _).trans h.le
    let Q (a b : Vertex n) (j : ℕ) :=
      TouchingNeighborhood a b → (gridCellInCarpet a ∩ gridCellInCarpet A).Nonempty →
      ∀ {u v : Vertex (m j)},
        (gridCellInCarpet u ∩ gridCellInCarpet a).Nonempty →
        (gridCellInCarpet v ∩ gridCellInCarpet b).Nonempty →
        ∀ {i₁ i₂ l₁ l₂ : ℕ}, i₁ ≤ 1 → i₂ ≤ 1 → l₁ ≤ 1 → l₂ ≤ 1 →
          dist (V j u i₁ i₂) (V j v l₁ l₂) ≤ ε
    have hQ (a b : Vertex n) : ∀ᶠ j in atTop, Q a b j := by
      by_cases hab : TouchingNeighborhood a b
      · by_cases ha : (gridCellInCarpet a ∩ gridCellInCarpet A).Nonempty
        · have hb := buffer_of_cell_meeting_interior_cell (show k + 4 ≤ n from le_max_left _ _) A hA a ha
          filter_upwards [hosc hn hab hb] with j hj
          intro _ _ u v hu hv i₁ i₂ l₁ l₂ hi₁ hi₂ hl₁ hl₂
          obtain ⟨hU,hS⟩ := hj hu hv
          have h := max_le_iff.mp (hsmall a)
          change dist (incidentValue (g j) (s j) u i₁ i₂) (incidentValue (g j) (s j) v l₁ l₂) ≤ ε
          rw [Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
          change |g j u - g j v| ≤ ε ∧ _
          rw [abs_sub_comm (g j u) (g j v)]
          exact ⟨hU.trans h.1, (hS hi₁ hi₂ hl₁ hl₂).trans h.2⟩
        · exact Eventually.of_forall fun j h₁ h₂ ↦ (ha h₂).elim
      · exact Eventually.of_forall fun j h ↦ (hab h).elim
    have hAll : ∀ᶠ j in atTop, ∀ a b, Q a b j :=
      eventually_all.mpr fun a ↦ eventually_all.mpr fun b ↦ hQ a b
    refine ⟨((3 : ℝ) ^ n)⁻¹, by positivity, ?_⟩
    filter_upwards [hAll] with j hj
    intro x y hxy u v hu hv i₁ i₂ l₁ l₂ hi₁ hi₂ hl₁ hl₂
    exact hj (sampleCell n x.val) (sampleCell n y.val)
      (touchingNeighborhood_of_close_points (mem_sampleCell n x.val) (mem_sampleCell n y.val) hxy)
      ⟨x.val, mem_sampleCell n x.val, x.property⟩
      ⟨x.val, hu, mem_sampleCell n x.val⟩ ⟨y.val, hv, mem_sampleCell n y.val⟩ hi₁ hi₂ hl₁ hl₂
  have hsmall (ε : ℝ) (hε : 0 < ε) : ∃ δ > 0, ∀ᶠ j in atTop,
      ∀ x y : X, dist x y < δ → dist (f j x) (f j y) ≤ ε := by
    obtain ⟨δ, hδ, h⟩ := hnear ε hε
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [h] with j hj
    intro x y hxy
    change dist (v j x - v j x₀) (v j y - v j x₀) ≤ ε
    rw [dist_sub_right]
    exact hj x y hxy _ _ (mem_sampleCell (m j) x.val) (mem_sampleCell (m j) y.val)
      (by decide) (by decide) (by decide) (by decide)
  have hbound := isBounded_range_of_centered_eventually_small f x₀ 0 hfcenter (hsmall 1 zero_lt_one)
  obtain ⟨φ, Φ, hφ, hΦ, hlim⟩ := exists_local_uniform_subseq f hbound (fun K hK ε hε ↦ by
    obtain ⟨δ, hδ, h⟩ := hsmall ε hε
    exact ⟨δ, hδ, h.mono (fun j hj x _ y hxy ↦ hj x y hxy)⟩)
  have hUniform := hlim univ isCompact_univ
  have htriadic : ∀ n ≥ k + 4, ∀ {x y : X}, dist x y < ((3 : ℝ)^n)⁻¹ →
      |(Φ y).1 - (Φ x).1| ≤ C * diamIn[θ] (gridCellInCarpet (sampleCell n x.val)) ∧
      |(Φ y).2 - (Φ x).2| ≤ D * diamIn[θ] (gridCellInCarpet (sampleCell n x.val)) ^ (p - 1) := by
    intro n hn x y hxy
    let a := sampleCell n x.val
    let b := sampleCell n y.val
    have hab := touchingNeighborhood_of_close_points (mem_sampleCell n x.val) (mem_sampleCell n y.val) hxy
    have ha := buffer_of_cell_meeting_interior_cell hn A hA a ⟨x.val, mem_sampleCell n x.val, x.property⟩
    have ho := hφ.tendsto_atTop.eventually (hosc ((by omega : 2 ≤ k + 4).trans hn) hab ha)
    have hx := hUniform.tendsto_at (mem_univ x)
    have hy := hUniform.tendsto_at (mem_univ y)
    have hV := (((continuous_fst.tendsto (Φ y)).comp hy).sub
      ((continuous_fst.tendsto (Φ x)).comp hx)).abs
    have hS := (((continuous_snd.tendsto (Φ y)).comp hy).sub
      ((continuous_snd.tendsto (Φ x)).comp hx)).abs
    constructor
    · apply le_of_tendsto hV
      filter_upwards [ho] with j hj
      let i := φ j
      let u := sampleCell (m i) x.val
      let v' := sampleCell (m i) y.val
      have hW := (hj (u := u) (v := v') ⟨x.val, mem_sampleCell (m i) x.val, mem_sampleCell n x.val⟩
        ⟨y.val, mem_sampleCell (m i) y.val, mem_sampleCell n y.val⟩).1
      change |(g i v' - (v i x₀).1) - (g i u - (v i x₀).1)| ≤ _
      rwa [sub_sub_sub_cancel_right]
    · apply le_of_tendsto hS
      filter_upwards [ho] with j hj
      let i := φ j
      let u := sampleCell (m i) x.val
      let v' := sampleCell (m i) y.val
      have hW := (hj (u := u) (v := v') ⟨x.val, mem_sampleCell (m i) x.val, mem_sampleCell n x.val⟩
        ⟨y.val, mem_sampleCell (m i) y.val, mem_sampleCell n y.val⟩).2
        (i₁ := 0) (i₂ := 0) (l₁ := 0) (l₂ := 0) (by decide) (by decide) (by decide) (by decide)
      change |((V i v' 0 0).2 - (v i x₀).2) - ((V i u 0 0).2 - (v i x₀).2)| ≤ _
      rw [sub_sub_sub_cancel_right, abs_sub_comm]
      exact hW
  refine ⟨x₀, φ, Φ, hφ, hΦ, htriadic, fun ε hε ↦ ?_⟩
  obtain ⟨δ, hδ, h⟩ := hnear (ε / 2) (half_pos hε)
  have hlim' := Metric.tendstoUniformlyOn_iff.mp (hlim univ isCompact_univ) (ε / 2) (half_pos hε)
  filter_upwards [hlim', hφ.tendsto_atTop.eventually h] with j hj hnearj
  intro x u hu i l hi hl
  have h₁ := hj x (mem_univ x)
  have h₂ : dist (f (φ j) x) (V (φ j) u i l - v (φ j) x₀) ≤ ε / 2 := by
    change dist (v (φ j) x - v (φ j) x₀) (V (φ j) u i l - v (φ j) x₀) ≤ ε / 2
    rw [dist_sub_right]
    exact hnearj x x (by rwa [dist_self]) _ _ (mem_sampleCell _ _) hu (by decide) (by decide) hi hl
  exact (dist_triangle (Φ x) (f (φ j) x) _).trans_lt (by linarith only [h₁, h₂])

end AttainmentCarpet
