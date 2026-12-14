module

public import AttainmentCarpet.CellMetric
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
import Mathlib.Basic.ENNReal.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Ahlfors regular packing

On a compact space the upper ball bound extends to all positive radii.
Summing the lower bounds for the disjoint inscribed cell balls gives
the packing estimate used in Section 4.
-/

public section

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace AttainmentCarpet

theorem measure_univ_lt_top_of_ball_upper {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] (μ : Measure X) {p C : ℝ} (hD : 0 < Metric.diam (univ : Set X))
    (h : ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ Metric.diam (univ : Set X) →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ p)) :
    μ univ < ⊤ := by
  let r := Metric.diam (univ : Set X) / 2
  have hr : 0 < r := half_pos hD
  have hrd : r ≤ Metric.diam (univ : Set X) := by dsimp [r]; linarith
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover (fun x : X ↦ Metric.ball x r)
    (fun _ ↦ Metric.isOpen_ball) (by
      intro x _
      exact mem_iUnion.mpr ⟨x, Metric.mem_ball_self hr⟩)
  refine (measure_mono hs).trans_lt ((measure_biUnion_finset_le s _).trans_lt ?_)
  exact ENNReal.sum_lt_top.mpr (fun x _ ↦ (h x r hr hrd).trans_lt ENNReal.ofReal_lt_top)

theorem exists_allRadii_ball_upper {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] (μ : Measure X) {p C : ℝ} (hp : 0 ≤ p) (hC : 1 ≤ C)
    (hD : 0 < Metric.diam (univ : Set X))
    (h : ∀ x : X, ∀ r : ℝ, 0 < r → r ≤ Metric.diam (univ : Set X) →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ p)) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ x : X, ∀ r : ℝ, 0 < r →
      μ (Metric.ball x r) ≤ ENNReal.ofReal (K * r ^ p) := by
  let D := Metric.diam (univ : Set X)
  let K := max C ((μ univ).toReal / D ^ p)
  have hμ := measure_univ_lt_top_of_ball_upper μ hD h
  have hDp : 0 < D ^ p := Real.rpow_pos_of_pos hD _
  have hK : 1 ≤ K := hC.trans (le_max_left _ _)
  refine ⟨K, hK, fun x r hr ↦ ?_⟩
  by_cases hrD : r ≤ D
  · exact (h x r hr hrD).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _)))
  · have hM : (μ univ).toReal ≤ K * D ^ p :=
      (div_le_iff₀ hDp).mp (le_max_right _ _)
    have hpow : D ^ p ≤ r ^ p := Real.rpow_le_rpow hD.le (le_of_not_ge hrD) hp
    calc
      μ (Metric.ball x r) ≤ μ univ := measure_mono (subset_univ _)
      _ = ENNReal.ofReal ((μ univ).toReal) := (ENNReal.ofReal_toReal hμ.ne).symm
      _ ≤ ENNReal.ofReal (K * D ^ p) := ENNReal.ofReal_le_ofReal hM
      _ ≤ _ := ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left hpow (zero_le_one.trans hK))

theorem ofReal_weighted_rpow_sum_le_measure {X ι : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    (s : Finset ι) (x : ι → X) (D : ι → ℝ) {c p C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hD : ∀ a ∈ s, 0 ≤ D a) {V : Set X}
    (hDisj : PairwiseDisjoint (↑s) (fun a ↦ Metric.ball (x a) (c * D a)))
    (hsub : ∀ a ∈ s, Metric.ball (x a) (c * D a) ⊆ V)
    (hL : ∀ a ∈ s, ENNReal.ofReal (C⁻¹ * (c * D a) ^ p) ≤ μ (Metric.ball (x a) (c * D a))) :
    ENNReal.ofReal ((∑ a ∈ s, D a ^ p) * (c ^ p / C)) ≤ μ V := by
  have hnon (a : ι) (ha : a ∈ s) : 0 ≤ C⁻¹ * (c * D a) ^ p :=
    mul_nonneg (inv_nonneg.mpr hC.le) (Real.rpow_nonneg (mul_nonneg hc.le (hD a ha)) _)
  have hsum : (∑ a ∈ s, D a ^ p) * (c ^ p / C) = ∑ a ∈ s, C⁻¹ * (c * D a) ^ p := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    rw [Real.mul_rpow hc.le (hD a ha)]
    ring
  calc
    _ = ∑ a ∈ s, ENNReal.ofReal (C⁻¹ * (c * D a) ^ p) := by
      rw [hsum, ENNReal.ofReal_sum_of_nonneg hnon]
    _ ≤ ∑ a ∈ s, μ (Metric.ball (x a) (c * D a)) := Finset.sum_le_sum hL
    _ = μ (⋃ a ∈ s, Metric.ball (x a) (c * D a)) :=
      (measure_biUnion_finset hDisj (fun _ _ ↦ Metric.isOpen_ball.measurableSet)).symm
    _ ≤ μ V := measure_mono (iUnion₂_subset hsub)

theorem rpow_sum_le_of_disjoint_balls {X ι : Type*} [MetricSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] (μ : Measure X)
    (s : Finset ι) (x : ι → X) (D : ι → ℝ) {c p C K : ℝ} (hc : 0 < c) (hC : 0 < C)
    (hK : 0 ≤ K) (hD : ∀ a ∈ s, 0 ≤ D a) {y : X} {r : ℝ} (hr : 0 < r)
    (hDisj : PairwiseDisjoint (↑s) (fun a ↦ Metric.ball (x a) (c * D a)))
    (hsub : ∀ a ∈ s, Metric.ball (x a) (c * D a) ⊆ Metric.ball y r)
    (hL : ∀ a ∈ s, ENNReal.ofReal (C⁻¹ * (c * D a) ^ p) ≤ μ (Metric.ball (x a) (c * D a)))
    (hU : μ (Metric.ball y r) ≤ ENNReal.ofReal (K * r ^ p)) :
    (∑ a ∈ s, D a ^ p) ≤ (K / (c ^ p / C)) * r ^ p := by
  have hLp := (ofReal_weighted_rpow_sum_le_measure μ s x D hc hC hD hDisj hsub hL).trans hU
  have hLp' := (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK (Real.rpow_nonneg hr.le _))).mp hLp
  have hpos : 0 < c ^ p / C := div_pos (Real.rpow_pos_of_pos hc _) hC
  calc
    (∑ a ∈ s, D a ^ p) ≤ (K * r ^ p) / (c ^ p / C) := (le_div_iff₀ hpos).mpr hLp'
    _ = _ := by ring

/-- At any fixed depth, the sum of the (p)-powers of the diameters of cells
contained in a metric ball is bounded by the (p)-power of its radius times
one constant, independent of the depth and the ball. -/
theorem exists_ahlfors_gridCell_packing {θ : MetricSpace Carpet} {p : ℝ} (hp : 0 < p)
    (hθ : IsQuasisymmetricIdentity (Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)) θ)
    (hreg : HasAhlforsRegularMeasure θ p) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (s : Finset (Vertex n)) (y : Carpet) (r : ℝ), 0 < r →
      (∀ a ∈ s, gridCellInCarpet a ⊆ @Metric.ball Carpet θ.toPseudoMetricSpace y r) →
      (∑ a ∈ s, (@Metric.diam Carpet θ.toPseudoMetricSpace (gridCellInCarpet a)) ^ p) ≤
        K * r ^ p := by
  let d : MetricSpace Carpet := Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
  have hBase : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  have hCompact := @IsQuasisymmetricIdentity.isCompact Carpet d θ hθ univ
    (@isCompact_univ Carpet d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace hBase)
  obtain ⟨c, hc, hc₁, hballs⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  let : MetricSpace Carpet := θ
  let : PseudoMetricSpace Carpet := θ.toPseudoMetricSpace
  let : TopologicalSpace Carpet := θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : CompactSpace Carpet := isCompact_univ_iff.mp hCompact
  let : MeasurableSpace Carpet := borel Carpet
  let : BorelSpace Carpet := ⟨rfl⟩
  obtain ⟨μ, _, C, hC, hreg⟩ := hreg
  have hDiamLe (n : ℕ) (a : Vertex n) : Metric.diam (gridCellInCarpet a) ≤
      Metric.diam (univ : Set Carpet) :=
    Metric.diam_mono (subset_univ _) (@IsCompact.isBounded Carpet θ.toPseudoMetricSpace _ hCompact)
  have hD : 0 < Metric.diam (univ : Set Carpet) :=
    ((hballs 0 (cornerVertex 0)).1).trans_le (hDiamLe 0 (cornerVertex 0))
  obtain ⟨K, hK, hupper⟩ := exists_allRadii_ball_upper μ hp.le hC hD
    (fun x r hr hrD ↦ (hreg x r hr hrD).2)
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  refine ⟨K / (c ^ p / C), div_pos (zero_lt_one.trans_le hK)
    (div_pos (Real.rpow_pos_of_pos hc _) hCpos), ?_⟩
  intro n s y r hr hcells
  choose x hx hinscribed using (fun a : Vertex n ↦ (hballs n a).2)
  let D (a : Vertex n) := Metric.diam (gridCellInCarpet a)
  have hdisj : PairwiseDisjoint (↑s) (fun a ↦ Metric.ball (x a) (c * D a)) := by
    intro a _ b _ hab
    exact (gridCellInteriors_disjoint hab).mono (hinscribed a) (hinscribed b)
  have hsub (a : Vertex n) (ha : a ∈ s) : Metric.ball (x a) (c * D a) ⊆ Metric.ball y r :=
    (hinscribed a).trans ((gridCellInterior_subset a).trans (hcells a ha))
  have hlower (a : Vertex n) :
      ENNReal.ofReal (C⁻¹ * (c * D a) ^ p) ≤ μ (Metric.ball (x a) (c * D a)) :=
    (hreg (x a) (c * D a) (mul_pos hc (hballs n a).1)
      ((mul_le_of_le_one_left Metric.diam_nonneg hc₁).trans (hDiamLe n a))).1
  exact rpow_sum_le_of_disjoint_balls μ s x D hc hCpos (zero_le_one.trans hK)
    (fun _ _ ↦ Metric.diam_nonneg) hr hdisj hsub (fun a _ ↦ hlower a) (hupper y r hr)

/-- The cell diameter sum is bounded by the mass of any set containing the
cells. The measure here is the given regular measure on the metric carpet. -/
theorem exists_gridCell_weight_bound_by_measure {θ : MetricSpace Carpet} {p C : ℝ}
    (hθ : IsQuasisymmetricIdentity (Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)) θ)
    (μ : @Measure Carpet (@borel Carpet θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace))
    (hC : 0 < C)
    (hreg : ∀ x : Carpet, ∀ r : ℝ, 0 < r →
      r ≤ @Metric.diam Carpet θ.toPseudoMetricSpace (univ : Set Carpet) →
      ENNReal.ofReal (C⁻¹ * r ^ p) ≤ μ (@Metric.ball Carpet θ.toPseudoMetricSpace x r)) :
    ∃ b : ℝ, 0 < b ∧ ∀ (n : ℕ) (s : Finset (Vertex n)) (V : Set Carpet),
      (∀ a ∈ s, gridCellInCarpet a ⊆ V) →
      ENNReal.ofReal ((∑ a ∈ s, (@Metric.diam Carpet θ.toPseudoMetricSpace
        (gridCellInCarpet a)) ^ p) * b) ≤ μ V := by
  let d : MetricSpace Carpet := Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
  have hBase : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  have hCompact := @IsQuasisymmetricIdentity.isCompact Carpet d θ hθ univ
    (@isCompact_univ Carpet d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace hBase)
  obtain ⟨c, hc, hc₁, hballs⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  let : MetricSpace Carpet := θ
  let : PseudoMetricSpace Carpet := θ.toPseudoMetricSpace
  let : TopologicalSpace Carpet := θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : MeasurableSpace Carpet := borel Carpet
  let : BorelSpace Carpet := ⟨rfl⟩
  have hDiamLe (n : ℕ) (a : Vertex n) : Metric.diam (gridCellInCarpet a) ≤
      Metric.diam (univ : Set Carpet) :=
    Metric.diam_mono (subset_univ _) (@IsCompact.isBounded Carpet θ.toPseudoMetricSpace _ hCompact)
  refine ⟨c ^ p / C, div_pos (Real.rpow_pos_of_pos hc _) hC, ?_⟩
  intro n s V hcells
  choose x hx hinscribed using (fun a : Vertex n ↦ (hballs n a).2)
  let D (a : Vertex n) := Metric.diam (gridCellInCarpet a)
  have hdisj : PairwiseDisjoint (↑s) (fun a ↦ Metric.ball (x a) (c * D a)) := by
    intro a _ b _ hab
    exact (gridCellInteriors_disjoint hab).mono (hinscribed a) (hinscribed b)
  have hsub (a : Vertex n) (ha : a ∈ s) : Metric.ball (x a) (c * D a) ⊆ V :=
    (hinscribed a).trans ((gridCellInterior_subset a).trans (hcells a ha))
  have hlower (a : Vertex n) :
      ENNReal.ofReal (C⁻¹ * (c * D a) ^ p) ≤ μ (Metric.ball (x a) (c * D a)) :=
    hreg (x a) (c * D a) (mul_pos hc (hballs n a).1)
      ((mul_le_of_le_one_left Metric.diam_nonneg hc₁).trans (hDiamLe n a))
  exact ofReal_weighted_rpow_sum_le_measure μ s x D hc hC
    (fun _ _ ↦ Metric.diam_nonneg) hdisj hsub (fun a _ ↦ hlower a)

/-- The regular measure of every closed cell is comparable to the (p)-th
power of its diameter. Both constants are independent of depth. -/
theorem exists_gridCell_measure_diam_bounds {θ : MetricSpace Carpet} {p C : ℝ}
    (hp : 0 ≤ p) (hC : 1 ≤ C)
    (hθ : IsQuasisymmetricIdentity (Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)) θ)
    (μ : @Measure Carpet (@borel Carpet θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace))
    (hreg : ∀ x : Carpet, ∀ r : ℝ, 0 < r →
      r ≤ @Metric.diam Carpet θ.toPseudoMetricSpace (univ : Set Carpet) →
      ENNReal.ofReal (C⁻¹ * r ^ p) ≤ μ (@Metric.ball Carpet θ.toPseudoMetricSpace x r) ∧
      μ (@Metric.ball Carpet θ.toPseudoMetricSpace x r) ≤ ENNReal.ofReal (C * r ^ p)) :
    IsFiniteMeasure μ ∧ ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ {n : ℕ} (a : Vertex n),
      let D := @Metric.diam Carpet θ.toPseudoMetricSpace (gridCellInCarpet a)
      ENNReal.ofReal (c * D ^ p) ≤ μ (gridCellInCarpet a) ∧
        μ (gridCellInCarpet a) ≤ ENNReal.ofReal (A * D ^ p) := by
  let d : MetricSpace Carpet := Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
  have hBase : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  have hCompact := @IsQuasisymmetricIdentity.isCompact Carpet d θ hθ univ
    (@isCompact_univ Carpet d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace hBase)
  let : MetricSpace Carpet := θ
  let : PseudoMetricSpace Carpet := θ.toPseudoMetricSpace
  let : TopologicalSpace Carpet := θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : MeasurableSpace Carpet := borel Carpet
  let : CompactSpace Carpet := isCompact_univ_iff.mp hCompact
  obtain ⟨c, hc, hc₁, hballs⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  have hdiam (n : ℕ) (a : Vertex n) : Metric.diam (gridCellInCarpet a) ≤ Metric.diam (univ : Set Carpet) :=
    Metric.diam_mono (subset_univ _) (@IsCompact.isBounded Carpet θ.toPseudoMetricSpace _ hCompact)
  have hD₀ : 0 < Metric.diam (univ : Set Carpet) :=
    (hballs 0 (cornerVertex 0)).1.trans_le (hdiam 0 (cornerVertex 0))
  have hu x r hr hrD := (hreg x r hr hrD).2
  refine ⟨⟨measure_univ_lt_top_of_ball_upper μ hD₀ hu⟩, ?_⟩
  obtain ⟨K, hK, hup⟩ := exists_allRadii_ball_upper μ hp hC hD₀ hu
  have hCpos : 0 < C := zero_lt_one.trans_le hC
  have hKpos : 0 < K := zero_lt_one.trans_le hK
  refine ⟨C⁻¹ * c ^ p, K * (2 : ℝ) ^ p,
    mul_pos (inv_pos.mpr hCpos) (Real.rpow_pos_of_pos hc _),
    mul_pos hKpos (Real.rpow_pos_of_pos zero_lt_two _), ?_⟩
  intro n a
  let D := Metric.diam (gridCellInCarpet a)
  obtain ⟨hD, x, hx, hball⟩ := hballs n a
  change ENNReal.ofReal ((C⁻¹ * c ^ p) * D ^ p) ≤ μ (gridCellInCarpet a) ∧
    μ (gridCellInCarpet a) ≤ ENNReal.ofReal ((K * 2 ^ p) * D ^ p)
  constructor
  · rw [mul_assoc, ← Real.mul_rpow hc.le hD.le]
    exact ((hreg x (c * D) (mul_pos hc hD)
      ((mul_le_of_le_one_left hD.le hc₁).trans (hdiam n a))).1).trans
      (measure_mono (hball.trans (gridCellInterior_subset a)))
  · have hcompact : IsCompact (gridCellInCarpet a) := hθ.isCompact (isCompact_gridCellInCarpet a)
    have hsub : gridCellInCarpet a ⊆ Metric.ball x (2 * D) := by
      intro y hy
      exact (Metric.dist_le_diam_of_mem hcompact.isBounded hy hx).trans_lt (by linarith)
    rw [mul_assoc, ← Real.mul_rpow zero_le_two hD.le]
    exact (measure_mono hsub).trans (hup x (2 * D) (mul_pos zero_lt_two hD))

end AttainmentCarpet
