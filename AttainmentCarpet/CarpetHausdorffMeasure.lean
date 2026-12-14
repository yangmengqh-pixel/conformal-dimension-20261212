module

public import AttainmentCarpet.ConformalHausdorffTarget
public import AttainmentCarpet.CellPacking
public import AttainmentCarpet.UniformGridMeasure
public import AttainmentCarpet.GridBallCounting

/-!
# Hausdorff dimension from ball and mesh estimates

These implications use Mathlib's diameter definition of Hausdorff measure.
The upper dimension bound uses the covers by one generation of cells.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

/-- A nonzero measure with an upper power bound on balls supplies the
corresponding lower bound for Hausdorff dimension. -/
theorem ofReal_le_dimH_of_ball_upper {X : Type*} [MetricSpace X] [MeasurableSpace X]
    [BorelSpace X] (μ : Measure X) (hμ : μ univ ≠ 0) {s C : ℝ} (hs : 0 < s) (hC : 0 < C)
    (hball : ∀ x : X, ∀ r > (0 : ℝ), μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ s)) :
    ENNReal.ofReal s ≤ dimH (univ : Set X) := by
  let scale := ENNReal.ofReal C⁻¹
  have hn : scale ≠ 0 := (ENNReal.ofReal_pos.mpr (inv_pos.mpr hC)).ne'
  let ν := scale • μ
  have hν : ν ≤ μH[s] := by
    refine Measure.le_hausdorffMeasure s ν 1 (by simp) fun A hA ↦ ?_
    have hAt : Metric.ediam A ≠ ⊤ := (hA.trans_lt ENNReal.one_lt_top).ne
    rcases A.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
    · simp
    have hbound (ε : ℝ) (he : 0 < ε) :
        ν A ≤ ENNReal.ofReal ((Metric.diam A + ε) ^ s) := by
      have hA' : A ⊆ Metric.ball x (Metric.diam A + ε) := fun y hy ↦
        Metric.mem_ball.mpr ((Metric.dist_le_diam_of_mem' hAt hy hx).trans_lt (lt_add_of_pos_right _ he))
      have hr : 0 < Metric.diam A + ε := add_pos_of_nonneg_of_pos Metric.diam_nonneg he
      calc
        ν A = scale * μ A := smul_apply _ _ _
        _ ≤ scale * ENNReal.ofReal (C * (Metric.diam A + ε) ^ s) :=
          mul_le_mul_right ((measure_mono hA').trans (hball x _ hr)) _
        _ = _ := by
          rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hC.le), ← mul_assoc, inv_mul_cancel₀ hC.ne',
            one_mul]
    let r (n : ℕ) := 1 / ((n : ℝ) + 1)
    have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have ht : Tendsto (fun n ↦ ENNReal.ofReal ((Metric.diam A + r n) ^ s)) atTop
        (𝓝 (ENNReal.ofReal ((Metric.diam A) ^ s))) := by
      apply ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      apply (Real.continuous_rpow_const hs.le).continuousAt.tendsto.comp
      simpa only [add_zero] using hr.const_add (Metric.diam A)
    rw [← ENNReal.ofReal_toReal hAt, ← Metric.diam,
      ENNReal.ofReal_rpow_of_nonneg Metric.diam_nonneg hs.le]
    exact ge_of_tendsto ht (Eventually.of_forall fun n ↦ hbound (r n) (by dsimp [r]; positivity))
  let t : ℝ≥0 := ⟨s, hs.le⟩
  have ht : (t : ℝ≥0∞) = ENNReal.ofReal s := by
    exact (ENNReal.ofReal_eq_coe_nnreal hs.le).symm
  rw [← ht]
  apply le_dimH_of_hausdorffMeasure_ne_zero
  have hν₀ : ν univ ≠ 0 := mul_ne_zero hn hμ
  exact fun h ↦ hν₀ (nonpos_iff_eq_zero.mp ((hν univ).trans_eq h))

/-- The diameter of a retained cell in a specified metric. -/
@[expose] noncomputable def carpetCellDiameter (θ : MetricSpace Carpet) {n : ℕ}
    (a : Vertex n) : ℝ :=
  @Metric.diam Carpet θ.toPseudoMetricSpace (gridCellInCarpet a)

local notation "dCarpet" => euclideanCarpetMetric
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])

theorem eventually_carpetCellDiameter_lt {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ a : Vertex n, carpetCellDiameter θ a < ε := by
  obtain ⟨n, hn⟩ := exists_uniform_gridCell_diam_lt hθ ε hε
  exact (eventually_ge_atTop n).mono fun k hk a ↦ hn k hk a

/-- A metric in the gauge which is regular at a positive exponent has
Hausdorff dimension equal to that exponent. -/
theorem carpetHausdorffDimension_eq_of_regular {θ : MetricSpace Carpet} {s : ℝ}
    (hs : 0 < s) (hθ : IsQuasisymmetricIdentity dCarpet θ)
    (hreg : HasAhlforsRegularMeasure θ s) :
    carpetHausdorffDimension θ = ENNReal.ofReal s := by
  obtain ⟨K, hK, hpack⟩ := exists_ahlfors_gridCell_packing hs hθ hreg
  let : MetricSpace Carpet := θ
  let : PseudoMetricSpace Carpet := θ.toPseudoMetricSpace
  let : EMetricSpace Carpet := @MetricSpace.toEMetricSpace _ θ
  let : PseudoEMetricSpace Carpet := θ.toPseudoMetricSpace.toPseudoEMetricSpace
  let : EDist Carpet := θ.toPseudoMetricSpace.toPseudoEMetricSpace.toWeakPseudoEMetricSpace.toEDist
  let : UniformSpace Carpet := θ.toPseudoMetricSpace.toUniformSpace
  let : TopologicalSpace Carpet := topIn[θ]
  let : MeasurableSpace Carpet := borel Carpet
  let : BorelSpace Carpet := ⟨rfl⟩
  let : CompactSpace Carpet := by
    change @CompactSpace Carpet topIn[θ]
    rw [hθ.topology_eq]
    exact isCompact_iff_compactSpace.mp isCompact_carpet
  let D := Metric.diam (univ : Set Carpet)
  have hD₀ : 0 < D := by
    obtain ⟨_, _, _, h⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
    exact (h 0 (cornerVertex 0)).1.trans_le (Metric.diam_mono (subset_univ _)
      isCompact_univ.isBounded)
  let R := D + 1
  have hR : 0 < R := add_pos hD₀ zero_lt_one
  have hRball (a : Carpet) : univ ⊆ Metric.ball a R := fun x _ ↦ Metric.mem_ball.mpr
    ((Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ x) (mem_univ a)).trans_lt
      (lt_add_one D))
  have hcellSum (n : ℕ) :
      ∑ a : Vertex n, (carpetCellDiameter θ a) ^ s ≤ K * R ^ s :=
    hpack n Finset.univ carpetOrigin R hR (fun a _ ↦ (subset_univ _).trans (hRball _))
  have hcompactCell (n : ℕ) (a : Vertex n) : IsCompact (gridCellInCarpet a) := by
    change @IsCompact Carpet topIn[θ] _
    rw [hθ.topology_eq]
    exact isCompact_gridCellInCarpet a
  have hed (n : ℕ) (a : Vertex n) :
      Metric.ediam (gridCellInCarpet a) = ENNReal.ofReal (carpetCellDiameter θ a) :=
    (ENNReal.ofReal_toReal (hcompactCell n a).isBounded.ediam_ne_top).symm
  let r (n : ℕ) := (Finset.univ : Finset (Vertex n)).sup
    (fun a ↦ ENNReal.ofReal (carpetCellDiameter θ a))
  have hr : Tendsto r atTop (𝓝 0) := by
    apply tendsto_order.mpr
    refine ⟨fun x hx ↦ False.elim (not_lt_of_ge (show 0 ≤ x from zero_le) hx), fun x hx ↦ ?_⟩
    obtain ⟨ε, hε, hεx⟩ : ∃ ε : ℝ, 0 < ε ∧ ENNReal.ofReal ε < x := by
      obtain ⟨a, ha, hax⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hx
      exact ⟨a, by exact_mod_cast ha, by simpa using hax⟩
    filter_upwards [eventually_carpetCellDiameter_lt hθ hε] with n hn
    exact (Finset.sup_le fun a _ ↦ ENNReal.ofReal_le_ofReal (hn a).le).trans_lt hεx
  have hcover : ∀ n : ℕ, (univ : Set Carpet) ⊆ ⋃ a : Vertex n, gridCellInCarpet a := by
    intro n x _
    obtain ⟨a, ha⟩ := exists_gridCellInCarpet_mem n x
    exact mem_iUnion.mpr ⟨a, ha⟩
  have hlim :
      μH[s] (univ : Set Carpet) ≤ liminf
        (fun n ↦ ∑ a : Vertex n, Metric.ediam (gridCellInCarpet a) ^ s) atTop :=
    Measure.hausdorffMeasure_le_liminf_sum s univ r hr (fun _ a ↦ gridCellInCarpet a)
      (Eventually.of_forall fun n a ↦ (hed n a).trans_le
        (Finset.le_sup (f := fun b : Vertex n ↦ ENNReal.ofReal (carpetCellDiameter θ b))
          (Finset.mem_univ a)))
      (Eventually.of_forall hcover)
  have hfinite : μH[s] (univ : Set Carpet) < ⊤ := by
    refine hlim.trans_lt ((liminf_le_of_frequently_le' (x := ENNReal.ofReal (K * R ^ s)) ?_).trans_lt ENNReal.ofReal_lt_top)
    apply (Eventually.of_forall fun n ↦ ?_).frequently
    have hnon (a : Vertex n) : 0 ≤ carpetCellDiameter θ a :=
      @Metric.diam_nonneg Carpet (gridCellInCarpet a) pMetric[θ]
    simp_rw [hed, ENNReal.ofReal_rpow_of_nonneg (hnon _) hs.le]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ Real.rpow_nonneg (hnon a) _)]
    exact ENNReal.ofReal_le_ofReal (hcellSum n)
  obtain ⟨μ, _, C, hC, hbound⟩ := hreg
  obtain ⟨C', hC', happly⟩ := exists_allRadii_ball_upper μ hs.le hC hD₀
    (fun x r hr hr' ↦ (hbound x r hr hr').2)
  have hμ : μ univ ≠ 0 := (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr
    (mul_pos (inv_pos.mpr (zero_lt_one.trans_le hC)) (Real.rpow_pos_of_pos hD₀ _)))
    ((hbound carpetOrigin D hD₀ le_rfl).1.trans (measure_mono (subset_univ _)))).ne'
  have hLower := ofReal_le_dimH_of_ball_upper μ hμ hs (zero_lt_one.trans_le hC') happly
  let t : ℝ≥0 := ⟨s, hs.le⟩
  have ht : (t : ℝ≥0∞) = ENNReal.ofReal s := (ENNReal.ofReal_eq_coe_nnreal hs.le).symm
  have hUpper : dimH (univ : Set Carpet) ≤ (t : ℝ≥0∞) :=
    dimH_le_of_hausdorffMeasure_ne_top hfinite.ne
  exact le_antisymm (hUpper.trans_eq ht) hLower

theorem conformalHausdorffDimension_le_regularExponent {s : ℝ} (hs : s ∈ admissibleExponents) :
    conformalHausdorffDimension ≤ ENNReal.ofReal s := by
  obtain ⟨hs, θ, hθ, hreg⟩ := hs
  exact (conformalHausdorffDimension_le hθ).trans_eq
    (carpetHausdorffDimension_eq_of_regular hs hθ hreg)

end AttainmentCarpet
