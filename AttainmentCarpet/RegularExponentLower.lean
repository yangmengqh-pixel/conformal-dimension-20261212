module

public import AttainmentCarpet.RegularContinuumMass
public import AttainmentCarpet.CellPacking
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# A regular metric in the carpet gauge has exponent strictly above one

The carpet contains disjoint full-width horizontal segments at heights
`3⁻ⁿ`. A gauge metric separates their endpoints uniformly. At exponent
at most one each segment would consume a fixed positive mass.
-/

public section

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)

private theorem mem_carpet_of_similarity {d : Digit} {x : Plane} (hx : x ∈ carpet) :
    similarity d x ∈ carpet := by
  rw [← retainedUnion_carpet]
  exact mem_iUnion.mpr ⟨d, mem_image_of_mem _ hx⟩

private theorem triadic_height_segment_in_carpet (n : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    WithLp.toLp 2 ![x, ((3 : ℝ) ^ n)⁻¹] ∈ carpet := by
  induction n generalizing x with
  | zero =>
    apply outerPerimeter_subset_carpet
    change (∀ i : Fin 2, (WithLp.toLp 2 ![x, ((3 : ℝ) ^ 0)⁻¹] : Plane) i ∈ Icc (0 : ℝ) 1) ∧ _
    refine ⟨fun i ↦ ?_, ⟨1, Or.inr ?_⟩⟩
    · fin_cases i
      · exact hx
      · norm_num
    · change ((3 : ℝ) ^ 0)⁻¹ = 1
      norm_num
  | succ n ih =>
    have hpart : ∃ i : Fin 3, 3 * x - (i.val : ℝ) ∈ Icc (0 : ℝ) 1 := by
      by_cases h₁ : x ≤ 1 / 3
      · refine ⟨0, ?_⟩
        norm_num only [Fin.val_zero, Nat.cast_zero, sub_zero, mem_Icc]
        exact ⟨by linarith [hx.1], by linarith⟩
      by_cases h₂ : x ≤ 2 / 3
      · refine ⟨1, ?_⟩
        norm_num only [Fin.val_one, Nat.cast_one, mem_Icc]
        exact ⟨by linarith, by linarith⟩
      · exact ⟨2, by change 0 ≤ 3 * x - 2 ∧ 3 * x - 2 ≤ 1; exact ⟨by linarith, by linarith [hx.2]⟩⟩
    obtain ⟨i, hi⟩ := hpart
    let d : Digit := ⟨(i, 0), fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.snd h)⟩
    have h := mem_carpet_of_similarity (d := d) (ih hi)
    convert h using 1
    apply PiLp.ext
    intro j
    fin_cases j
    · change x = (1 / 3 : ℝ) * (3 * x - (i.val : ℝ) + (i.val : ℝ))
      ring
    · change ((3 : ℝ) ^ (n + 1))⁻¹ =
        (1 / 3 : ℝ) * (((3 : ℝ) ^ n)⁻¹ + (d.val.2.val : ℝ))
      rw [show d.val.2.val = 0 from rfl, Nat.cast_zero]
      simp only [pow_succ, mul_inv_rev, add_zero, one_div]

private abbrev UnitInterval := ↥(Icc (0 : ℝ) 1)

private noncomputable def horizontalSegment (n : ℕ) (x : UnitInterval) : Carpet :=
  ⟨WithLp.toLp 2 ![(x : ℝ), ((3 : ℝ) ^ n)⁻¹], triadic_height_segment_in_carpet n x.property⟩

private theorem continuous_horizontalSegment (n : ℕ) : Continuous (horizontalSegment n) := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_subtypeVal
  · exact continuous_const

private theorem continuous_horizontalCoordinate : Continuous (fun z : Carpet ↦ z.val 0) :=
  (PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal

theorem one_lt_of_quasisymmetric_regular_carpet {θ : MetricSpace Carpet} {p : ℝ}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (hreg : HasAhlforsRegularMeasure θ p) :
    1 < p := by
  by_contra! hp
  let d : MetricSpace Carpet := dCarpet
  have hBase : @CompactSpace Carpet (d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace) :=
    isCompact_iff_compactSpace.mp isCompact_carpet
  have hU := @IsQuasisymmetricIdentity.isCompact Carpet d θ hθ univ
    (@isCompact_univ Carpet d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace hBase)
  let : MetricSpace Carpet := θ
  let : PseudoMetricSpace Carpet := θ.toPseudoMetricSpace
  let : PseudoEMetricSpace Carpet := θ.toPseudoMetricSpace.toPseudoEMetricSpace
  let : UniformSpace Carpet := θ.toPseudoMetricSpace.toUniformSpace
  let : TopologicalSpace Carpet := θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : MeasurableSpace Carpet := borel Carpet
  let : BorelSpace Carpet := ⟨rfl⟩
  let : CompactSpace Carpet := isCompact_univ_iff.mp hU
  obtain ⟨μ, hμ, C, hC, hreg⟩ := hreg
  let : μ.OuterRegular := hμ
  let L (n : ℕ) := range (horizontalSegment n)
  let x (n : ℕ) := horizontalSegment n ⟨0, ⟨le_rfl, zero_le_one⟩⟩
  let y (n : ℕ) := horizontalSegment n ⟨1, ⟨zero_le_one, le_rfl⟩⟩
  have hx (n : ℕ) : x n ∈ L n := mem_range_self _
  have hy (n : ℕ) : y n ∈ L n := mem_range_self _
  let : CompactSpace UnitInterval := isCompact_iff_compactSpace.mp isCompact_Icc
  let : PreconnectedSpace UnitInterval := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hcontL (n : ℕ) : Continuous (horizontalSegment n) := by
    change @Continuous UnitInterval Carpet _ θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _
    exact @Continuous.comp UnitInterval Carpet Carpet _
      d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      _ _ hθ.1 (continuous_horizontalSegment n)
  have hLc (n : ℕ) : IsCompact (L n) := isCompact_range (hcontL n)
  have hLconn (n : ℕ) : IsPreconnected (L n) := isPreconnected_range (hcontL n)
  have hdis : Pairwise (fun i j ↦ Disjoint (L i) (L j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun z hi hj ↦ ?_
    obtain ⟨a, ha⟩ := hi
    obtain ⟨b, hb⟩ := hj
    have hv : ((3 : ℝ) ^ i)⁻¹ = ((3 : ℝ) ^ j)⁻¹ :=
      congrArg (fun z : Carpet ↦ z.val 1) (ha.trans hb.symm)
    exact hij ((pow_right_strictMono₀ (by norm_num : (1 : ℝ) < 3)).injective (inv_injective hv))
  let f (z : Carpet) := z.val 0
  have hf : Continuous f := @Continuous.comp Carpet Carpet ℝ
    θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace _ _ _ continuous_horizontalCoordinate hθ.2.1
  have hfU : UniformContinuous f := CompactSpace.uniformContinuous_of_continuous hf
  obtain ⟨ε, hε, hδ⟩ := Metric.uniformContinuous_iff.mp hfU (1 : ℝ) zero_lt_one
  have hsep (n : ℕ) : ε ≤ dist (x n) (y n) := by
    by_contra! hd
    have ht := hδ hd
    change dist (0 : ℝ) 1 < 1 at ht
    simp [Real.dist_eq] at ht
  have hDiam : 0 < Metric.diam (univ : Set Carpet) :=
    hε.trans_le ((hsep 0).trans (Metric.dist_le_diam_of_mem isCompact_univ.isBounded
      (mem_univ _) (mem_univ _)))
  have hm := measure_univ_lt_top_of_ball_upper μ hDiam (fun x r hr hr' ↦ (hreg x r hr hr').2)
  let c := C⁻¹
  have hc : 0 < c := inv_pos.mpr (zero_lt_one.trans_le hC)
  let R := min 1 (Metric.diam (univ : Set Carpet))
  have hR : 0 < R := lt_min zero_lt_one hDiam
  have hball (x : Carpet) (r : ℝ) (hr : 0 < r) (hr' : r ≤ R) :
      ENNReal.ofReal (c * r) ≤ μ (Metric.ball x r) := by
    have hpow : r ≤ r ^ p := by
      conv_lhs => rw [← Real.rpow_one r]
      exact Real.rpow_le_rpow_of_exponent_ge hr (hr'.trans (min_le_left _ _)) hp
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hpow hc.le)).trans
      ((hreg x r hr (hr'.trans (min_le_right _ _))).1)
  let m := c * ε / 2
  have hmpos : 0 < m := by dsimp only [m]; positivity
  have hmass (n : ℕ) : ENNReal.ofReal m ≤ μ (L n) := by
    refine (ENNReal.ofReal_le_ofReal ?_).trans
      (measure_continuum_ge_of_linear_ball_lower μ hR hball (hLc n) (hLconn n) (hx n) (hy n))
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hsep n) hc.le) zero_le_two
  obtain ⟨N, hN⟩ := exists_nat_gt ((μ univ).toReal / m)
  have hpack : (∑ _ : Fin N, ENNReal.ofReal m) ≤ μ univ := calc
    _ ≤ ∑ i : Fin N, μ (L i.val) := Finset.sum_le_sum fun i _ ↦ hmass i
    _ = μ (⋃ i ∈ (Finset.univ : Finset (Fin N)), L i.val) :=
      (measure_biUnion_finset (fun i _ j _ hij ↦ hdis (fun he ↦ hij (Fin.ext he)))
        (fun i _ ↦ (hLc i).isClosed.measurableSet)).symm
    _ ≤ _ := measure_mono (subset_univ _)
  have hbig : ENNReal.ofReal ((N : ℝ) * m) ≤ μ univ := by
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hpack
  rw [← ENNReal.ofReal_toReal hm.ne] at hbig
  have hle := (ENNReal.ofReal_le_ofReal_iff ENNReal.toReal_nonneg).mp hbig
  exact ((div_lt_iff₀ hmpos).mp hN).not_ge hle

end AttainmentCarpet
