module

public import AttainmentCarpet.FixedControlBallGeometry
public import AttainmentCarpet.AdditiveCellMasses
public import AttainmentCarpet.WeightedScales

/-!
# From additive cylinder masses to ball bounds

The upper bound uses a single generation of cylinders meeting an open
ball. The lower bound uses one closed cylinder wholly inside the ball.
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace AttainmentCarpet

local notation "dCarpet" => euclideanCarpetMetric
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]
local instance : MeasurableSpace Carpet := borelIn[dCarpet]
local instance : BorelSpace Carpet := ⟨rfl⟩

private theorem cellDiameter_block_zero (θ : MetricSpace Carpet) (n : ℕ) (u : BlockVertex n 0) :
    carpetCellDiameter θ u = diamIn[θ] (univ : Set Carpet) := by
  let v : Vertex 0 := vertexDepthEquiv (Nat.zero_mul n) u
  have he : v = cornerVertex 0 := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext
    · have h := v.val.1.isLt
      norm_num at h
      omega
    · have h := v.val.2.isLt
      norm_num at h
      omega
  rw [← carpetCellDiameter_vertexDepthEquiv (Nat.zero_mul n) θ u]
  change carpetCellDiameter θ v = _
  rw [he,carpetCellDiameter_corner_zero]

theorem exists_blockCell_comparable_diameter {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {n : ℕ} (hn : 0 < n) {a : ℝ}
    (hchild : ∀ k (u : BlockVertex n k) (v : Vertex n),
      a * carpetCellDiameter θ u ≤ carpetCellDiameter θ (blockChildEquiv n k (u,v)))
    (ha : 0 < a) (x : Carpet) {r : ℝ} (hr : 0 < r)
    (hR : r ≤ diamIn[θ] (univ : Set Carpet)) :
    ∃ (k : ℕ) (u : BlockVertex n k), x ∈ gridCellInCarpet u ∧
      a*r ≤ carpetCellDiameter θ u ∧ carpetCellDiameter θ u ≤ r := by
  let A := Classical.choice (nonempty_blockPointAddress n x)
  obtain ⟨k,hk⟩ := exists_uniform_gridCell_diam_lt hθ r hr
  have hex : ∃ j : ℕ, carpetCellDiameter θ (A.cell j) ≤ r :=
    ⟨k,(hk (k*n) (Nat.le_mul_of_pos_right k hn) (A.cell k)).le⟩
  let j := Nat.find hex
  have hj : carpetCellDiameter θ (A.cell j) ≤ r := Nat.find_spec hex
  refine ⟨j,A.cell j,A.contains j,?_,hj⟩
  by_cases hj₀ : j = 0
  · rw [hj₀, cellDiameter_block_zero]
    have hr' : r = diamIn[θ] (univ : Set Carpet) :=
      hR.antisymm (by rwa [hj₀, cellDiameter_block_zero] at hj)
    obtain ⟨v,hv⟩ := A.child 0
    have hh := hchild 0 (A.cell 0) v
    rw [hv, cellDiameter_block_zero, ← hr'] at hh
    refine hh.trans ?_
    apply @Metric.diam_mono Carpet pMetric[θ]
    · exact subset_univ _
    · exact (@IsCompact.isBounded Carpet pMetric[θ] _
        (hθ.isCompact (isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp isCompact_carpet))))
  · let i := j-1
    have hi : i+1 = j := Nat.sub_add_cancel (Nat.pos_of_ne_zero hj₀)
    have hprev : r < carpetCellDiameter θ (A.cell i) :=
      lt_of_not_ge (Nat.find_min hex (show i < j by omega))
    obtain ⟨v,hv⟩ := A.child i
    have hh := hchild i (A.cell i) v
    rw [hv] at hh
    exact (mul_le_mul_of_nonneg_left hprev.le ha.le).trans (by rw [← hi]; exact hh)

namespace AdditiveCellMasses

variable {n : ℕ} (W : AdditiveCellMasses n)

theorem exists_measure_ball_bounds (hn : 0 < n)
    {η : ℝ≥0 ≃ₜ ℝ≥0} (hη : StrictMono η) {θ : MetricSpace Carpet}
    (hθ : HasQuasisymmetryControl η θ) {s C : ℝ} (hs : 0 < s) (hC : 0 < C)
    (hup : ∀ k u, W.mass k u ≤ C * carpetCellDiameter θ u ^ s) :
    ∃ (μ : @Measure Carpet borelIn[θ]), μ univ = 1 ∧
      (∃ U > (0:ℝ), ∀ x r, 0 < r → μ (ballIn[θ] x r) ≤ ENNReal.ofReal (U*r^s)) ∧
      (∀ c > (0:ℝ), (∀ k u, c * carpetCellDiameter θ u ^ s ≤ W.mass k u) →
        ∃ L > (0:ℝ), ∀ x r, 0 < r → r ≤ diamIn[θ] (univ : Set Carpet) →
          ENNReal.ofReal (L*r^s) ≤ μ (ballIn[θ] x r)) := by
  have hqs := hθ.quasisymmetric hη
  obtain ⟨a,ha,_,hchild⟩ := exists_fixedControl_blockChild_diameter_lower η hη n
  obtain ⟨K,hK,N,hN,hcover⟩ := exists_fixedControl_ball_cover_at_comparable_depth η hη ha
  obtain ⟨μ,huniv,hμlow,hμup⟩ := W.exists_measure
  let D := diamIn[θ] (univ : Set Carpet)
  have hD : 0 < D := by
    dsimp only [D]
    rw [← carpetCellDiameter_corner_zero]
    exact carpetCellDiameter_pos hqs _
  let M := (N:ℝ)*C*K^s
  have hM : 0 < M := mul_pos (mul_pos (by exact_mod_cast hN) hC) (Real.rpow_pos_of_pos hK _)
  let U := max M (D^s)⁻¹
  have hU : 0 < U := hM.trans_le (le_max_left _ _)
  have hupper (x : Carpet) (r : ℝ) (hr : 0 < r) :
      (μ : Measure Carpet) (ballIn[θ] x r) ≤ ENNReal.ofReal (U*r^s) := by
    by_cases hrd : r ≤ D
    · obtain ⟨k,u,hx,hlo,hhi⟩ := exists_blockCell_comparable_diameter hqs hn
        (hchild θ hθ) ha x hr hrd
      obtain ⟨T,hT,hTcover,hTd⟩ := hcover θ hθ u x r hr hx hlo hhi
      have hball : @IsOpen Carpet topIn[dCarpet] (ballIn[θ] x r) := by
        rw [← hqs.topology_eq]
        exact @Metric.isOpen_ball Carpet pMetric[θ] _ _
      apply (hμup k T _ hball hTcover).trans
      apply ENNReal.ofReal_le_ofReal
      have hsum : ∑ b ∈ T, W.mass k b ≤ (T.card : ℝ)*(C*(K*r)^s) := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun b hb ↦ (hup k b).trans (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (@Metric.diam_nonneg Carpet _ pMetric[θ]) (hTd b hb) hs.le) hC.le)
      have hcard : (T.card : ℝ) ≤ N := by exact_mod_cast hT
      refine hsum.trans ((mul_le_mul_of_nonneg_right hcard
        (mul_nonneg hC.le (Real.rpow_nonneg (mul_pos hK hr).le _))).trans ?_)
      rw [Real.mul_rpow hK.le hr.le,← mul_assoc,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hr.le _)
    · apply (measure_mono (subset_univ _)).trans
      rw [huniv,← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have hh := Real.rpow_le_rpow hD.le (le_of_not_ge hrd) hs.le
      have he := mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr (Real.rpow_nonneg hD.le s))
      rw [inv_mul_cancel₀ (Real.rpow_pos_of_pos hD _).ne'] at he
      exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hr.le _))
  have hlower (c : ℝ) (hc : 0 < c) (hlo : ∀ k u, c * carpetCellDiameter θ u ^ s ≤ W.mass k u) :
      ∃ L > (0:ℝ), ∀ x r, 0 < r → r ≤ D →
        ENNReal.ofReal (L*r^s) ≤ (μ : Measure Carpet) (ballIn[θ] x r) := by
    refine ⟨c*(a/2)^s,mul_pos hc (Real.rpow_pos_of_pos (half_pos ha) _),fun x r hr hrd ↦ ?_⟩
    obtain ⟨k,u,hx,hDlo,hDhi⟩ := exists_blockCell_comparable_diameter hqs hn
      (hchild θ hθ) ha x (half_pos hr) ((half_lt_self hr).le.trans hrd)
    have hcontained : gridCellInCarpet u ⊆ ballIn[θ] x r := by
      intro y hy
      exact (@Metric.dist_le_diam_of_mem Carpet _ y x pMetric[θ]
        (@IsCompact.isBounded Carpet pMetric[θ] _ (hqs.isCompact (isCompact_gridCellInCarpet u))) hy hx
        |>.trans hDhi).trans_lt (half_lt_self hr)
    refine (ENNReal.ofReal_le_ofReal ?_).trans ((hμlow k u).trans (measure_mono hcontained))
    apply le_trans _ (hlo k u)
    rw [mul_assoc, ← Real.mul_rpow (half_pos ha).le hr.le, show a/2*r = a*(r/2) by ring]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (mul_pos ha (half_pos hr)).le hDlo hs.le) hc.le
  have hret : ∃ μ : @Measure Carpet borelIn[dCarpet], μ univ = 1 ∧
      (∃ U > (0:ℝ), ∀ x r, 0 < r → μ (ballIn[θ] x r) ≤ ENNReal.ofReal (U*r^s)) ∧
      (∀ c > (0:ℝ), (∀ k u, c * carpetCellDiameter θ u ^ s ≤ W.mass k u) →
        ∃ L > (0:ℝ), ∀ x r, 0 < r → r ≤ D →
          ENNReal.ofReal (L*r^s) ≤ μ (ballIn[θ] x r)) :=
    ⟨μ,huniv,⟨U,hU,hupper⟩,hlower⟩
  have hBorel : borelIn[dCarpet] = borelIn[θ] := congrArg (fun t ↦ @borel Carpet t) hqs.topology_eq.symm
  rw [← hBorel]
  exact hret

theorem le_carpetHausdorffDimension (hn : 0 < n)
    {η : ℝ≥0 ≃ₜ ℝ≥0} (hη : StrictMono η) {θ : MetricSpace Carpet}
    (hθ : HasQuasisymmetryControl η θ) {s C : ℝ} (hs : 0 < s) (hC : 0 < C)
    (hup : ∀ k u, W.mass k u ≤ C * carpetCellDiameter θ u ^ s) :
    ENNReal.ofReal s ≤ carpetHausdorffDimension θ := by
  obtain ⟨μ,hμ,⟨U,hU,hu⟩,_⟩ := W.exists_measure_ball_bounds hn hη hθ hs hC hup
  have hB : @BorelSpace Carpet topIn[θ] borelIn[θ] := @BorelSpace.mk Carpet topIn[θ] borelIn[θ] rfl
  exact @ofReal_le_dimH_of_ball_upper Carpet θ borelIn[θ] hB μ (hμ.trans_ne one_ne_zero)
    s U hs hU hu

theorem hasAhlforsRegularMeasure (hn : 0 < n)
    {η : ℝ≥0 ≃ₜ ℝ≥0} (hη : StrictMono η) {θ : MetricSpace Carpet}
    (hθ : HasQuasisymmetryControl η θ) {s C c : ℝ} (hs : 0 < s) (hC : 0 < C) (hc : 0 < c)
    (hup : ∀ k u, W.mass k u ≤ C * carpetCellDiameter θ u ^ s)
    (hlo : ∀ k u, c * carpetCellDiameter θ u ^ s ≤ W.mass k u) :
    HasAhlforsRegularMeasure θ s := by
  obtain ⟨μ,hμ,⟨U,hU,hu⟩,hl⟩ := W.exists_measure_ball_bounds hn hη hθ hs hC hup
  obtain ⟨L,hL,hlo'⟩ := hl c hc hlo
  let C₀ := max 1 (max L⁻¹ U)
  have hC₀ : 1 ≤ C₀ := le_max_left _ _
  have hL₀ : C₀⁻¹ ≤ L := (inv_le_comm₀ (zero_lt_one.trans_le hC₀) hL).mpr
    ((le_max_left _ _).trans (le_max_right _ _))
  have hU₀ : U ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  let : MetricSpace Carpet := θ
  let : PseudoMetricSpace Carpet := pMetric[θ]
  let : PseudoEMetricSpace Carpet := pMetric[θ].toPseudoEMetricSpace
  let : TopologicalSpace Carpet := topIn[θ]
  let : MeasurableSpace Carpet := borelIn[θ]
  let : BorelSpace Carpet := ⟨rfl⟩
  let : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.one_lt_top⟩
  exact ⟨μ,inferInstance,C₀,hC₀,fun x r hr hrd ↦
    ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hL₀ (Real.rpow_nonneg hr.le _))).trans
      (hlo' x r hr hrd),
      (hu x r hr).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right hU₀ (Real.rpow_nonneg hr.le _)))⟩⟩

end AdditiveCellMasses

end AttainmentCarpet

end
