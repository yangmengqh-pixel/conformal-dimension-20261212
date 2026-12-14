module

public import AttainmentCarpet.WeightedAtomicMeasures
public import AttainmentCarpet.WeightedCellSelection
public import AttainmentCarpet.EnergyNonSingularity

/-!
# Ahlfors regularity of the weighted carpet

For the lower bound, a whole cylinder of comparable weight is inside
the ball. For the upper bound, all points of the ball lie in cells
touching one address cell at the stopping depth. The bound is applied to
fine cylinders before passing to the weak limit.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal BigOperators Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]

theorem weightedCarpetMetric_hasAhlforsRegularMeasure {n : ℕ} (hn : 0 < n)
    {r : Vertex n → ℝ} (F : BlockBumpSystem r) (hr : ∀ i, 0 < r i ∧ r i < 1)
    (hH : ∀ i, r (horizontalMirror i) = r i) (hV : ∀ i, r (verticalMirror i) = r i)
    {q : ℝ} (hq : 0 < q) (hqweight : (∑ i, r i ^ q) = 1)
    (hθ : IsQuasisymmetricIdentity dCarpet (weightedCarpetMetric hn F hr)) :
    HasAhlforsRegularMeasure (weightedCarpetMetric hn F hr) q := by
  let θ := weightedCarpetMetric hn F hr
  let : MeasurableSpace Carpet := borelIn[dCarpet]
  let : BorelSpace Carpet := ⟨rfl⟩
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  let : Nonempty Carpet := ⟨carpetOrigin⟩
  let mj := blockAtomicFiniteMeasure hr hqweight
  have hmj (j : ℕ) : (mj j : Measure Carpet) univ = 1 := by
    rw [blockAtomicFiniteMeasure_toMeasure,blockAtomicMeasure_univ hr hqweight]
  have hm₀ (j : ℕ) : (mj j).mass ≤ 1 := by
    apply ENNReal.coe_le_coe.mp
    simpa only [FiniteMeasure.ennreal_mass, hmj, ENNReal.coe_one] using (le_refl (1 : ℝ≥0∞))
  obtain ⟨ν,φ,hφ,hν⟩ := @exists_subseq_weakLimit_of_mass_bound Carpet dCarpet _ _ _ _ mj 1
    (Eventually.of_forall hm₀)
  let μ : Measure Carpet := ν
  have hmass : μ univ ≤ 1 := by
    apply @measure_open_le_of_eventually_le Carpet ℕ dCarpet _ _ _ _ _ _ hν univ isOpen_univ
    exact Eventually.of_forall fun j ↦ (hmj (φ j)).le
  have hcell {k : ℕ} (a : BlockVertex n k) :
      ENNReal.ofReal (blockWeight r k a ^ q) ≤ μ (gridCellInCarpet a) := by
    have hc := (isCompact_gridCellInCarpet a).isClosed
    apply @measure_closed_ge_of_eventually_ge Carpet ℕ dCarpet _ _ _ _ _ _ hν (gridCellInCarpet a) hc
    filter_upwards [eventually_ge_atTop k] with j hj
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (hj.trans (hφ.id_le j))
    change ENNReal.ofReal (blockWeight r k a ^ q) ≤ (mj (φ j) : Measure Carpet) (gridCellInCarpet a)
    rw [hl, blockAtomicFiniteMeasure_toMeasure]
    exact blockWeight_le_blockAtomicMeasure_of_cell (l := l) hr hqweight a hc.measurableSet
  obtain ⟨a,b,ha,hab,hb,hrab⟩ := exists_cellWeight_bounds r hr
  have ha₁ : a < 1 := hab.trans_lt hb
  let M := (b/a)^2
  have hM : 1 ≤ M := one_le_pow₀ ((one_le_div₀ ha).mpr hab)
  have hM₀ : 0 < M := zero_lt_one.trans_le hM
  have hclose (j : ℕ) (u v : BlockVertex n j) (h : (gridCellInCarpet u ∩ gridCellInCarpet v).Nonempty) :
      blockWeight r j u ≤ M * blockWeight r j v := blockWeight_le_of_overlap ha hrab hab hH hV h
  let c := (a / (2*M))^q
  have hc : 0 < c := Real.rpow_pos_of_pos (div_pos ha (mul_pos zero_lt_two hM₀)) _
  let U := 9 * (M/a^2)^q + (a⁻¹)^q
  let C := max 1 (max c⁻¹ U)
  have hC : 1 ≤ C := le_max_left _ _
  have hCc : C⁻¹ ≤ c := by
    have h : c⁻¹ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
    rwa [inv_le_comm₀ (zero_lt_one.trans_le hC) hc]
  have hCU : U ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  let A (x : Carpet) : BlockPointAddress n x := Classical.choice (nonempty_blockPointAddress n x)
  have hlow (x : Carpet) (s : ℝ) (hs : 0 < s) (hs₁ : s ≤ 1) :
      ENNReal.ofReal (c * s^q) ≤ μ (ballIn[θ] x s) := by
    let t := s/(2*M)
    have ht : 0 < t := div_pos hs (mul_pos zero_lt_two hM₀)
    have ht₁ : t ≤ 1 := (div_le_iff₀ (mul_pos zero_lt_two hM₀)).mpr (by linarith only [hs₁,hM])
    obtain ⟨k,_,_,hk,hk'⟩ := exists_blockWeight_first_below ha hrab hb (A x) ht ht₁
    let u := (A x).cell (k+1)
    have hsub : gridCellInCarpet u ⊆ ballIn[θ] x s := by
      intro y hy
      change weightedDistance F y x < s
      have hh := weightedDistance_le_of_mem_cell F hr hM₀.le hclose u hy ((A x).contains (k+1))
      have hlt : M * blockWeight r (k+1) u < M*t := mul_lt_mul_of_pos_left hk' hM₀
      have he : M*t = s/2 := by dsimp only [t]; field_simp [hM₀.ne']
      exact hh.trans_lt ((hlt.trans_eq he).trans (half_lt_self hs))
    refine (ENNReal.ofReal_le_ofReal ?_).trans ((hcell u).trans (measure_mono hsub))
    have he : a*t = (a/(2*M))*s := by dsimp only [t]; ring
    dsimp only [c]
    rw [← Real.mul_rpow (div_nonneg ha.le (by positivity)) hs.le,← he]
    exact Real.rpow_le_rpow (mul_nonneg ha.le ht.le) hk hq.le
  have hupper (x : Carpet) (s : ℝ) (hs : 0 < s) :
      μ (ballIn[θ] x s) ≤ ENNReal.ofReal (U * s^q) := by
    by_cases hsa : s ≤ a
    · let t := s/a
      have ht : 0 < t := div_pos hs ha
      have ht₁ : t ≤ 1 := (div_le_one₀ ha).mpr hsa
      obtain ⟨k,hk,hk',_,_⟩ := exists_blockWeight_first_below ha hrab hb (A x) ht ht₁
      let u := (A x).cell k
      let T := closeGridCells u
      let V := ballIn[θ] x s
      have hVo : @IsOpen Carpet topIn[dCarpet] V := by
        rw [← hθ.topology_eq]
        exact @Metric.isOpen_ball Carpet pMetric[θ] x s
      have hnear (y : Carpet) (hy : y ∈ V) : gridSupDistance x y < blockSide n k := by
        by_contra! h
        have hdist := weightedDistance_ge_of_scale hn F hr (fun i ↦ (hrab i).1) ((A x).contains k) h
        have hle : s ≤ a * blockWeight r k u := by
          have h' := mul_le_mul_of_nonneg_left hk ha.le
          rw [show a*t = s by dsimp only [t]; field_simp [ha.ne']] at h'
          exact h'
        change weightedDistance F y x < s at hy
        rw [weightedDistance_comm F y x] at hy
        exact hy.not_ge (hle.trans hdist)
      apply @measure_open_le_of_eventually_le Carpet ℕ dCarpet _ _ _ _ _ _ hν V hVo
      filter_upwards [eventually_ge_atTop k] with j hj
      obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (hj.trans (hφ.id_le j))
      change (mj (φ j) : Measure Carpet) V ≤ _
      rw [hl,blockAtomicFiniteMeasure_toMeasure]
      have hprefix (w : BlockVertex n (k+l)) (hw : blockAtom w ∈ V) : blockPrefix k l w ∈ T := by
        have hmem : blockAtom w ∈ gridCellInCarpet (blockPrefix k l w) := by
          have h := gridCell_blockConcat_subset (blockPrefix k l w) (blockSuffix k l w)
          rw [blockConcat_prefix_suffix] at h
          exact h (blockAtom_mem_gridCell w)
        obtain ⟨z,hzu,hzw⟩ := gridCell_overlap_of_gridSupDistance_lt ((A x).contains k) hmem
          (hnear _ hw)
        exact mem_closeGridCells.mpr ((gridSquare_inter_nonempty_iff u _).mp
          ⟨z.val,gridCell_subset_gridSquare u hzu,gridCell_subset_gridSquare _ hzw⟩)
      refine (blockAtomicMeasure_le_of_prefixes hr hqweight T hVo.measurableSet hprefix).trans
        (ENNReal.ofReal_le_ofReal ?_)
      have hweight (v : BlockVertex n k) (hv : v ∈ T) :
          blockWeight r k v ^ q ≤ (M/a^2 * s)^q := by
        have hidx := mem_closeGridCells.mp hv
        have hR := blockWeight_le_of_closeIndices ha hrab hab hH hV (u := v) (v := u)
          (fun i ↦ ⟨(hidx i).2,(hidx i).1⟩)
        apply Real.rpow_le_rpow (blockWeight_pos_le_one hr _ _).1.le _ hq.le
        refine (hR.trans (mul_le_mul_of_nonneg_left hk'.le hM₀.le)).trans_eq ?_
        dsimp only [t]
        ring
      have hs' : ∑ v ∈ T, blockWeight r k v ^ q ≤ (T.card : ℝ) * (M/a^2 * s)^q := by
        simpa only [Finset.sum_const,nsmul_eq_mul] using Finset.sum_le_sum hweight
      have hcard : (T.card : ℝ) ≤ 9 := by exact_mod_cast card_closeGridCells_le u
      refine hs'.trans ((mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (by positivity) _)).trans ?_)
      rw [Real.mul_rpow (by positivity : 0 ≤ M/a^2) hs.le,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Real.rpow_nonneg (inv_nonneg.mpr ha.le) _))
        (Real.rpow_nonneg hs.le _)
    · apply (measure_mono (subset_univ (ballIn[θ] x s))).trans (hmass.trans ?_)
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      have h : 1 ≤ a⁻¹*s := by rw [inv_mul_eq_div]; exact (one_le_div₀ ha).mpr (le_of_not_ge hsa)
      calc
        _ ≤ (a⁻¹*s)^q := Real.one_le_rpow h hq.le
        _ = (a⁻¹)^q * s^q := Real.mul_rpow (inv_nonneg.mpr ha.le) hs.le
        _ ≤ U*s^q := mul_le_mul_of_nonneg_right
          (le_add_of_nonneg_left (mul_nonneg (by norm_num) (Real.rpow_nonneg (by positivity) _)))
          (Real.rpow_nonneg hs.le _)
  have hdiam : diamIn[θ] (univ : Set Carpet) ≤ 1 := by
    apply @Metric.diam_le_of_forall_dist_le Carpet univ pMetric[θ] 1 zero_le_one
    intro x _ y _
    exact weightedDistance_le_one F hr x y
  have hout : @Measure.OuterRegular Carpet (borelIn[dCarpet]) topIn[θ] μ := by
    rw [hθ.topology_eq]
    exact inferInstance
  have hreg : ∃ η : @Measure Carpet (borelIn[dCarpet]),
      @Measure.OuterRegular Carpet (borelIn[dCarpet]) topIn[θ] η ∧
        ∃ C : ℝ, 1 ≤ C ∧ ∀ x s, 0 < s → s ≤ diamIn[θ] (univ : Set Carpet) →
          ENNReal.ofReal (C⁻¹*s^q) ≤ η (ballIn[θ] x s) ∧ η (ballIn[θ] x s) ≤ ENNReal.ofReal (C*s^q) := by
    refine ⟨μ,hout,C,hC,fun x s hs hs' ↦ ?_⟩
    exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCc (Real.rpow_nonneg hs.le _))).trans
      (hlow x s hs (hs'.trans hdiam)),
      (hupper x s hs).trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCU (Real.rpow_nonneg hs.le _)))⟩
  have hborel : borelIn[dCarpet] = borelIn[θ] := congrArg (fun t ↦ @borel Carpet t) hθ.topology_eq.symm
  rw [hborel] at hreg
  exact hreg

end AttainmentCarpet
