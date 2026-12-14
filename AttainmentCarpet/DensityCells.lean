module

public import AttainmentCarpet.CellMetric
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.NormNum

/-!
# Cells with small relative mass outside a compact set

The four parity classes let us sum over closed cells without discarding mass
on their boundaries.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)

/-- In a quasisymmetric metric on the carpet, every sufficiently fine level
contains a cell of positive reference measure with an arbitrarily small
relative amount of the error measure outside the compact set. -/
theorem eventually_exists_gridCell_small_relative_error {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) :
    letI : MetricSpace Carpet := θ
    letI : TopologicalSpace Carpet := θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    letI : MeasurableSpace Carpet := borel Carpet
    ∀ (μ ω : Measure Carpet), IsFiniteMeasure μ → IsFiniteMeasure ω →
      ω.InnerRegularCompactLTTop → ∀ {E : Set Carpet}, IsCompact E → 0 < μ E →
      ∀ ε : ℝ≥0∞, 0 < ε → ∀ᶠ n in atTop, ∃ a : Vertex n,
        0 < μ (gridCellInCarpet a) ∧ ω (gridCellInCarpet a \ E) < ε * μ (gridCellInCarpet a) := by
  classical
  let : MetricSpace Carpet := θ
  let : PseudoMetricSpace Carpet := θ.toPseudoMetricSpace
  let : PseudoEMetricSpace Carpet := θ.toPseudoMetricSpace.toPseudoEMetricSpace
  let : UniformSpace Carpet := θ.toPseudoMetricSpace.toUniformSpace
  let : TopologicalSpace Carpet := θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : MeasurableSpace Carpet := borel Carpet
  let : BorelSpace Carpet := ⟨rfl⟩
  intro μ ω hμ hω hωreg E hE hEpos ε hε
  let : IsFiniteMeasure μ := hμ
  let : IsFiniteMeasure ω := hω
  let : ω.InnerRegularCompactLTTop := hωreg
  let ρ : ℝ≥0∞ := (ε * μ E) / 4
  have hρ : 0 < ρ := ENNReal.div_pos (ENNReal.mul_pos hε.ne' hEpos.ne').ne' (by norm_num)
  obtain ⟨O, hEO, hO, hOω⟩ := hE.exists_isOpen_lt_add (μ := ω) hρ.ne'
  have hsmall : ω (O \ E) < ρ :=
    measure_sdiff_lt_of_lt_add hE.measurableSet.nullMeasurableSet hEO (measure_ne_top ω E) hOω
  obtain ⟨δ, hδ, hthick⟩ := hE.exists_thickening_subset_open hO hEO
  obtain ⟨k, hk⟩ := exists_uniform_gridCell_diam_lt hθ δ hδ
  filter_upwards [eventually_ge_atTop k] with n hn
  let A := @gridCellInCarpet n
  let s := Finset.univ.filter (fun a : Vertex n ↦ (A a ∩ E).Nonempty)
  have hA (a : Vertex n) : IsCompact (A a) :=
    hθ.isCompact (isCompact_gridCellInCarpet a)
  have hcover : E ⊆ ⋃ a ∈ s, A a := by
    intro x hx
    have h : x.val ∈ ⋃ a : Vertex n, gridCell a := by
      simpa only [← carpet_eq_iUnion_gridCell n] using x.property
    obtain ⟨a, ha⟩ := mem_iUnion.mp h
    exact mem_iUnion.mpr ⟨a, mem_iUnion.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨x, ha, hx⟩⟩, ha⟩⟩
  have hcontain (a : Vertex n) (ha : a ∈ s) : A a ⊆ O := by
    obtain ⟨y, hy, hyE⟩ := (Finset.mem_filter.mp ha).2
    intro x hx
    apply hthick
    exact Metric.mem_thickening_iff.mpr ⟨y, hyE,
      (Metric.dist_le_diam_of_mem (hA a).isBounded hx hy).trans_lt (hk n hn a)⟩
  have hfiber (c : Fin 2 × Fin 2) :
      (∑ a ∈ s.filter (fun a ↦ gridCellColor a = c), ω (A a \ E)) ≤ ω (O \ E) := by
    rw [← measure_biUnion_finset]
    · apply measure_mono
      intro x hx
      obtain ⟨a, ha⟩ := mem_iUnion.mp hx
      obtain ⟨has, hxa, hxE⟩ := mem_iUnion.mp ha
      exact ⟨hcontain a (Finset.mem_filter.mp has).1 hxa, hxE⟩
    · intro a ha b hb hab
      have hcolor := (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm
      refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
      exact Set.disjoint_left.mp (disjoint_gridSquare_of_same_color hab hcolor)
        (gridCell_subset_gridSquare a hx.1) (gridCell_subset_gridSquare b hy.1)
    · exact fun a _ ↦ (hA a).measurableSet.diff hE.measurableSet
  have hsum : (∑ a ∈ s, ω (A a \ E)) ≤ 4 * ω (O \ E) := by
    calc
      _ = ∑ c : Fin 2 × Fin 2, ∑ a ∈ s.filter (fun a ↦ gridCellColor a = c), ω (A a \ E) :=
        (s.sum_fiberwise gridCellColor (fun a ↦ ω (A a \ E))).symm
      _ ≤ ∑ _ : Fin 2 × Fin 2, ω (O \ E) := Finset.sum_le_sum (fun c _ ↦ hfiber c)
      _ = _ := by simp
  have hbase : μ E ≤ ∑ a ∈ s, μ (A a) :=
    (measure_mono hcover).trans (measure_biUnion_finset_le s A)
  by_contra! h
  have hwrong (a : Vertex n) : ε * μ (A a) ≤ ω (A a \ E) := by
    by_cases ha : 0 < μ (A a)
    · exact h a ha
    · rw [le_antisymm (not_lt.mp ha) zero_le, mul_zero]
      exact zero_le
  have himpossible : ε * μ E < ε * μ E := calc
    ε * μ E ≤ ε * ∑ a ∈ s, μ (A a) := mul_le_mul' le_rfl hbase
    _ = ∑ a ∈ s, ε * μ (A a) := Finset.mul_sum _ _ _
    _ ≤ ∑ a ∈ s, ω (A a \ E) := Finset.sum_le_sum (fun a _ ↦ hwrong a)
    _ ≤ 4 * ω (O \ E) := hsum
    _ < 4 * ρ := ENNReal.mul_lt_mul_right (by norm_num) (by norm_num) hsmall
    _ = ε * μ E := by rw [mul_comm, ENNReal.div_mul_cancel (by norm_num) (by norm_num)]
  exact lt_irrefl _ himpossible

end AttainmentCarpet
