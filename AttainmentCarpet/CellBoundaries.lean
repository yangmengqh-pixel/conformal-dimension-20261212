module

public import AttainmentCarpet.DensityCells
public import AttainmentCarpet.CellPacking
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Cell boundaries have zero regular measure

A uniformly large grandchild inside the open square is disjoint from all
coarser perimeters. Apply the relative error estimate to a single perimeter.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)

/-- The perimeter of the square of (a), viewed on the carpet carrier. -/
@[expose] noncomputable def gridPerimeterInCarpet {n : ℕ} (a : Vertex n) : Set Carpet :=
  Subtype.val ⁻¹' gridPerimeter a

theorem isCompact_gridPerimeterInCarpet {n : ℕ} (a : Vertex n) :
    IsCompact (gridPerimeterInCarpet a) := by
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  have hclosed : IsClosed (gridPerimeter a) := by
    have hset : gridPerimeter a = gridSquare a ∩ ⋃ j : Fin 2,
        ({x | (3 : ℝ) ^ n * x j = (gridIndex a j : ℝ)} ∪
          {x | (3 : ℝ) ^ n * x j = (gridIndex a j : ℝ) + 1}) := by
      ext x
      simp only [mem_gridPerimeter_iff, mem_inter_iff, mem_iUnion, mem_union, Set.mem_ofPred_eq]
    rw [hset]
    refine ((isCompact_stage 0).image (continuous_gridMap a)).isClosed.inter
      (isClosed_iUnion_of_finite fun j ↦ ?_)
    have hc : Continuous (fun x : Plane ↦ (3 : ℝ) ^ n * x j) :=
      continuous_const.mul (PiLp.continuous_apply 2 _ j)
    exact (isClosed_eq hc continuous_const).union (isClosed_eq hc continuous_const)
  exact (hclosed.preimage continuous_subtypeVal).isCompact

theorem isOpen_gridCellInterior {n : ℕ} (a : Vertex n) : IsOpen (gridCellInterior a) := by
  have h : gridCellInterior a = ⋂ j : Fin 2,
      ({x : Carpet | (gridIndex a j : ℝ) < (3 : ℝ) ^ n * x.val j} ∩
        {x : Carpet | (3 : ℝ) ^ n * x.val j < (gridIndex a j : ℝ) + 1}) := by
    ext x
    simp only [gridCellInterior, mem_iInter, mem_inter_iff, Set.mem_ofPred_eq]
  rw [h]
  refine isOpen_iInter_of_finite fun j ↦ ?_
  have hc : Continuous (fun x : Carpet ↦ (3 : ℝ) ^ n * x.val j) :=
    continuous_const.mul ((PiLp.continuous_apply 2 _ j).comp continuous_subtypeVal)
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

theorem gridCell_sdiff_interior_eq_gridPerimeter {n : ℕ} (a : Vertex n) :
    gridCellInCarpet a \ gridCellInterior a = gridPerimeterInCarpet a := by
  ext x
  constructor
  · rintro ⟨hx, hxi⟩
    have hs := gridCell_subset_gridSquare a hx
    obtain ⟨j, hj⟩ := not_forall.mp hxi
    obtain ⟨hl, hu⟩ := mem_gridSquare_iff.mp hs j
    change ¬ ((gridIndex a j : ℝ) < (3 : ℝ) ^ n * x.val j ∧
      (3 : ℝ) ^ n * x.val j < (gridIndex a j : ℝ) + 1) at hj
    refine mem_gridPerimeter_iff.mpr ⟨hs, j, ?_⟩
    by_cases h : (gridIndex a j : ℝ) < (3 : ℝ) ^ n * x.val j
    · exact Or.inr (hu.antisymm (not_lt.mp (fun h' ↦ hj ⟨h, h'⟩)))
    · exact Or.inl ((not_lt.mp h).antisymm hl)
  · intro hx
    refine ⟨gridPerimeter_subset_gridCell a hx, fun hi ↦ ?_⟩
    obtain ⟨_, j, hj | hj⟩ := mem_gridPerimeter_iff.mp hx
    · exact (hi j).1.ne hj.symm
    · exact (hi j).2.ne hj

theorem disjoint_gridCellInterior_gridPerimeter_of_le {m n : ℕ}
    (hn : m ≤ n) (a : Vertex m) (b : Vertex n) :
    Disjoint (gridCellInterior b) (gridPerimeterInCarpet a) := by
  refine Set.disjoint_left.mpr fun x hx hxb ↦ ?_
  obtain ⟨_, j, hj⟩ := mem_gridPerimeter_iff.mp hxb
  have hNat : ∃ t : ℕ, (3 : ℝ) ^ m * x.val j = t := by
    rcases hj with hj | hj
    · exact ⟨gridIndex a j, hj⟩
    · exact ⟨gridIndex a j + 1, by simpa only [Nat.cast_add, Nat.cast_one] using hj⟩
  obtain ⟨t, ht⟩ := hNat
  have hscale : (3 : ℝ) ^ n * x.val j = ((3 ^ (n - m) * t : ℕ) : ℝ) := by
    rw [← Nat.sub_add_cancel hn, pow_add, mul_assoc, ht, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    simp
  obtain ⟨hl, hu⟩ := hx j
  rw [hscale] at hl hu
  have hl' : gridIndex b j < 3 ^ (n - m) * t := by exact_mod_cast hl
  have hu' : 3 ^ (n - m) * t < gridIndex b j + 1 := by exact_mod_cast hu
  omega

/-- The retained digit at the upper-right corner. -/
@[expose] def upperRightDigit : Vertex 1 := ⟨(2, 2), by decide⟩

/-- Append ((0,0)), then ((2,2)). The resulting closed square lies
strictly inside its ancestor's square. -/
@[expose] def interiorGrandchild {n : ℕ} (a : Vertex n) : Vertex (n + 2) :=
  childVertex (childVertex a (cornerVertex 1)) upperRightDigit

theorem interiorGrandchild_subset_gridCellInterior {n : ℕ} (a : Vertex n) :
    gridCellInCarpet (interiorGrandchild a) ⊆ gridCellInterior a := by
  intro x hx j
  have hj : gridIndex (interiorGrandchild a) j = 9 * gridIndex a j + 2 := by
    fin_cases j
    · change 3 * (3 * a.val.1.val + 0) + 2 = 9 * a.val.1.val + 2
      omega
    · change 3 * (3 * a.val.2.val + 0) + 2 = 9 * a.val.2.val + 2
      omega
  have hj' : (gridIndex (interiorGrandchild a) j : ℝ) = 9 * (gridIndex a j : ℝ) + 2 := by
    exact_mod_cast hj
  obtain ⟨hl, hu⟩ := mem_gridSquare_iff.mp (gridCell_subset_gridSquare _ hx) j
  rw [hj', pow_add] at hl hu
  norm_num only [show (3 : ℝ) ^ 2 = 9 by norm_num] at hl hu
  constructor <;> linarith only [hl, hu]

/-- The union of the perimeters of all retained cells, including the
original outside perimeter. -/
@[expose] noncomputable def cellPerimeters : Set Carpet :=
  ⋃ n : ℕ, ⋃ a : Vertex n, gridPerimeterInCarpet a

/-- The reference measure gives zero mass to every cell perimeter combined,
and the union is Borel in the quasisymmetric metric. -/
theorem measurableSet_cellPerimeters_and_measure_zero {θ : MetricSpace Carpet} {p C : ℝ}
    (hp : 0 ≤ p) (hC : 1 ≤ C) (hθ : IsQuasisymmetricIdentity dCarpet θ) :
    letI : MetricSpace Carpet := θ
    letI : PseudoMetricSpace Carpet := θ.toPseudoMetricSpace
    letI : TopologicalSpace Carpet := θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    letI : MeasurableSpace Carpet := borel Carpet
    ∀ μ : Measure Carpet, (∀ x : Carpet, ∀ r : ℝ, 0 < r →
      r ≤ Metric.diam (univ : Set Carpet) →
      ENNReal.ofReal (C⁻¹ * r ^ p) ≤ μ (Metric.ball x r) ∧
      μ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ p)) →
    MeasurableSet cellPerimeters ∧ μ cellPerimeters = 0 := by
  let d : MetricSpace Carpet := dCarpet
  have hBase : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  have hCompact := @IsQuasisymmetricIdentity.isCompact Carpet d θ hθ univ
    (@isCompact_univ Carpet d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace hBase)
  let : MetricSpace Carpet := θ
  let : PseudoMetricSpace Carpet := θ.toPseudoMetricSpace
  let : PseudoEMetricSpace Carpet := θ.toPseudoMetricSpace.toPseudoEMetricSpace
  let : UniformSpace Carpet := θ.toPseudoMetricSpace.toUniformSpace
  let : TopologicalSpace Carpet := θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : MeasurableSpace Carpet := borel Carpet
  let : BorelSpace Carpet := ⟨rfl⟩
  let : CompactSpace Carpet := isCompact_univ_iff.mp hCompact
  intro μ hreg
  obtain ⟨hfinite, c, A, hc, hA, hcell⟩ := exists_gridCell_measure_diam_bounds hp hC hθ μ hreg
  let : IsFiniteMeasure μ := hfinite
  have hinner : μ.InnerRegularCompactLTTop := inferInstance
  obtain ⟨B, hB, hchild⟩ := exists_quasisymmetric_parent_diam_le_mul_child hθ
  let e : ℝ := c / (A * (B * B) ^ p)
  have hBB : 0 < (B * B) ^ p := Real.rpow_pos_of_pos (mul_pos hB hB) _
  have he : 0 < e := div_pos hc (mul_pos hA hBB)
  have hmass {n : ℕ} (a : Vertex n) :
      ENNReal.ofReal e * μ (gridCellInCarpet a) ≤ μ (gridCellInCarpet (interiorGrandchild a)) := by
    let D := Metric.diam (gridCellInCarpet a)
    let D' := Metric.diam (gridCellInCarpet (interiorGrandchild a))
    have hD : D ≤ (B * B) * D' := by
      rw [mul_assoc]
      exact (hchild n a (cornerVertex 1)).trans
        (mul_le_mul_of_nonneg_left (hchild (n + 1) (childVertex a (cornerVertex 1)) upperRightDigit) hB.le)
    have hpow := Real.rpow_le_rpow (Metric.diam_nonneg (s := gridCellInCarpet a)) hD hp
    have hreal : e * (A * D ^ p) ≤ c * D' ^ p := calc
      _ ≤ e * (A * ((B * B) * D') ^ p) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow hA.le) he.le
      _ = c * D' ^ p := by
        rw [Real.mul_rpow (mul_nonneg hB.le hB.le) Metric.diam_nonneg]
        dsimp only [e]
        field_simp [hA.ne', hBB.ne']
        rfl
    calc
      _ ≤ ENNReal.ofReal e * ENNReal.ofReal (A * D ^ p) := mul_le_mul' le_rfl (hcell a).2
      _ = ENNReal.ofReal (e * (A * D ^ p)) := (ENNReal.ofReal_mul he.le).symm
      _ ≤ _ := (ENNReal.ofReal_le_ofReal hreal).trans (hcell (interiorGrandchild a)).1
  have hperim (m : ℕ) (a : Vertex m) : IsCompact (gridPerimeterInCarpet a) :=
    hθ.isCompact (isCompact_gridPerimeterInCarpet a)
  refine ⟨MeasurableSet.iUnion (fun m ↦ MeasurableSet.iUnion
    (fun a ↦ (hperim m a).measurableSet)), ?_⟩
  refine measure_iUnion_null_iff.mpr (fun m ↦ measure_iUnion_null_iff.mpr fun a ↦ ?_)
  let E := gridPerimeterInCarpet a
  change μ E = 0
  by_contra hpos
  have hevent := eventually_exists_gridCell_small_relative_error hθ μ μ hfinite hfinite hinner
    (hperim m a) (pos_iff_ne_zero.mpr hpos) _ (ENNReal.ofReal_pos.mpr he)
  obtain ⟨n, hn, b, _, hb⟩ := ((eventually_ge_atTop m).and hevent).exists
  have hsub : gridCellInCarpet (interiorGrandchild b) ⊆ gridCellInCarpet b \ E := by
    intro x hx
    have hi := interiorGrandchild_subset_gridCellInterior b hx
    exact ⟨gridCellInterior_subset b hi,
      Set.disjoint_left.mp (disjoint_gridCellInterior_gridPerimeter_of_le hn a b) hi⟩
  exact (not_lt_of_ge ((hmass b).trans (measure_mono hsub))) hb

end AttainmentCarpet
