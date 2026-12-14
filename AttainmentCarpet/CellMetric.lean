module

public import AttainmentCarpet.CellGeometry
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Cell distances in the quasisymmetric gauge

This module starts the metric estimates of Section 4. It uses the grid
representation of the cells and the elementary ratio comparisons also used
in the local conformal walk project.
-/

public section

open Filter Set
open scoped NNReal Topology

namespace AttainmentCarpet

/-- Compactness of a set is preserved when the identity is quasisymmetric. -/
theorem IsQuasisymmetricIdentity.isCompact {X : Type*} {d θ : MetricSpace X}
    (h : IsQuasisymmetricIdentity d θ) {A : Set X}
    (hA : @IsCompact X d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace A) :
    @IsCompact X θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace A := by
  have hC := @IsCompact.image X X
    d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace A id hA h.1
  simpa only [image_id] using hC

/-- A ratio bound in the original metric gives the corresponding bound in
the target metric, in the unnormalized distance convention. -/
theorem IsQuasisymmetricIdentity.exists_dist_le_mul {X : Type*} {d θ : MetricSpace X}
    (h : IsQuasisymmetricIdentity d θ) :
    ∃ η : ℝ≥0 ≃ₜ ℝ≥0, StrictMono η ∧
      ∀ (x y z : X) (t : ℝ≥0), x ≠ z →
        @dist X d.toPseudoMetricSpace.toDist x y ≤ t * @dist X d.toPseudoMetricSpace.toDist x z →
        @dist X θ.toPseudoMetricSpace.toDist x y ≤ η t * @dist X θ.toPseudoMetricSpace.toDist x z := by
  obtain ⟨_, _, η, hη, hRatio⟩ := h
  refine ⟨η, hη, fun x y z t hxz hd ↦ ?_⟩
  let dN := @nndist X d.toPseudoMetricSpace.toNNDist
  let θN := @nndist X θ.toPseudoMetricSpace.toNNDist
  have hdpos : 0 < dN x z := by
    change (0 : ℝ) < @dist X d.toPseudoMetricSpace.toDist x z
    exact (@dist_pos X d x z).mpr hxz
  have hθpos : 0 < θN x z := by
    change (0 : ℝ) < @dist X θ.toPseudoMetricSpace.toDist x z
    exact (@dist_pos X θ x z).mpr hxz
  have hd' : dN x y ≤ t * dN x z := by
    exact_mod_cast hd
  have hbound : θN x y / θN x z ≤ η t :=
    (hRatio x y z hxz).trans (hη.monotone ((div_le_iff₀ hdpos).mpr hd'))
  exact_mod_cast (div_le_iff₀ hθpos).mp hbound

/-- A geometric grid cell viewed on the carpet carrier. -/
@[expose] noncomputable def gridCellInCarpet {n : ℕ} (a : Vertex n) : Set Carpet :=
  Subtype.val ⁻¹' gridCell a

/-- Points of the carpet lying in the open square of the cell. -/
@[expose] def gridCellInterior {n : ℕ} (a : Vertex n) : Set Carpet :=
  {x | ∀ j : Fin 2, (gridIndex a j : ℝ) < (3 : ℝ) ^ n * x.val j ∧
    (3 : ℝ) ^ n * x.val j < (gridIndex a j : ℝ) + 1}

theorem gridCellInterior_subset {n : ℕ} (a : Vertex n) :
    gridCellInterior a ⊆ gridCellInCarpet a := by
  intro x hx
  change x.val ∈ gridCell a
  rw [gridCell_eq_carpet_inter_gridSquare]
  exact ⟨x.property, mem_gridSquare_iff.mpr (fun j ↦ ⟨(hx j).1.le, (hx j).2.le⟩)⟩

theorem gridCellInteriors_disjoint {n : ℕ} {a b : Vertex n} (hab : a ≠ b) :
    Disjoint (gridCellInterior a) (gridCellInterior b) := by
  rw [Set.disjoint_left]
  intro x ha hb
  have hIndex (j : Fin 2) : gridIndex a j = gridIndex b j := by
    have h₁ : (gridIndex a j : ℝ) < (gridIndex b j : ℝ) + 1 := (ha j).1.trans (hb j).2
    have h₂ : (gridIndex b j : ℝ) < (gridIndex a j : ℝ) + 1 := (hb j).1.trans (ha j).2
    have h₁' : gridIndex a j < gridIndex b j + 1 := by exact_mod_cast h₁
    have h₂' : gridIndex b j < gridIndex a j + 1 := by exact_mod_cast h₂
    omega
  exact hab (Subtype.ext (Prod.ext (Fin.ext (hIndex 0)) (Fin.ext (hIndex 1))))

theorem isCompact_gridCellInCarpet {n : ℕ} (a : Vertex n) : IsCompact (gridCellInCarpet a) := by
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  exact ((isCompact_gridCell a).isClosed.preimage continuous_subtypeVal).isCompact

private theorem dist_le_two_of_mem_unitSquare {x y : Plane} (hx : x ∈ stage 0) (hy : y ∈ stage 0) :
    dist x y ≤ 2 := by
  have h (j : Fin 2) : (x j - y j) ^ 2 ≤ 1 := by
    have hxy : -1 ≤ x j - y j ∧ x j - y j ≤ 1 := by
      obtain ⟨hx₀, hx₁⟩ := hx j
      obtain ⟨hy₀, hy₁⟩ := hy j
      exact ⟨by linarith, by linarith⟩
    have hsq := (sq_le_sq₀ (abs_nonneg (x j - y j)) zero_le_one).mpr (abs_le.mpr hxy)
    simpa only [sq_abs, one_pow] using hsq
  apply (sq_le_sq₀ dist_nonneg (by norm_num : (0 : ℝ) ≤ 2)).mp
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  linarith only [h 0, h 1]

theorem dist_le_two_mul_gridSide {n : ℕ} {a : Vertex n} {x y : Plane}
    (hx : x ∈ gridSquare a) (hy : y ∈ gridSquare a) :
    dist x y ≤ 2 * ((3 : ℝ) ^ n)⁻¹ := by
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  rw [dist_gridMap, mul_comm 2]
  apply mul_le_mul_of_nonneg_left (dist_le_two_of_mem_unitSquare hx' hy') (by positivity)

private noncomputable def unitTopCorner : Plane := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))

private theorem unitTopCorner_mem : unitTopCorner ∈ carpet :=
  outerPerimeter_subset_carpet
    ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, 0, Or.inr rfl⟩

private def bottomLeft : Digit := ⟨(0, 0), by decide⟩

private noncomputable def unitInteriorPoint : Plane := similarity bottomLeft unitTopCorner

private theorem unitInteriorPoint_mem : unitInteriorPoint ∈ carpet := by
  rw [← retainedUnion_carpet]
  exact mem_iUnion.mpr ⟨bottomLeft, mem_image_of_mem _ unitTopCorner_mem⟩

private theorem unitInteriorPoint_coord (j : Fin 2) : unitInteriorPoint j = (1 : ℝ) / 3 := by
  fin_cases j <;> change (1 / 3 : ℝ) * (1 + (0 : Fin 3).val) = 1 / 3 <;> norm_num

private theorem unitInteriorPoint_separation : (1 / 2 : ℝ) ≤ dist unitInteriorPoint unitTopCorner := by
  have h := PiLp.dist_apply_le unitInteriorPoint unitTopCorner 0
  rw [Real.dist_eq, unitInteriorPoint_coord] at h
  change |(1 : ℝ) / 3 - 1| ≤ _ at h
  exact (by norm_num : (1 / 2 : ℝ) ≤ |(1 : ℝ) / 3 - 1|).trans h

private theorem gridMap_interior_sep {n : ℕ} (a : Vertex n) :
    ((3 : ℝ) ^ n)⁻¹ / 2 ≤ dist (gridMap a unitInteriorPoint) (gridMap a unitTopCorner) := by
  rw [dist_gridMap, div_eq_mul_inv]
  simpa only [one_div] using
    (mul_le_mul_of_nonneg_left unitInteriorPoint_separation
      (show 0 ≤ ((3 : ℝ) ^ n)⁻¹ by positivity))

theorem euclidean_cell_interior_ball {n : ℕ} (a : Vertex n) :
    ∃ x z : Carpet, x ∈ gridCellInCarpet a ∧ z ∈ gridCellInCarpet a ∧
      ((3 : ℝ) ^ n)⁻¹ / 2 ≤ dist x z ∧
      Metric.ball x (((3 : ℝ) ^ n)⁻¹ / 3) ⊆ gridCellInterior a := by
  have hm (y : Plane) (hy : y ∈ carpet) : gridMap a y ∈ carpet := by
    rw [carpet_eq_iUnion_gridCell n]
    exact mem_iUnion.mpr ⟨a, mem_image_of_mem _ hy⟩
  let x : Carpet := ⟨gridMap a unitInteriorPoint, hm _ unitInteriorPoint_mem⟩
  let z : Carpet := ⟨gridMap a unitTopCorner, hm _ unitTopCorner_mem⟩
  refine ⟨x, z, mem_image_of_mem _ unitInteriorPoint_mem, mem_image_of_mem _ unitTopCorner_mem,
    gridMap_interior_sep a, ?_⟩
  intro y hy j
  have hcoord : dist (y.val j) (x.val j) < ((3 : ℝ) ^ n)⁻¹ / 3 :=
    (PiLp.dist_apply_le y.val x.val j).trans_lt hy
  rw [Real.dist_eq, abs_lt] at hcoord
  have hscale : (3 : ℝ) ^ n * x.val j = (1 : ℝ) / 3 + gridIndex a j := by
    change (3 : ℝ) ^ n * gridMap a unitInteriorPoint j = _
    rw [gridMap_apply, unitInteriorPoint_coord, mul_div_cancel₀ _ (by positivity)]
  have hpos : (0 : ℝ) < 3 ^ n := by positivity
  have hlo := mul_lt_mul_of_pos_left hcoord.1 hpos
  have hhi := mul_lt_mul_of_pos_left hcoord.2 hpos
  have hinv : (3 : ℝ) ^ n * ((3 : ℝ) ^ n)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  exact ⟨by nlinarith, by nlinarith⟩

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "distIn[" θ "]" =>
  @dist Carpet (@PseudoMetricSpace.toDist Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ))
local notation "diamIn[" θ "]" => @Metric.diam Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ)
local notation "ballIn[" θ "]" => @Metric.ball Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ)

/-- In a quasisymmetric metric, every cell has positive diameter and a ball
of a common relative radius within the open square of that cell. -/
theorem exists_quasisymmetric_gridCell_interior_ball {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) :
    ∃ c : ℝ, 0 < c ∧ c ≤ 1 ∧ ∀ (n : ℕ) (a : Vertex n),
      0 < diamIn[θ] (gridCellInCarpet a) ∧
      ∃ x ∈ gridCellInCarpet a, ballIn[θ] x (c * diamIn[θ] (gridCellInCarpet a)) ⊆
        gridCellInterior a := by
  obtain ⟨η, _, hratio⟩ := hθ.exists_dist_le_mul
  let A : ℝ := max 1 (2 * (η 4 : ℝ))
  let B : ℝ := max 2 (η 6 : ℝ)
  let c : ℝ := 1 / (A * B)
  have hA₁ : 1 ≤ A := le_max_left _ _
  have hB₂ : 2 ≤ B := le_max_left _ _
  have hA : 0 < A := zero_lt_one.trans_le hA₁
  have hB : 0 < B := zero_lt_two.trans_le hB₂
  have hc : 0 < c := div_pos zero_lt_one (mul_pos hA hB)
  refine ⟨c, hc, ?_, ?_⟩
  · have hAB : 1 ≤ A * B := by
      have h := mul_le_mul hA₁ hB₂ (show (0 : ℝ) ≤ 2 by norm_num) hA.le
      linarith
    exact (one_div_le_one_div_of_le zero_lt_one hAB).trans_eq (one_div_one : (1 / 1 : ℝ) = 1)
  · intro n a
    obtain ⟨x, z, hx, hz, hsep, hball⟩ := euclidean_cell_interior_ball a
    let s : ℝ := ((3 : ℝ) ^ n)⁻¹
    have hs : 0 < s := by dsimp [s]; positivity
    have hxz : x ≠ z := by
      intro he
      rw [he, dist_self] at hsep
      exact (half_pos hs).not_ge hsep
    have hpos : 0 < distIn[θ] x z := (@dist_pos Carpet θ x z).mpr hxz
    have hupper (x y : Carpet) (hx : x ∈ gridCellInCarpet a) (hy : y ∈ gridCellInCarpet a) :
        dist x y ≤ 2 * s :=
      dist_le_two_mul_gridSide (gridCell_subset_gridSquare a hx) (gridCell_subset_gridSquare a hy)
    have hcmp (y : Carpet) (hy : y ∈ gridCellInCarpet a) :
        distIn[θ] x y ≤ (η 4 : ℝ) * distIn[θ] x z := by
      apply hratio x y z 4 hxz
      norm_num
      have hu := hupper x y hx hy
      linarith
    have hC := @IsQuasisymmetricIdentity.isCompact Carpet dCarpet θ hθ
      (gridCellInCarpet a) (isCompact_gridCellInCarpet a)
    have hBound : @Bornology.IsBounded Carpet θ.toPseudoMetricSpace.toBornology
        (gridCellInCarpet a) :=
      @IsCompact.isBounded Carpet θ.toPseudoMetricSpace _ hC
    have hdist_le_diam := @Metric.dist_le_diam_of_mem Carpet _ x z θ.toPseudoMetricSpace hBound hx hz
    have hDiam : diamIn[θ] (gridCellInCarpet a) ≤ A * distIn[θ] x z := by
      apply @Metric.diam_le_of_forall_dist_le Carpet (gridCellInCarpet a) θ.toPseudoMetricSpace _
        (mul_nonneg hA.le hpos.le)
      intro y hy w hw
      calc
        distIn[θ] y w ≤ distIn[θ] y x + distIn[θ] x w :=
          @dist_triangle Carpet θ.toPseudoMetricSpace y x w
        _ ≤ (η 4 : ℝ) * distIn[θ] x z + (η 4 : ℝ) * distIn[θ] x z := by
          rw [@dist_comm Carpet θ.toPseudoMetricSpace y x]
          exact add_le_add (hcmp y hy) (hcmp w hw)
        _ = (2 * (η 4 : ℝ)) * distIn[θ] x z := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hpos.le
    refine ⟨hpos.trans_le hdist_le_diam, x, hx, fun y hy ↦ hball ?_⟩
    by_contra hb
    have hyfar : s / 3 ≤ dist x y := by
      change ¬ dist y x < s / 3 at hb
      simpa only [dist_comm y x] using (le_of_not_gt hb)
    have hxy : x ≠ y := by
      intro he
      rw [he, dist_self] at hyfar
      exact (div_pos hs (by norm_num)).not_ge hyfar
    have hfar := hratio x z y 6 hxy (by
      norm_num
      have hu := hupper x z hx hz
      linarith)
    change distIn[θ] y x < c * diamIn[θ] (gridCellInCarpet a) at hy
    rw [@dist_comm Carpet θ.toPseudoMetricSpace y x] at hy
    have hAB : c * A = 1 / B := by dsimp [c]; field_simp
    have hy' : distIn[θ] x y < distIn[θ] x z / B := calc
      _ < c * diamIn[θ] (gridCellInCarpet a) := hy
      _ ≤ c * (A * distIn[θ] x z) := mul_le_mul_of_nonneg_left hDiam hc.le
      _ = _ := by rw [← mul_assoc, hAB]; ring
    have hn : 0 ≤ distIn[θ] x y := @dist_nonneg Carpet θ.toPseudoMetricSpace x y
    have hηB : (η 6 : ℝ) ≤ B := le_max_right _ _
    have hcontr := hfar.trans (mul_le_mul_of_nonneg_right hηB hn)
    exact (not_lt_of_ge hcontr) (by simpa only [mul_comm] using (lt_div_iff₀ hB).mp hy')

/-- The diameter of a parent is controlled by the diameter of any retained
child, with a constant depending only on the distortion. -/
theorem exists_quasisymmetric_parent_diam_le_mul_child {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (n : ℕ) (a : Vertex n) (d : Vertex 1),
      diamIn[θ] (gridCellInCarpet a) ≤ B * diamIn[θ] (gridCellInCarpet (childVertex a d)) := by
  obtain ⟨η, _, hratio⟩ := hθ.exists_dist_le_mul
  let B : ℝ := 1 + 2 * (η 12 : ℝ)
  have hη : 0 ≤ (η 12 : ℝ) := (η 12).coe_nonneg
  have hB : 0 < B := by dsimp [B]; linarith
  refine ⟨B, hB, fun n a d ↦ ?_⟩
  let C := gridCellInCarpet (childVertex a d)
  obtain ⟨x, z, hx, hz, hsep, _⟩ := euclidean_cell_interior_ball (childVertex a d)
  have hsub : C ⊆ gridCellInCarpet a :=
    fun _ hy ↦ gridCell_child_subset a d hy
  have hxz : x ≠ z := by
    intro he
    have hs : 0 < ((3 : ℝ) ^ (n + 1))⁻¹ / 2 := by positivity
    rw [he, dist_self] at hsep
    exact hs.not_ge hsep
  have hsep' : ((3 : ℝ) ^ n)⁻¹ / 6 ≤ dist x z := by
    rw [pow_succ, mul_inv] at hsep
    convert hsep using 1
    ring
  have hcmp (y : Carpet) (hy : y ∈ gridCellInCarpet a) :
      distIn[θ] x y ≤ (η 12 : ℝ) * distIn[θ] x z := by
    apply hratio x y z 12 hxz
    norm_num
    have hu := dist_le_two_mul_gridSide
      (gridCell_subset_gridSquare a (hsub hx)) (gridCell_subset_gridSquare a hy)
    change dist x y ≤ 2 * ((3 : ℝ) ^ n)⁻¹ at hu
    linarith only [hu, hsep']
  have hC := @IsQuasisymmetricIdentity.isCompact Carpet dCarpet θ hθ C
    (isCompact_gridCellInCarpet (childVertex a d))
  have hbdd := @IsCompact.isBounded Carpet θ.toPseudoMetricSpace _ hC
  have hDist := @Metric.dist_le_diam_of_mem Carpet _ x z θ.toPseudoMetricSpace hbdd hx hz
  apply @Metric.diam_le_of_forall_dist_le Carpet (gridCellInCarpet a) θ.toPseudoMetricSpace _
    (mul_nonneg hB.le (@Metric.diam_nonneg Carpet _ θ.toPseudoMetricSpace))
  intro y hy w hw
  calc
    distIn[θ] y w ≤ distIn[θ] y x + distIn[θ] x w :=
      @dist_triangle Carpet θ.toPseudoMetricSpace y x w
    _ ≤ (η 12 : ℝ) * distIn[θ] x z + (η 12 : ℝ) * distIn[θ] x z := by
      rw [@dist_comm Carpet θ.toPseudoMetricSpace y x]
      exact add_le_add (hcmp y hy) (hcmp w hw)
    _ = (2 * (η 12 : ℝ)) * distIn[θ] x z := by ring
    _ ≤ (2 * (η 12 : ℝ)) * diamIn[θ] C :=
      mul_le_mul_of_nonneg_left hDist (mul_nonneg zero_le_two hη)
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [B]; linarith)
      (@Metric.diam_nonneg Carpet _ θ.toPseudoMetricSpace)

/-- At sufficiently large additional depth, the diameter of a cell
contained in a coarser cell is arbitrarily small relative to the coarse
diameter. The additional depth is independent of the two cells. -/
theorem exists_quasisymmetric_gridCell_diam_shrink {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℕ, ∀ {m n : ℕ} (a : Vertex m) (b : Vertex n), m + k ≤ n →
      gridCellInCarpet b ⊆ gridCellInCarpet a →
      diamIn[θ] (gridCellInCarpet b) ≤ ε * diamIn[θ] (gridCellInCarpet a) := by
  obtain ⟨η, hmono, hratio⟩ := hθ.exists_dist_le_mul
  have hη0 : η 0 = 0 := by
    obtain ⟨t, ht⟩ := η.surjective 0
    exact le_antisymm ((hmono.monotone (show 0 ≤ t from zero_le)).trans_eq ht) zero_le
  let t (i : ℕ) : ℝ≥0 := 8 * ((3 : ℝ≥0)⁻¹) ^ i
  have ht : Tendsto t atTop (𝓝 (0 : ℝ≥0)) := by
    apply NNReal.tendsto_coe.mp
    have ht₀ := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 3⁻¹) (by norm_num : (3 : ℝ)⁻¹ < 1)
    simpa only [t, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat,
      NNReal.coe_zero, mul_zero] using ht₀.const_mul 8
  have hs := (η.continuous.tendsto 0).comp ht
  rw [hη0] at hs
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    ((NNReal.tendsto_coe.mpr hs).eventually_le_const (by simpa using hε))
  refine ⟨k, fun {m n} a b hn hsub ↦ ?_⟩
  obtain ⟨u, v, hu, hv, hsep, _⟩ := euclidean_cell_interior_ball a
  have hC := @IsQuasisymmetricIdentity.isCompact Carpet dCarpet θ hθ
    (gridCellInCarpet a) (isCompact_gridCellInCarpet a)
  have hbdd := @IsCompact.isBounded Carpet θ.toPseudoMetricSpace _ hC
  have hPow : ((3 : ℝ) ^ n)⁻¹ ≤ ((3 : ℝ) ^ m)⁻¹ * ((3 : ℝ)⁻¹) ^ k := by
    calc
      ((3 : ℝ) ^ n)⁻¹ ≤ ((3 : ℝ) ^ (m + k))⁻¹ :=
        inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hn)
      _ = _ := by rw [pow_add, mul_inv, inv_pow]
  apply @Metric.diam_le_of_forall_dist_le Carpet (gridCellInCarpet b) θ.toPseudoMetricSpace _
    (mul_nonneg hε.le (@Metric.diam_nonneg Carpet _ θ.toPseudoMetricSpace))
  intro x hx y hy
  have hfar : ∃ z ∈ gridCellInCarpet a, ((3 : ℝ) ^ m)⁻¹ / 4 ≤ dist x z := by
    by_cases h : ((3 : ℝ) ^ m)⁻¹ / 4 ≤ dist x u
    · exact ⟨u, hu, h⟩
    · refine ⟨v, hv, ?_⟩
      have htri := dist_triangle u x v
      rw [dist_comm u x] at htri
      linarith only [htri, hsep, lt_of_not_ge h]
  obtain ⟨z, hz, hfar⟩ := hfar
  have hxz : x ≠ z := by
    intro he
    rw [he, dist_self] at hfar
    exact (by positivity : 0 < ((3 : ℝ) ^ m)⁻¹ / 4).not_ge hfar
  have hdist : dist x y ≤ (t k : ℝ) * dist x z := calc
    _ ≤ 2 * ((3 : ℝ) ^ n)⁻¹ :=
      dist_le_two_mul_gridSide (gridCell_subset_gridSquare b hx) (gridCell_subset_gridSquare b hy)
    _ ≤ 2 * (((3 : ℝ) ^ m)⁻¹ * ((3 : ℝ)⁻¹) ^ k) :=
      mul_le_mul_of_nonneg_left hPow zero_le_two
    _ = (t k : ℝ) * (((3 : ℝ) ^ m)⁻¹ / 4) := by
      simp only [t, NNReal.coe_mul, NNReal.coe_pow, NNReal.coe_inv, NNReal.coe_ofNat]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hfar (t k).coe_nonneg
  have hθDist := @Metric.dist_le_diam_of_mem Carpet _ x z θ.toPseudoMetricSpace hbdd (hsub hx) hz
  have hη : (η (t k) : ℝ) ≤ ε := hk k le_rfl
  exact (hratio x y z (t k) hxz hdist).trans
    ((mul_le_mul_of_nonneg_left hθDist (η (t k)).coe_nonneg).trans
      (mul_le_mul_of_nonneg_right hη (@Metric.diam_nonneg Carpet _ θ.toPseudoMetricSpace)))

theorem exists_uniform_gridCell_diam_lt {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (δ : ℝ) (hδ : 0 < δ) :
    ∃ k : ℕ, ∀ n : ℕ, k ≤ n → ∀ a : Vertex n, diamIn[θ] (gridCellInCarpet a) < δ := by
  let D : ℝ := diamIn[θ] (univ : Set Carpet)
  have hD : 0 ≤ D := @Metric.diam_nonneg Carpet _ θ.toPseudoMetricSpace
  have hD₁ : 0 < D + 1 := by linarith
  obtain ⟨k, hshrink⟩ := exists_quasisymmetric_gridCell_diam_shrink hθ (δ / (D + 1))
    (div_pos hδ hD₁)
  have hzero : gridCellInCarpet (cornerVertex 0) = univ := by
    ext x
    simp [gridCellInCarpet, gridCell, gridMap_depth_zero]
  refine ⟨k, fun n hn a ↦ ?_⟩
  have hsub : gridCellInCarpet a ⊆ gridCellInCarpet (cornerVertex 0) :=
    hzero.symm ▸ subset_univ _
  have h := hshrink (cornerVertex 0) a (by simpa only [zero_add] using hn) hsub
  rw [hzero] at h
  apply h.trans_lt
  change (δ / (D + 1)) * D < δ
  rw [div_mul_eq_mul_div]
  exact (div_lt_iff₀ hD₁).mpr (by linarith only [hδ, mul_add δ D 1, mul_one δ])

end AttainmentCarpet
