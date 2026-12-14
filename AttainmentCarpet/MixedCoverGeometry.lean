module

public import AttainmentCarpet.CarpetGridCuts
public import AttainmentCarpet.FixedControlCells
public import AttainmentCarpet.MetricWindows
public import AttainmentCarpet.CarpetConnected
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Geometry of enlarged cells along a crossing

Overlapping windows can be absorbed into an enlarged window of the
coarser cell. The sum of diameters of the selected cells bounds the
metric span of any fine crossing they cover.
-/

public section

open Set SimpleGraph MeasureTheory
open scoped ENNReal NNReal BigOperators

namespace AttainmentCarpet

local notation "dCarpet" => euclideanCarpetMetric
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])

theorem gridCell_subset_enlarged_of_window_meets {j k : ℕ} (a : Vertex k) (b : Vertex j)
    (hj : j ≤ k) (h : (GridWindow a 2 ∩ GridWindow b 2).Nonempty) :
    gridCellInCarpet a ⊆ GridWindow b 8 := by
  obtain ⟨z,hza,hzb⟩ := h
  intro x hx i
  have hd : dist x z ≤ 6/(3:ℝ)^k := by
    simpa only [show (2:ℝ)*(1+2) = 6 by norm_num] using
      euclidean_dist_le_of_gridWindow (gridCellInCarpet_subset_gridWindow a hx) hza
  have h₃ : (0:ℝ) < 3^k := by positivity
  have hle : (3:ℝ)^j ≤ 3^k := pow_le_pow_right₀ (by norm_num) hj
  have hdist : |x.val i-z.val i| ≤ 6/(3:ℝ)^k :=
    (PiLp.dist_apply_le x.val z.val i).trans hd
  have hf : (3:ℝ)^j*|x.val i-z.val i| ≤ 6 :=
    ((mul_le_mul_of_nonneg_right hle (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hdist h₃.le)).trans_eq (mul_div_cancel₀ _ h₃.ne')
  have htri := abs_add_le ((3:ℝ)^j*(x.val i-z.val i))
    ((3:ℝ)^j*z.val i-(gridIndex b i:ℝ))
  rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 3^j)] at htri
  change |(3:ℝ)^j*x.val i-(gridIndex b i:ℝ)| ≤ 8
  calc
    _ = |(3:ℝ)^j*(x.val i-z.val i)+((3:ℝ)^j*z.val i-(gridIndex b i:ℝ))| := by
      congr 1
      ring
    _ ≤ _ := htri
    _ ≤ 8 := by have hi := hzb i; linarith only [hf,hi]

theorem fixedControl_exists_window_anchor_distance {η : ℝ≥0 ≃ₜ ℝ≥0} (hη : StrictMono η)
    {θ : MetricSpace Carpet} (hθ : HasQuasisymmetryControl η θ)
    {k : ℕ} (u : Vertex k) :
    ∃ x ∈ gridCellInCarpet u, ∀ y ∈ GridWindow u 8,
      distIn[θ] x y ≤ (η 36 : ℝ)*carpetCellDiameter θ u := by
  obtain ⟨x,z,hx,hz,hsep,_⟩ := euclidean_cell_interior_ball u
  have hxz : x ≠ z := by
    intro he
    rw [he,dist_self] at hsep
    exact (by positivity : 0 < ((3:ℝ)^k)⁻¹/2).not_ge hsep
  have hb := @IsCompact.isBounded Carpet pMetric[θ] _
    ((hθ.quasisymmetric hη).isCompact (isCompact_gridCellInCarpet u))
  refine ⟨x,hx,fun y hy ↦ ?_⟩
  have h := euclidean_dist_le_of_gridWindow (gridCellInCarpet_subset_gridWindow u hx) hy
  have he : dist x y ≤ (36:ℝ≥0)*dist x z := by
    change dist x y ≤ 36*dist x z
    rw [div_eq_mul_inv] at h
    linarith only [h,hsep]
  exact (hθ.dist_le_mul hη x y z 36 hxz he).trans (mul_le_mul_of_nonneg_left
    (@Metric.dist_le_diam_of_mem Carpet _ _ _ pMetric[θ] hb hx hz) (η 36).coe_nonneg)

/-- Union of the retained cells traversed by a walk. -/
@[expose] noncomputable def WalkCarpetChain {n : ℕ} :
    ∀ {u v : Vertex n}, (sideGraph n).Walk u v → Set Carpet
  | u, _, .nil => gridCellInCarpet u
  | u, _, .cons _ w => gridCellInCarpet u ∪ WalkCarpetChain w

theorem gridCell_subset_walkCarpetChain {n : ℕ} {u v : Vertex n}
    (w : (sideGraph n).Walk u v) {a : Vertex n} (ha : a ∈ w.support) :
    gridCellInCarpet a ⊆ WalkCarpetChain w := by
  induction w with
  | nil =>
    obtain rfl := Walk.mem_support_nil_iff.mp ha
    exact Subset.rfl
  | cons _ w ih =>
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact subset_union_left
    · exact (ih ha').trans subset_union_right

theorem mem_walkCarpetChain_exists_cell {n : ℕ} {u v : Vertex n}
    (w : (sideGraph n).Walk u v) {x : Carpet} (hx : x ∈ WalkCarpetChain w) :
    ∃ a ∈ w.support, x ∈ gridCellInCarpet a := by
  induction w with
  | nil => exact ⟨_,List.mem_cons_self,hx⟩
  | cons _ _ ih =>
    rcases hx with hx | hx
    · exact ⟨_,List.mem_cons_self,hx⟩
    · obtain ⟨a,ha,ha'⟩ := ih hx
      exact ⟨a,List.mem_cons_of_mem _ ha,ha'⟩

theorem isPreconnected_walkCarpetChain {n : ℕ} {u v : Vertex n}
    (w : (sideGraph n).Walk u v) :
    IsPreconnected (WalkCarpetChain w) := by
  induction w with
  | nil => exact isPreconnected_gridCellInCarpet _
  | @cons a b c hab w ih =>
    have hAdj : (sideGraph n).Adj a b := hab
    obtain ⟨z,hz,_⟩ := (sideGraph_adj_iff_two_common_points hAdj.ne).mp hAdj
    have hzK := hz.1
    rw [gridCell_eq_carpet_inter_gridSquare] at hzK
    refine IsPreconnected.union' ?_ (isPreconnected_gridCellInCarpet a) ih
    exact ⟨⟨z,hzK.1⟩,hz.1,gridCell_subset_walkCarpetChain w w.start_mem_support hz.2⟩

theorem exists_fixedControl_crossing_cover_cost (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : StrictMono η) :
    ∃ c > (0:ℝ), ∀ θ : MetricSpace Carpet, HasQuasisymmetryControl η θ →
      @Metric.diam Carpet pMetric[θ] (univ : Set Carpet) = 1 →
      ∀ {n : ℕ} {u v : Vertex n}, u.val.1.val = 0 → v.val.1.val+1 = 3^n →
        ∀ w : (sideGraph n).Walk u v, ∀ T : Finset CarpetGridNode,
          (∀ b ∈ w.support, ∃ a ∈ T, gridCellInCarpet b ⊆ GridWindow a.2 8) →
          c ≤ ∑ a ∈ T, carpetCellDiameter θ a.2 := by
  classical
  obtain ⟨ε,hε,hsep⟩ := fixedControl_exists_dist_lower η hη (δ := 1) zero_lt_one
  let A := (η 36 : ℝ)+1
  have hA : 0 < A := add_pos_of_nonneg_of_pos (η 36).coe_nonneg zero_lt_one
  refine ⟨ε/(2*A),div_pos hε (mul_pos zero_lt_two hA),fun θ hθ hd n u v hu hv w T hcov ↦ ?_⟩
  obtain ⟨x,hx,hx₀⟩ := (gridCell_meets_left_iff u).mpr hu
  obtain ⟨y,hy,hy₀⟩ := (gridCell_meets_right_iff v).mpr hv
  have hxK := hx
  have hyK := hy
  rw [gridCell_eq_carpet_inter_gridSquare] at hxK hyK
  let x₀ : Carpet := ⟨x,hxK.1⟩
  let y₀ : Carpet := ⟨y,hyK.1⟩
  let E := WalkCarpetChain w
  have hxE : x₀ ∈ E := gridCell_subset_walkCarpetChain w w.start_mem_support hx
  have hyE : y₀ ∈ E := gridCell_subset_walkCarpetChain w w.end_mem_support hy
  have he : 1 ≤ dist x₀ y₀ := by
    have h := PiLp.dist_apply_le x y 0
    rw [Real.dist_eq,hx₀,hy₀] at h
    norm_num at h
    exact h
  let f (z : Carpet) := distIn[θ] z x₀
  have hfθ : @Continuous Carpet ℝ topIn[θ] _ f := by
    exact @Continuous.dist Carpet Carpet pMetric[θ] topIn[θ] id (fun _ ↦ x₀)
      (@continuous_id Carpet topIn[θ]) (@continuous_const Carpet Carpet topIn[θ] topIn[θ] x₀)
  have hf : Continuous f :=
    @Continuous.comp Carpet Carpet ℝ _ topIn[θ] _ id f hfθ hθ.1
  have hI : Icc (0:ℝ) ε ⊆ f '' E := by
    have hpre := (isPreconnected_walkCarpetChain w).image f hf.continuousOn
    have hl : (0:ℝ) ∈ f '' E := ⟨x₀,hxE,@dist_self Carpet pMetric[θ] _⟩
    have hr : f y₀ ∈ f '' E := mem_image_of_mem f hyE
    have hh : ε ≤ f y₀ := (hsep θ hθ hd x₀ y₀ he).trans_eq (@dist_comm Carpet pMetric[θ] _ _)
    exact (Icc_subset_Icc le_rfl hh).trans (hpre.ordConnected.out hl hr)
  have hchoose (a : CarpetGridNode) := fixedControl_exists_window_anchor_distance hη hθ a.2
  choose xA hxA hdist using hchoose
  let I (a : CarpetGridNode) := Icc (f (xA a) - A*carpetCellDiameter θ a.2)
    (f (xA a) + A*carpetCellDiameter θ a.2)
  have hmain : f '' E ⊆ ⋃ a ∈ T, I a := by
    rintro z ⟨x,hx,rfl⟩
    obtain ⟨b,hb,hxb⟩ := mem_walkCarpetChain_exists_cell w hx
    obtain ⟨a,ha,hA'⟩ := hcov b hb
    have h := (@abs_dist_sub_le Carpet pMetric[θ] x (xA a) x₀).trans
      ((@dist_comm Carpet pMetric[θ] _ _).trans_le (hdist a x (hA' hxb)))
    have hh : |f x-f (xA a)| ≤ A*carpetCellDiameter θ a.2 := h.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (@Metric.diam_nonneg Carpet _ pMetric[θ]))
    exact mem_iUnion.mpr ⟨a,mem_iUnion.mpr ⟨ha,
      ⟨by linarith only [(abs_le.mp hh).1], by linarith only [(abs_le.mp hh).2]⟩⟩⟩
  have hvol := (measure_mono (μ := volume) (hI.trans hmain)).trans (measure_biUnion_finset_le T I)
  rw [Real.volume_Icc,sub_zero] at hvol
  have hIvol (a : CarpetGridNode) :
      volume (I a) = ENNReal.ofReal (2*A*carpetCellDiameter θ a.2) := by
    dsimp only [I]
    rw [Real.volume_Icc]
    congr 1
    ring
  simp_rw [hIvol] at hvol
  have hnon (a : CarpetGridNode) : 0 ≤ 2*A*carpetCellDiameter θ a.2 :=
    mul_nonneg (mul_nonneg zero_le_two hA.le) (@Metric.diam_nonneg Carpet _ pMetric[θ])
  rw [← ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ hnon a), ← Finset.mul_sum] at hvol
  have hn : 0 ≤ 2*A*∑ a ∈ T, carpetCellDiameter θ a.2 :=
    mul_nonneg (mul_nonneg zero_le_two hA.le) (Finset.sum_nonneg fun _ _ ↦
      @Metric.diam_nonneg Carpet _ pMetric[θ])
  have hh : ε ≤ 2*A*∑ a ∈ T, carpetCellDiameter θ a.2 := (ENNReal.ofReal_le_ofReal_iff hn).mp hvol
  exact (div_le_iff₀ (mul_pos zero_lt_two hA)).mpr (by simpa only [mul_comm (2*A)] using hh)

end AttainmentCarpet
