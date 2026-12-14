module

public import AttainmentCarpet.NormalizedProfileChart
public import AttainmentCarpet.ModelBoundaryCoordinates
public import AttainmentCarpet.GridBallCounting

/-!
# Uniform bottom voltage increments

A normalized metric has diameter one. Quasisymmetry controls that
diameter by the distance between the bottom endpoints. The continuum
estimate controls this endpoint distance by the voltage increment.
-/

public section

open Set Filter Function
open scoped NNReal

namespace AttainmentCarpet

local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]

namespace NormalizedCarpetProfile

variable {p c C L M K : ℝ} {o : Carpet}
variable (R : NormalizedCarpetProfile p c C L M K o)

theorem bottom_distance_lower (η : ℝ≥0 → ℝ≥0)
    (hη : ∀ x y z (t : ℝ≥0), x ≠ z → dist x y ≤ t*dist x z →
      distIn[R.metric] x y ≤ η t*distIn[R.metric] x z) :
    (2*((η 2 : ℝ)+1))⁻¹ ≤
      distIn[R.metric] (modelBottom ⟨0,⟨le_rfl,zero_le_one⟩⟩) (modelBottom ⟨1,⟨zero_le_one,le_rfl⟩⟩) := by
  let a := modelBottom ⟨0,⟨le_rfl,zero_le_one⟩⟩
  let b := modelBottom ⟨1,⟨zero_le_one,le_rfl⟩⟩
  have he : dist a b = 1 := by
    change dist a.val b.val = 1
    rw [PiLp.dist_eq_of_L2,Fin.sum_univ_two]
    change Real.sqrt (dist (0:ℝ) 1^2+dist (0:ℝ) 0^2) = 1
    rw [Real.dist_eq,dist_self]
    norm_num
  have hab : a ≠ b := by intro h; rw [h,dist_self] at he; exact zero_ne_one he
  let B := (η 2 : ℝ)+1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (η 2).coe_nonneg zero_lt_one
  have hFar (x : Carpet) : distIn[R.metric] a x ≤ B*distIn[R.metric] a b := by
    have h₀ (x : Carpet) : x ∈ gridCellInCarpet (cornerVertex 0) :=
      gridCellInCarpet_corner_zero.symm ▸ mem_univ x
    have hh := dist_le_two_mul_gridSide_of_mem_cells (h₀ a) (h₀ x)
    have h := hη a x b 2 hab (by simpa only [he,pow_zero,inv_one,mul_one,NNReal.coe_ofNat] using hh)
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (@dist_nonneg Carpet pMetric[R.metric] _ _))
  apply (inv_le_iff_one_le_mul₀ (mul_pos zero_lt_two hB)).mpr
  change 1 ≤ distIn[R.metric] a b*(2*B)
  rw [← R.diameter]
  apply @Metric.diam_le_of_forall_dist_le Carpet univ pMetric[R.metric] _
    (by simpa only [mul_assoc,mul_comm (distIn[R.metric] a b)] using
      mul_nonneg (mul_nonneg zero_le_two hB.le) (@dist_nonneg Carpet pMetric[R.metric] a b))
  intro x _ y _
  have h := @dist_triangle Carpet pMetric[R.metric] x a y
  rw [@dist_comm Carpet pMetric[R.metric] x a] at h
  linarith only [h,hFar x,hFar y]

theorem bottom_voltage_increment_bounds (hK : 0 < K) (hL : 0 ≤ L)
    (hθ : IsQuasisymmetricIdentity euclideanCarpetMetric R.metric)
    (η : ℝ≥0 → ℝ≥0)
    (hη : ∀ x y z (t : ℝ≥0), x ≠ z → dist x y ≤ t*dist x z →
      distIn[R.metric] x y ≤ η t*distIn[R.metric] x z)
    (ι : ℝ) (hι : ι = 1 ∧ StrictMono (Prod.fst ∘ R.profile ∘ modelBottom) ∨
      ι = -1 ∧ StrictAnti (Prod.fst ∘ R.profile ∘ modelBottom)) :
    let a := modelBottom ⟨0,⟨le_rfl,zero_le_one⟩⟩
    let b := modelBottom ⟨1,⟨zero_le_one,le_rfl⟩⟩
    (2*((η 2 : ℝ)+1)*K)⁻¹ ≤ ι*((R.profile b).1-(R.profile a).1) ∧
      ι*((R.profile b).1-(R.profile a).1) ≤ L := by
  intro a b
  let f := Prod.fst ∘ R.profile ∘ modelBottom
  let B := (η 2 : ℝ)+1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (η 2).coe_nonneg zero_lt_one
  let o₀ : UnitInterval := ⟨0,⟨le_rfl,zero_le_one⟩⟩
  let o₁ : UnitInterval := ⟨1,⟨zero_le_one,le_rfl⟩⟩
  let E := range modelBottom
  have hE : IsCompact E := isCompact_range modelBottom_continuous
  have hEC : IsPreconnected E := by
    let : PreconnectedSpace UnitInterval := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    exact isPreconnected_range modelBottom_continuous
  have ha : a ∈ E := mem_range_self o₀
  have hb : b ∈ E := mem_range_self o₁
  have hI : Metric.diam ((Prod.fst ∘ R.profile) '' E) ≤ ι*(f o₁-f o₀) := by
    have hEnd (t : UnitInterval) : o₀ ≤ t ∧ t ≤ o₁ := t.property
    rcases hι with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · have hB : (Prod.fst ∘ R.profile) '' E ⊆ Icc (f o₀) (f o₁) := by
        rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
        exact ⟨h.monotone (hEnd t).1,h.monotone (hEnd t).2⟩
      exact (Metric.diam_mono hB isCompact_Icc.isBounded).trans_eq (by
        rw [Real.diam_Icc (h.monotone (hEnd o₁).1),one_mul])
    · have hB : (Prod.fst ∘ R.profile) '' E ⊆ Icc (f o₁) (f o₀) := by
        rintro _ ⟨_,⟨t,rfl⟩,rfl⟩
        exact ⟨h.antitone (hEnd t).2,h.antitone (hEnd t).1⟩
      exact (Metric.diam_mono hB isCompact_Icc.isBounded).trans_eq (by
        rw [Real.diam_Icc (h.antitone (hEnd o₁).1)]; ring)
  have hlo := R.bottom_distance_lower η hη
  have hdist : distIn[R.metric] a b ≤ diamIn[R.metric] E := by
    exact @Metric.dist_le_diam_of_mem Carpet E a b pMetric[R.metric]
      (@IsCompact.isBounded Carpet pMetric[R.metric] E (hθ.isCompact hE)) ha hb
  have hx : (2*B)⁻¹ ≤ K*(ι*(f o₁-f o₀)) :=
    hlo.trans (hdist.trans ((R.oscillation E hE hEC).trans (mul_le_mul_of_nonneg_left hI hK.le)))
  constructor
  · have h : (2*B)⁻¹/K ≤ ι*(f o₁-f o₀) := (div_le_iff₀ hK).mpr (by simpa only [mul_comm _ K] using hx)
    rw [div_eq_mul_inv,← mul_inv] at h
    exact h
  · have hbnd : distIn[R.metric] b a ≤ 1 := by
      let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
      rw [← R.diameter]
      exact @Metric.dist_le_diam_of_mem Carpet univ b a pMetric[R.metric]
        (@IsCompact.isBounded Carpet pMetric[R.metric] univ (hθ.isCompact isCompact_univ)) (mem_univ _) (mem_univ _)
    have h := (R.holder b a).1
    rcases hι with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · rw [one_mul]
      exact (le_abs_self _).trans (h.trans (mul_le_of_le_one_right hL hbnd))
    · rw [neg_one_mul]
      exact (neg_le_abs _).trans (h.trans (mul_le_of_le_one_right hL hbnd))

end NormalizedCarpetProfile

end AttainmentCarpet
