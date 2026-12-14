module

public import AttainmentCarpet.BankDistance
public import AttainmentCarpet.PeripheralDistance
import Mathlib.Topology.MetricSpace.Thickening

/-!
# A quantitative bank estimate in the equilibrium chart

The compact model cell stays in the area-control region. Above an
interior part of a peripheral slit, the stream height is comparable
to the gauge distance from the peripheral circle to the power p−1.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "infDistIn[" θ "]" => @Metric.infDist Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]

theorem exists_peripheral_bank_distance_bounds {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {p c L D : ℝ}
    (hp : 1 < p) (hc : 0 < c) (hL : 0 ≤ L) (hD : 0 ≤ D)
    {k : ℕ} (A : Vertex k) (U : Set Carpet) (hU : IsOpen U) (hAU : gridCellInCarpet A ⊆ U)
    (F : Carpet → ℝ × ℝ) (hF : ContinuousOn F U)
    (hHolder : ∀ x ∈ U, ∀ y ∈ U, |(F y).1-(F x).1| ≤ L*distIn[θ] y x ∧
      |(F y).2-(F x).2| ≤ D*distIn[θ] y x^(p-1))
    (hΩ : IsOpen (F '' gridCellInterior A))
    (hfib : ∀ x ∈ gridCellInterior A, ∀ y ∈ gridCellInCarpet A, F y = F x →
      y ∈ gridCellInterior A ∧ SamePeripheralClass x y)
    {a b s : ℝ} (hab : a ≤ b)
    (hSper : ∀ z ∈ (MissingBlock.center A.val).perimeter, (F z).2 = s)
    (hslit : Icc a b ×ˢ ({s} : Set ℝ) ⊆ F '' (MissingBlock.center A.val).perimeter) :
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    ∀ (μ : Measure Carpet),
    (∀ x r, 0 < r → r ≤ 1 → ENNReal.ofReal (c*r^p) ≤ μ (ballIn[θ] x r)) →
    (∀ (E : Set Carpet), IsCompact E → E ⊆ U → ∀ u v l h : ℝ,
      (∀ x ∈ E, F x ∈ Icc u v ×ˢ Icc l h) → μ E ≤ volume (Icc u v ×ˢ Icc l h)) →
    ∃ B > (0:ℝ), ∃ δ > (0:ℝ), ∀ x ∈ gridCellInCarpet A,
      (F x).1 ∈ Icc a b → |(F x).2-s| ≤ δ →
      infDistIn[θ] x (MissingBlock.center A.val).perimeter ≤ B*|(F x).2-s|^(p-1)⁻¹ ∧
      |(F x).2-s| ≤ D*(infDistIn[θ] x (MissingBlock.center A.val).perimeter)^(p-1) := by
  let : MeasurableSpace Carpet := borelIn[dCarpet]
  intro μ hreg harea
  let K := gridCellInCarpet A
  let O := gridCellInterior A
  let P := (MissingBlock.center A.val).perimeter
  have hPO : P ⊆ O := MissingBlock.center_perimeter_subset_parent_interior A
  have hPK : P ⊆ K := hPO.trans (gridCellInterior_subset A)
  have hPN : P.Nonempty := by
    obtain ⟨x,hx,_⟩ := hslit (show (a,s) ∈ Icc a b ×ˢ ({s} : Set ℝ) from ⟨⟨le_rfl,hab⟩,rfl⟩)
    exact ⟨x,hx⟩
  have hBorel : @BorelSpace Carpet topIn[θ] (borelIn[dCarpet]) :=
    @BorelSpace.mk Carpet topIn[θ] (borelIn[dCarpet])
      (congrArg (fun t ↦ @borel Carpet t) hθ.topology_eq.symm)
  have hCompact : @CompactSpace Carpet topIn[θ] := (@isCompact_univ_iff Carpet topIn[θ]).mp (by
    rw [hθ.topology_eq]
    exact @isCompact_univ Carpet topIn[dCarpet] (isCompact_iff_compactSpace.mp isCompact_carpet))
  have hKθ : @IsCompact Carpet topIn[θ] K := hθ.isCompact (isCompact_gridCellInCarpet A)
  have hUθ : @IsOpen Carpet topIn[θ] U := by rw [hθ.topology_eq]; exact hU
  have hPθ : @IsCompact Carpet topIn[θ] P := by
    let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
    exact hθ.isCompact (MissingBlock.isClosed_perimeter _).isCompact
  obtain ⟨R,hR,hRU⟩ := @IsCompact.exists_cthickening_subset_open Carpet pMetric[θ].toPseudoEMetricSpace
    K U hKθ hUθ hAU
  obtain ⟨C,hC,hlink⟩ := exists_peripheral_infDist_ratio hθ A hPN
  have harea' (E : Set Carpet) (hE : @IsCompact Carpet topIn[θ] E) (hEU : E ⊆ U) (u v l h : ℝ)
      (hF' : ∀ x ∈ E, F x ∈ Icc u v ×ˢ Icc l h) : μ E ≤ volume (Icc u v ×ˢ Icc l h) := by
    apply harea E _ hEU u v l h hF'
    rwa [hθ.topology_eq] at hE
  obtain ⟨B,hB,hbank⟩ := @bank_distance_le_of_vertical_preimages Carpet θ hCompact _ hBorel
    p c 1 L D C hp hc hL hD hC μ hreg (Prod.fst ∘ F) (Prod.snd ∘ F) U
    (fun x hx y hy ↦ (hHolder x hx y hy).1) (fun x hx y hy ↦ (hHolder x hx y hy).2) harea' P
  obtain ⟨t,ht,htO⟩ := (isCompact_Icc.prod isCompact_singleton).exists_cthickening_subset_open hΩ
    (hslit.trans (image_mono hPO))
  let ρ := min R 1
  let δ := min t (ρ^(p-1))
  have hρ : 0 < ρ := lt_min hR zero_lt_one
  have hδ : 0 < δ := lt_min ht (Real.rpow_pos_of_pos hρ _)
  refine ⟨B,hB,δ,hδ,?_⟩
  intro x hx hxI hxs
  have hupper : |(F x).2-s| ≤ D*(infDistIn[θ] x P)^(p-1) := by
    obtain ⟨z,hz,hzD⟩ := @IsCompact.exists_infDist_eq_dist Carpet pMetric[θ] P hPθ hPN x
    rw [hzD,← hSper z hz]
    exact (hHolder z (hAU (hPK hz)) x (hAU hx)).2
  refine ⟨?_,hupper⟩
  let u := (F x).1
  let v := (F x).2
  let Q : Set (ℝ × ℝ) := {u} ×ˢ Icc (min s v) (max s v)
  have hQ : Q ⊆ F '' O := by
    rintro ⟨w,z⟩ ⟨rfl,hz⟩
    apply htO
    apply Metric.mem_cthickening_of_dist_le (u,z) (u,s)
    · exact ⟨hxI,rfl⟩
    rw [Prod.dist_eq,dist_self,Real.dist_eq,max_eq_right (abs_nonneg _)]
    refine le_trans (b := |v-s|) ?_ (hxs.trans (min_le_left _ _))
    rcases le_total s v with h | h
    · rw [min_eq_left h,max_eq_right h] at hz
      rw [abs_of_nonneg (sub_nonneg.mpr hz.1),abs_of_nonneg (sub_nonneg.mpr h)]
      exact sub_le_sub_right hz.2 _
    · rw [min_eq_right h,max_eq_left h] at hz
      rw [abs_of_nonpos (sub_nonpos.mpr hz.2),abs_of_nonpos (sub_nonpos.mpr h),neg_sub,neg_sub]
      exact sub_le_sub_left hz.1 _
  have hxQ : F x ∈ Q := ⟨rfl,min_le_right _ _,le_max_right _ _⟩
  obtain ⟨x',hx'O,hx'F⟩ := hQ hxQ
  have hxO := (hfib x' hx'O x hx hx'F.symm).1
  by_cases hv : v = s
  · obtain ⟨z,hz,hzF⟩ := hslit (show (u,s) ∈ Icc a b ×ˢ ({s} : Set ℝ) from ⟨hxI,rfl⟩)
    have hzx : F z = F x := hzF.trans (Prod.ext rfl hv.symm)
    rcases (hfib x hxO z (hPK hz) hzx).2 with rfl | ⟨l,w,hxw,hzw⟩
    · rw [@Metric.infDist_zero_of_mem Carpet pMetric[θ] P x hz]
      positivity
    · have ha' : (MissingBlock.center A.val).Valid := A.property
      have hw' : (MissingBlock.center w.val).Valid := w.property
      have hEq := MissingBlock.perimeter_eq_of_common_point ha' hw' hz hzw
      have hxP : x ∈ P := by dsimp only [P]; rwa [hEq]
      rw [@Metric.infDist_zero_of_mem Carpet pMetric[θ] P x hxP]
      positivity
  let r := |v-s|^(p-1)⁻¹
  have hr : 0 < r := Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hv)) _
  have hrp : r^(p-1) = |v-s| := by
    dsimp only [r]
    rw [← Real.rpow_mul (abs_nonneg _),inv_mul_cancel₀ (sub_pos.mpr hp).ne',Real.rpow_one]
  have hrρ : r ≤ ρ := by
    have h := Real.rpow_le_rpow (abs_nonneg (v-s)) (hxs.trans (min_le_right t (ρ^(p-1))))
      (inv_nonneg.mpr (sub_nonneg.mpr hp.le))
    rw [← Real.rpow_mul hρ.le,mul_inv_cancel₀ (sub_pos.mpr hp).ne',Real.rpow_one] at h
    exact h
  let E := K ∩ F ⁻¹' Q
  have hEK : E ⊆ K := inter_subset_left
  have hE : IsCompact E := (isCompact_gridCellInCarpet A).of_isClosed_subset
    ((hF.mono hAU).preimage_isClosed_of_isClosed (isCompact_gridCellInCarpet _).isClosed
      (isClosed_singleton.prod isClosed_Icc)) hEK
  have hEθ : @IsCompact Carpet topIn[θ] E := hθ.isCompact hE
  have hFE : @ContinuousOn Carpet _ topIn[θ] _ F E := by rw [hθ.topology_eq]; exact hF.mono (hEK.trans hAU)
  have hQeq : F '' E = Q := by
    apply Subset.antisymm
    · rintro _ ⟨y,hy,rfl⟩
      exact hy.2
    · intro z hz
      obtain ⟨y,hy,rfl⟩ := hQ hz
      exact ⟨y,⟨gridCellInterior_subset A hy,hz⟩,rfl⟩
  apply hbank r u (min s v) (max s v) hr (hrρ.trans (min_le_right _ _)) _ E hEθ hFE _ hQeq _ _ x ⟨hx,hxQ⟩
  · rw [hrp]
    rcases le_total s v with h | h
    · rw [max_eq_right h,min_eq_left h,abs_of_nonneg (sub_nonneg.mpr h)]
    · rw [max_eq_left h,min_eq_right h,abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
  · intro y hy z hz
    exact hRU (@Metric.mem_cthickening_of_dist_le Carpet pMetric[θ] z y R K hy.1
      (hz.trans (hrρ.trans (min_le_left _ _))))
  · intro y hy z hz hu hv
    have hyQ : F y ∈ Q := hy.2
    obtain ⟨y',hy'O,hy'F⟩ := hQ hyQ
    have hyO := (hfib y' hy'O y hy.1 hy'F.symm).1
    exact hlink y hyO z ((hfib y hyO z hz.1 (Prod.ext hu.symm hv.symm)).2)
  · obtain ⟨z,hz,hzF⟩ := hslit (show (u,s) ∈ Icc a b ×ˢ ({s} : Set ℝ) from ⟨hxI,rfl⟩)
    have hQz : F z ∈ Q := by rw [hzF]; exact ⟨rfl,min_le_left _ _,le_max_left _ _⟩
    exact ⟨z,⟨hPK hz,hQz⟩,hz⟩

end AttainmentCarpet
