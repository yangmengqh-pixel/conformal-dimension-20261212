module

public import AttainmentCarpet.NormalizedProfileLimits
public import AttainmentCarpet.NormalizedRegularity
public import Mathlib.Topology.MetricSpace.Dilation

/-!
# Restriction and normalization on a retained cell

The metric, voltage, stream and measure use powers of the same
positive cell diameter. The area and continuum oscillation estimates
are invariant under these changes of scale.
-/

public section

noncomputable section

open Set Filter MeasureTheory Function
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]

local instance profileRestrictionMeasurableSpace : MeasurableSpace Carpet := borelIn[dCarpet]
local instance profileRestrictionBorelSpace : BorelSpace Carpet := euclideanCarpet_borelSpace

@[expose] def normalizedProfileOnCell {n : ℕ} (a : Vertex n) (p t : ℝ)
    (F : Carpet → ℝ × ℝ) (o x : Carpet) : ℝ × ℝ :=
  let Z := F (gridMapOnCarpet a o)
  let Y := F (gridMapOnCarpet a x)
  ((Y.1-Z.1)/t,(Y.2-Z.2)/t^(p-1))

theorem normalizedProfileOnCell_continuous {n : ℕ} (a : Vertex n) (p t : ℝ)
    (F : Carpet → ℝ × ℝ) (hF : ContinuousOn F (gridCellInCarpet a)) (o : Carpet) :
    Continuous (normalizedProfileOnCell a p t F o) := by
  have h := hF.comp_continuous (continuous_gridMapOnCarpet a)
    (fun x ↦ range_gridMapOnCarpet a ▸ mem_range_self x)
  exact ((h.fst.sub continuous_const).div_const _).prodMk ((h.snd.sub continuous_const).div_const _)

theorem normalizedProfileOnCell_holder {θ : MetricSpace Carpet} {n : ℕ} (a : Vertex n)
    (hD : 0 < diamIn[θ] (gridCellInCarpet a)) (p L M : ℝ) (F : Carpet → ℝ × ℝ)
    (hF : ∀ x ∈ gridCellInCarpet a, ∀ y ∈ gridCellInCarpet a,
      |(F x).1-(F y).1| ≤ L*distIn[θ] x y ∧
      |(F x).2-(F y).2| ≤ M*distIn[θ] x y^(p-1)) (o x y : Carpet) :
    let Ψ := normalizedProfileOnCell a p (diamIn[θ] (gridCellInCarpet a)) F o
    let D := normalizedGridMetric θ a hD
    |(Ψ x).1-(Ψ y).1| ≤ L*distIn[D] x y ∧ |(Ψ x).2-(Ψ y).2| ≤ M*distIn[D] x y^(p-1) := by
  dsimp only [normalizedProfileOnCell]
  have hw (z : Carpet) : gridMapOnCarpet a z ∈ gridCellInCarpet a :=
    range_gridMapOnCarpet a ▸ mem_range_self z
  have h := hF _ (hw x) _ (hw y)
  rw [dist_normalizedGridMetric]
  constructor
  · rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hD,← mul_div_assoc]
    exact div_le_div_of_nonneg_right h.1 hD.le
  · rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos (Real.rpow_pos_of_pos hD _),
      Real.div_rpow (@dist_nonneg Carpet pMetric[θ] _ _) hD.le,← mul_div_assoc]
    exact div_le_div_of_nonneg_right h.2 (Real.rpow_nonneg hD.le _)

theorem normalizedProfileOnCell_area {θ : MetricSpace Carpet} (hθ : IsQuasisymmetricIdentity dCarpet θ)
    {n : ℕ} (a : Vertex n) (hD : 0 < diamIn[θ] (gridCellInCarpet a)) (p : ℝ)
    (μ : @Measure Carpet borelIn[θ]) (F : Carpet → ℝ × ℝ) (o : Carpet)
    (harea : ∀ E : Set Carpet, IsCompact E → E ⊆ gridCellInCarpet a → ∀ u v l h : ℝ,
      (∀ x ∈ E, F x ∈ Icc u v ×ˢ Icc l h) → μ E ≤ volume (Icc u v ×ˢ Icc l h)) :
    let Ψ := normalizedProfileOnCell a p (diamIn[θ] (gridCellInCarpet a)) F o
    ∀ E : Set Carpet, IsCompact E → ∀ u v l h : ℝ,
      (∀ x ∈ E, Ψ x ∈ Icc u v ×ˢ Icc l h) →
      normalizedGridMeasure μ p a E ≤ volume (Icc u v ×ˢ Icc l h) := by
  let D := diamIn[θ] (gridCellInCarpet a)
  let b := D^(p-1)
  have hb : 0 < b := Real.rpow_pos_of_pos hD _
  let z := F (gridMapOnCarpet a o)
  intro Ψ E hE u v l h hΨ
  rcases E.eq_empty_or_nonempty with rfl | ⟨x,hx⟩
  · rw [measure_empty]
    exact zero_le
  have hΨx := hΨ x hx
  have huv := hΨx.1.1.trans hΨx.1.2
  have hlh := hΨx.2.1.trans hΨx.2.2
  let E' := gridMapOnCarpet a '' E
  let u' := D*u+z.1
  let v' := D*v+z.1
  let l' := b*l+z.2
  let h' := b*h+z.2
  have hE'a : E' ⊆ gridCellInCarpet a := by
    rw [← range_gridMapOnCarpet]
    exact image_subset_range _ _
  have hE' := hE.image (continuous_gridMapOnCarpet a)
  have hbox (y : Carpet) (hy : y ∈ E') : F y ∈ Icc u' v' ×ˢ Icc l' h' := by
    obtain ⟨w,hw,rfl⟩ := hy
    have hh := hΨ w hw
    exact ⟨⟨by linarith only [(le_div_iff₀ hD).mp hh.1.1],by linarith only [(div_le_iff₀ hD).mp hh.1.2]⟩,
      ⟨by linarith only [(le_div_iff₀ hb).mp hh.2.1],by linarith only [(div_le_iff₀ hb).mp hh.2.2]⟩⟩
  rw [normalizedGridMeasure_apply hθ]
  have hDp : 0 < ENNReal.ofReal (D^p) := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hD _)
  apply (ENNReal.div_le_iff hDp.ne' ENNReal.ofReal_ne_top).mpr
  apply (harea E' hE' hE'a u' v' l' h' hbox).trans_eq
  have hu' : v'-u' = D*(v-u) := by dsimp [u',v']; ring
  have hl' : h'-l' = b*(h-l) := by dsimp [l',h']; ring
  have heb : D*b = D^p := by
    dsimp [b]
    calc
      _ = D^(1:ℝ)*D^(p-1) := by rw [Real.rpow_one]
      _ = D^p := by rw [← Real.rpow_add hD,show (1:ℝ)+(p-1) = p by ring]
  change ((volume : Measure ℝ).prod volume) _ = ((volume : Measure ℝ).prod volume) _ * ENNReal.ofReal (D^p)
  rw [Measure.prod_prod,Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,Real.volume_Icc,Real.volume_Icc,hu',hl',
    ← ENNReal.ofReal_mul (mul_nonneg hD.le (sub_nonneg.mpr huv)),
    ← ENNReal.ofReal_mul (sub_nonneg.mpr huv),← ENNReal.ofReal_mul
      (mul_nonneg (sub_nonneg.mpr huv) (sub_nonneg.mpr hlh))]
  congr 1
  rw [← heb]
  ring

private theorem diam_scaled_image {X Y : Type*} [MetricSpace X] [MetricSpace Y] [Nontrivial X]
    (f : X → Y) {k : ℝ} (hk : 0 < k) (h : ∀ x y, dist (f x) (f y) = k*dist x y) (E : Set X) :
    Metric.diam (f '' E) = k*Metric.diam E := by
  let r : ℝ≥0 := ⟨k,hk.le⟩
  have hr : r ≠ 0 := NNReal.coe_ne_zero.mp hk.ne'
  let g := Dilation.mkOfDistEq f ⟨r,hr,h⟩
  obtain ⟨x,y,hxy⟩ := exists_pair_ne X
  have hratio : r = Dilation.ratio g := Dilation.ratio_unique_of_dist_ne_zero (dist_ne_zero.mpr hxy)
    (show dist (g x) (g y) = r*dist x y from h _ _)
  have hg := Dilation.diam_image (α := X) (β := Y) g E
  rw [← hratio] at hg
  exact hg

theorem normalizedProfileOnCell_oscillation {θ : MetricSpace Carpet}
    {n : ℕ} (a : Vertex n) (hD : 0 < diamIn[θ] (gridCellInCarpet a)) (p K : ℝ)
    (F : Carpet → ℝ × ℝ) (o : Carpet)
    (hosc : ∀ E : Set Carpet, E ⊆ gridCellInCarpet a → IsCompact E → IsPreconnected E →
      diamIn[θ] E ≤ K*Metric.diam ((Prod.fst ∘ F) '' E)) :
    let d := normalizedGridMetric θ a hD
    let Ψ := normalizedProfileOnCell a p (diamIn[θ] (gridCellInCarpet a)) F o
    ∀ E : Set Carpet, IsCompact E → IsPreconnected E →
      diamIn[d] E ≤ K*Metric.diam ((Prod.fst ∘ Ψ) '' E) := by
  intro d Ψ E hE hEC
  let D := diamIn[θ] (gridCellInCarpet a)
  let f := gridMapOnCarpet a
  let c := (F (f o)).1
  let affine (s : ℝ) := (s-c)/D
  have h_affine (u v : ℝ) : dist (affine u) (affine v) = D⁻¹*dist u v := by
    rw [Real.dist_eq,Real.dist_eq]
    change |(u-c)/D-(v-c)/D| = _
    rw [← sub_div,sub_sub_sub_cancel_right,abs_div,abs_of_pos hD,div_eq_inv_mul]
  have h_nontrivial : Nontrivial Carpet := by
    obtain ⟨x,y,_,_,hxy,_⟩ := euclidean_cell_interior_ball (cornerVertex 0)
    refine ⟨x,y,fun h ↦ ?_⟩
    rw [h,dist_self] at hxy
    norm_num at hxy
  have h_geom (x y : Carpet) : distIn[θ] (f x) (f y) = D*distIn[d] x y := by
    rw [dist_normalizedGridMetric,mul_comm D,div_mul_cancel₀ _ hD.ne']
  have hDiam := @diam_scaled_image Carpet Carpet d θ h_nontrivial f D hD h_geom E
  have hVol := diam_scaled_image affine (inv_pos.mpr hD) h_affine ((Prod.fst ∘ F) '' (f '' E))
  have hΨimg : (Prod.fst ∘ Ψ) '' E = affine '' ((Prod.fst ∘ F) '' (f '' E)) := by
    rw [image_image,image_image]
    rfl
  rw [hΨimg,hVol]
  have hfE : f '' E ⊆ gridCellInCarpet a := by
    rw [← range_gridMapOnCarpet]
    exact image_subset_range _ _
  have hc := continuous_gridMapOnCarpet a
  have hh := hosc (f '' E) hfE (hE.image hc) (hEC.image f hc.continuousOn)
  change diamIn[θ] (f '' E) ≤ _ at hh
  rw [hDiam] at hh
  apply (mul_le_mul_iff_right₀ hD).mp
  change D*diamIn[d] E ≤ D*(K*(D⁻¹*Metric.diam ((Prod.fst ∘ F) '' (f '' E))))
  have hD₀ : D ≠ 0 := hD.ne'
  rw [show D*(K*(D⁻¹*Metric.diam ((Prod.fst ∘ F) '' (f '' E)))) =
      K*Metric.diam ((Prod.fst ∘ F) '' (f '' E)) by field_simp [hD₀]]
  exact hh

theorem exists_normalized_profiles_of_cell_restrictions {θ : MetricSpace Carpet} {p C L M K : ℝ}
    (hp : 0 ≤ p) (hC : 1 ≤ C) (hθ : IsQuasisymmetricIdentity dCarpet θ)
    (μ : @Measure Carpet borelIn[θ])
    (hreg : ∀ x : Carpet, ∀ r : ℝ, 0 < r → r ≤ diamIn[θ] (univ : Set Carpet) →
      ENNReal.ofReal (C⁻¹*r^p) ≤ μ (ballIn[θ] x r) ∧ μ (ballIn[θ] x r) ≤ ENNReal.ofReal (C*r^p))
    (F : Carpet → ℝ × ℝ) (o : Carpet) {U : Set Carpet} (hF : ContinuousOn F U)
    (hhold : ∀ x ∈ U, ∀ y ∈ U, |(F x).1-(F y).1| ≤ L*distIn[θ] x y ∧
      |(F x).2-(F y).2| ≤ M*distIn[θ] x y^(p-1))
    (hosc : ∀ E : Set Carpet, E ⊆ U → IsCompact E → IsPreconnected E →
      diamIn[θ] E ≤ K*Metric.diam ((Prod.fst ∘ F) '' E))
    (harea : ∀ E : Set Carpet, IsCompact E → E ⊆ U → ∀ u v l h : ℝ,
      (∀ x ∈ E, F x ∈ Icc u v ×ˢ Icc l h) → μ E ≤ volume (Icc u v ×ˢ Icc l h)) :
    ∃ c A : ℝ, 0 < c ∧ 0 < A ∧ ∀ (n : ℕ) (u : Vertex n), gridCellInCarpet u ⊆ U →
      ∃ (hD : 0 < diamIn[θ] (gridCellInCarpet u)) (W : NormalizedCarpetProfile p c C L M K o),
        W.metric = normalizedGridMetric θ u hD ∧
        W.profile = normalizedProfileOnCell u p (diamIn[θ] (gridCellInCarpet u)) F o ∧
        (W.mass : Measure Carpet) = normalizedGridMeasure μ p u ∧
        (W.mass : Measure Carpet) univ ≤ ENNReal.ofReal A ∧ Continuous W.profile := by
  obtain ⟨hi,_,A,_,hA,hcell⟩ := exists_gridCell_measure_diam_bounds hp hC hθ μ hreg
  let : IsFiniteMeasure μ := hi
  obtain ⟨c,hc,hballs⟩ := exists_normalizedGridMeasure_ball_bounds hp hC hθ μ hreg
  obtain ⟨_,_,_,hD⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  refine ⟨c,A,hc,hA,fun n u hu ↦ ?_⟩
  have hd := (hD n u).1
  let d := normalizedGridMetric θ u hd
  let D := diamIn[θ] (gridCellInCarpet u)
  let G := normalizedProfileOnCell u p D F o
  let ν : FiniteMeasure Carpet := ⟨normalizedGridMeasure μ p u,normalizedGridMeasure_isFinite hθ μ p u hd⟩
  have hd₁ := diam_normalizedGridMetric hθ u hd
  have hcenter : G o = 0 := by simp [G,normalizedProfileOnCell,Prod.mk_eq_zero]
  have hreg' := hballs u hd
  have hhold' : ∀ x y, |(G x).1-(G y).1| ≤ L*distIn[d] x y ∧ |(G x).2-(G y).2| ≤ M*distIn[d] x y^(p-1) :=
    normalizedProfileOnCell_holder u hd p L M F (fun x hx y hy ↦ hhold x (hu hx) y (hu hy)) o
  have hosc' := normalizedProfileOnCell_oscillation u hd p K F o
    (fun E hEU hE hConn ↦ hosc E (hEU.trans hu) hE hConn)
  have harea' := normalizedProfileOnCell_area hθ u hd p μ F o
    (fun E hE he ↦ harea E hE (he.trans hu))
  let W : NormalizedCarpetProfile p c C L M K o := ⟨d,ν,G,hd₁,hcenter,hreg',hhold',hosc',harea'⟩
  refine ⟨hd,W,rfl,rfl,rfl,?_,normalizedProfileOnCell_continuous u p D F (hF.mono hu) o⟩
  change normalizedGridMeasure μ p u univ ≤ _
  rw [normalizedGridMeasure_univ hθ]
  have he : 0 < ENNReal.ofReal (D^p) := ENNReal.ofReal_pos.mpr (Real.rpow_pos_of_pos hd _)
  apply (ENNReal.div_le_iff he.ne' ENNReal.ofReal_ne_top).mpr
  rw [← ENNReal.ofReal_mul hA.le]
  exact (hcell u).2

end AttainmentCarpet

end
