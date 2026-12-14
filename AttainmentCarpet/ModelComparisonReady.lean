module

public import AttainmentCarpet.NormalizedProfileChart
public import AttainmentCarpet.BottomChartInterval
public import AttainmentCarpet.ReflectedModelSource

/-!
# Comparison for compact model charts

The local fibre conditions come from the limiting profile and the
normalized original tiling. The bottom hypotheses supply a compact
interval automatically by strict monotonicity of the bottom voltage.
-/

public section

open Set Filter Function

namespace AttainmentCarpet

local notation "O" => gridCellInterior (cornerVertex 0)
local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)

structure ModelComparisonChart (F : Carpet → ℝ × ℝ) : Prop where
  continuous : Continuous F
  finite_fibre : ∀ z, (F ⁻¹' {z}).Finite
  light_voltage : ∀ E : Set Carpet, IsCompact E → IsPreconnected E →
    (∃ t : ℝ, ∀ x ∈ E, (F x).1 = t) → E.Subsingleton
  peripheral_stream : ∀ (d : ℕ) (u : Vertex d), ∀ x ∈ (MissingBlock.center u.val).perimeter,
    ∀ y ∈ (MissingBlock.center u.val).perimeter, (F x).2 = (F y).2

namespace ModelComparisonChart

variable {F : Carpet → ℝ × ℝ} (C : ModelComparisonChart F)

include C in
theorem open_chart (T : ConvergentModelTiling univ F) :
    IsOpen (F '' O) ∧ ∀ x ∈ O, ∀ y : Carpet, F y = F x → y ∈ O ∧ SamePeripheralClass x y := by
  have hfin (z : ℝ × ℝ) : {y | y ∈ gridCellInCarpet (cornerVertex 0) ∧ F y = z}.Finite :=
    (C.finite_fibre z).subset (fun _ hy ↦ hy.2)
  refine ⟨T.isOpen_model_image C.continuous.continuousOn (cornerVertex 0) isOpen_univ
    Subset.rfl (subset_univ _) hfin,?_⟩
  intro x hx y hy
  have h := (T.local_chart_at C.continuous.continuousOn _ isOpen_univ Subset.rfl (subset_univ _)
    hx (hfin (F x)) isOpen_univ (fun _ _ _ _ ↦ mem_univ _)).1
  exact h y (gridCellInCarpet_corner_zero.symm ▸ mem_univ y) hy

include C in
theorem vertical_segment_meets_slit (T : ConvergentModelTiling univ F)
    (hperipheral : ∀ (d : ℕ) (u : Vertex d),
      let P := (MissingBlock.center u.val).perimeter
      ∃ (l r s : ℝ), l < r ∧ F '' P = Icc l r ×ˢ {s} ∧
        {x ∈ P | (F x).1 = l}.Subsingleton ∧ {x ∈ P | (F x).1 = r}.Subsingleton)
    {t u v : ℝ} (huv : u < v) (hseg : ∀ s ∈ Ioo u v, (t,s) ∈ F '' O) :
    ∃ (d : ℕ) (w : Vertex d) (l r s : ℝ), F '' (MissingBlock.center w.val).perimeter = Icc l r ×ˢ {s} ∧
      t ∈ Ioo l r ∧ s ∈ Ioo u v := by
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  have hΩ := C.open_chart T
  apply open_vertical_segment_meets_slit isCompact_univ (subset_univ O) C.continuous.continuousOn
    (fun x hx y _ hy ↦ (hΩ.2 x hx y hy).2) (fun E _ hE hC ↦ C.light_voltage E hE hC) _ huv hseg
  intro d w hw
  obtain ⟨x,hx,hxP⟩ := hw
  have hP := MissingBlock.center_perimeter_subset_of_meets_interior (cornerVertex 0) w hxP hx
  obtain ⟨l,r,s,hlt,hImg,hMin,hMax⟩ := hperipheral d w
  exact ⟨l,r,s,hP,hlt,hImg,hMin,hMax⟩

theorem of_normalized_profile {p c B L M K : ℝ} {o : Carpet}
    (R : NormalizedCarpetProfile p c B L M K o) (hθ : IsQuasisymmetricIdentity dCarpet R.metric)
    (hp : 1 < p) (hc : 0 < c) (hL : 0 ≤ L) (hM : 0 ≤ M) (hF : Continuous R.profile)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (W : ModelTilingSource p m)
    (hW : W.IncidentLimit R.profile) : ModelComparisonChart R.profile :=
  ⟨hF,R.finite_fibre hθ hp hc hL hM,R.light_voltage hθ,fun _ u ↦
    W.stream_constant_on_perimeter hW hm _ (show (MissingBlock.center u.val).Valid from u.property)⟩

include C in
theorem reflected_of_source {p : ℝ} {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (W : ModelTilingSource p m) (hW : W.IncidentLimit F) :
    ModelComparisonChart (fun x ↦ (-(F (horizontalMirrorCarpet x)).1,(F (horizontalMirrorCarpet x)).2)) := by
  let J := horizontalMirrorCarpet
  let G (x : Carpet) := (-(F (J x)).1,(F (J x)).2)
  have hc := C.continuous.comp horizontalMirrorCarpet_isometry.continuous
  refine ⟨hc.fst.neg.prodMk hc.snd,?_ ,?_ ,?_⟩
  · intro z
    apply Set.Finite.of_injOn (f := J) _ horizontalMirrorCarpet_involutive.injective.injOn
      (C.finite_fibre (-z.1,z.2))
    intro x hx
    have hh : G x = z := hx
    have h₀ := congrArg Prod.fst hh
    have h₁ := congrArg Prod.snd hh
    exact Prod.ext ((neg_eq_iff_eq_neg).mp h₀) h₁
  · intro E hE hEC ⟨t,ht⟩ x hx y hy
    have hJ := horizontalMirrorCarpet_isometry.continuous
    have hh := C.light_voltage (J '' E) (hE.image hJ) (hEC.image _ hJ.continuousOn)
      ⟨-t,by rintro _ ⟨z,hz,rfl⟩; exact (neg_eq_iff_eq_neg).mp (ht z hz)⟩
    exact horizontalMirrorCarpet_involutive.injective (hh (mem_image_of_mem J hx) (mem_image_of_mem J hy))
  · intro d u
    exact W.reflect_horizontally.stream_constant_on_perimeter (W.reflect_horizontally_incidentLimit hW)
      hm (MissingBlock.center u.val) u.property

end ModelComparisonChart

namespace ModelComparisonArrays

variable {F F' : Carpet → ℝ × ℝ} {p : ℝ} {T : ConvergentModelTiling univ F}
variable (D : ModelComparisonArrays T p F')

theorem bottom_comparison
    (hp : 1 < p) (hp₂ : p < 2)
    {κ : ℝ} (hκ : 0 < κ) (hcap : ∀ m > 0, κ ≤ oppositeColumnCapacity m p)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ)
    (C : ModelComparisonChart F) (C' : ModelComparisonChart F')
    (hslit : ∀ t u v : ℝ, u < v → (∀ s ∈ Ioo u v, (t,s) ∈ F '' O) →
      ∃ (d : ℕ) (w : Vertex d) (l r s : ℝ), F '' (MissingBlock.center w.val).perimeter = Icc l r ×ˢ {s} ∧
        t ∈ Ioo l r ∧ s ∈ Ioo u v)
    (hpos : ∀ x, 0 ≤ H (F := F) (F' := F') a b c x)
    (hS : ∀ x, 0 < x.val 1 → 0 < (F x).2) (hS₀ : ∀ x, x.val 1 = 0 → (F x).2 = 0)
    (hH₀ : ∀ x, x.val 1 = 0 → H (F := F) (F' := F') a b c x = 0)
    {g : ℝ} (hG₀ : ∀ x, x.val 1 = 0 → G (F := F) (F' := F') p a b x = g)
    (hf : StrictMono (Prod.fst ∘ F ∘ modelBottom) ∨ StrictAnti (Prod.fst ∘ F ∘ modelBottom))
    (hbottomStream : ∀ j, ∃ d : ℝ, ∀ e ∈ (edges (T.m j)).filter (fun e ↦ e.2.val.2.val = 0),
      D.faceDifference a b c j (rightFace e) = d) :
    ∀ x, H (F := F) (F' := F') a b c x = 0 := by
  classical
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  let H₀ := H (F := F) (F' := F') a b c
  have hΩ := C.open_chart T
  obtain ⟨g',_,hg'⟩ := exists_continuous_descent_on_image isCompact_univ (subset_univ O)
    C.continuous.continuousOn (continuous_H C.continuous C'.continuous a b c).continuousOn (G := H₀) (by
      intro x hx y _ hy
      have h := (hΩ.2 x hx y hy).2
      have he := congrArg Prod.snd hy
      rcases h with rfl | ⟨d,w,hxp,hyp⟩
      · rfl
      · simp only [H₀,H,he,(C'.peripheral_stream d w x hxp y hyp).symm])
  let L (z : ℝ × ℝ) := if hz : z ∈ F '' O then g' ⟨z,hz⟩ else 0
  have hL (x : Carpet) (hx : F x ∈ F '' O) : L (F x) = H₀ x := by
    obtain ⟨y,hy,hyx⟩ := hx
    have hxO := (hΩ.2 y hy x hyx.symm).1
    simpa only [L,dite_eq_left (mem_image_of_mem F hxO)] using hg' x hxO
  obtain ⟨l,r,hlr,hbot,hcollar⟩ := exists_bottom_chart_interval F C.continuous hS hS₀ hf
  obtain ⟨x,hx,hxH⟩ := D.bottom_comparison_zero hp hp₂ hκ hcap ha hb c C.continuous C'.continuous
    (fun z _ ↦ C.finite_fibre z) hΩ.1 hpos L hL hS hS₀ hH₀ hG₀ hbottomStream hlr hbot hcollar
  exact D.interior_comparison hp hp₂ hκ hcap ha hb c C.continuous C'.continuous (fun z _ ↦ C.finite_fibre z)
    (fun E _ ↦ C.light_voltage E) (fun d w x hx y hy ↦ (C'.peripheral_stream d w x hx y hy).symm) hslit hpos hx hxH

end ModelComparisonArrays

end AttainmentCarpet
