module

public import AttainmentCarpet.BankReflectionRigidity
public import AttainmentCarpet.EquilibriumBankLimits
public import AttainmentCarpet.CriticalCapacity

/-!
# Nonattainment of the Ahlfors regular conformal dimension

Hypothetical attainment gives the equilibrium interior arrays with
positive crossing capacities. The reflected bank family built from
those same arrays contradicts corner rigidity.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]
local instance finalCarpetMeasurableSpace : MeasurableSpace Carpet := borelIn[dCarpet]
local instance finalCarpetBorelSpace : BorelSpace Carpet := euclideanCarpet_borelSpace

private theorem measure_of_same_borel {b b' : MeasurableSpace Carpet} (h : b = b') (μ : @Measure Carpet b) :
    ∃ μ' : @Measure Carpet b', ∀ s : Set Carpet, μ' s = μ s := by
  subst b'
  exact ⟨μ,fun _ ↦ rfl⟩

private theorem signedBottomIncrement_corner_zero (f : Carpet → ℝ) (ι : ℝ) :
    signedBottomIncrement (BottomAddress.corner 0) f ι = ι*(f (bottomPoint 1)-f (bottomPoint 0)) := by
  have hl : (BottomAddress.corner 0).length = 1 := by simp [BottomAddress.corner,BottomAddress.length]
  simp only [signedBottomIncrement,BottomAddress.increment,bottomTrace,Function.comp_apply,
    BottomAddress.right,BottomAddress.corner_left,hl,zero_add]

private theorem bottomPoint_one : bottomPoint 1 = modelBottom ⟨1,zero_le_one,le_rfl⟩ :=
  carpetCoordinates_injective (bottomPoint_coords ⟨zero_le_one,le_rfl⟩)

private theorem normalized_metric_quasisymmetric {D : MetricSpace Carpet}
    (hTop : topIn[D] = topIn[dCarpet])
    (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : StrictMono η)
    (hqs : ∀ x y z (t : ℝ≥0), x ≠ z → dist x y ≤ t*dist x z →
      distIn[D] x y ≤ η t*distIn[D] x z) : IsQuasisymmetricIdentity dCarpet D := by
  change @Continuous Carpet Carpet topIn[dCarpet] topIn[D] id ∧
    @Continuous Carpet Carpet topIn[D] topIn[dCarpet] id ∧ _
  refine ⟨by rw [hTop]; exact continuous_id,by rw [hTop]; exact continuous_id,η,hη,?_⟩
  intro x y z hxz
  let t := nndist x y / nndist x z
  have hd : 0 < dist x z := (@dist_pos Carpet dCarpet x z).mpr hxz
  have hd' : 0 < distIn[D] x z := (@dist_pos Carpet D _ _).mpr hxz
  have hh : dist x y ≤ t*dist x z := by
    change dist x y ≤ ((nndist x y / nndist x z : ℝ≥0) : ℝ)*dist x z
    rw [NNReal.coe_div,coe_nndist,coe_nndist,div_mul_cancel₀ _ hd.ne']
  exact_mod_cast (div_le_iff₀ hd').mpr (hqs x y z t hxz hh)

theorem nonattainment_theorem : nonattainment := by
  intro θ hθ hreg
  let p := conformalDimension
  obtain ⟨hp,hp₂⟩ := attaining_exponent_mem_Ioo hθ hreg
  obtain ⟨κ,hκ,hcap⟩ := attaining_exponent_has_uniform_positive_capacity hθ hreg
  obtain ⟨θ₀,ν,Φ,c,M,L,D,K,hθ₀,hdiam,hΦ,hc,hM,hL,hD,hK,hν,hHolder,hlight,harea,⟨W⟩⟩ :=
    exists_equilibrium_interior_profile_with_arrays hp hp₂ hκ hθ hreg hcap
  let A := interiorGrandchild interiorModelCell
  let B := MissingBlock.center A.val
  have hB : B.Valid := A.property
  let F := equilibriumOnCarpet Φ
  have hArea₀ := fun E hE hEU a b d e ↦ harea E hE hEU (a := a) (b := b) (d := d) (e := e)
  obtain ⟨s,n,hn,u,v,C,σ,hC,hσ,hu,hv,hx,hy,hUV,hBottom,hNear,hSign,hmono⟩ :=
    W.exists_equilibrium_bank_cells hp hθ hθ₀ hΦ hc hL.le hD.le hHolder hlight
      (fun x r hr hr' ↦ (hν x r hr hr').1) hArea₀
  let a : Fin 2 → Vertex n := Fin.cases v (fun _ ↦ u)
  have ha (i : Fin 2) : B.TopBankCell hn (a i) := by
    fin_cases i
    · exact hv
    · exact hu
  have hsub (i : Fin 2) : gridCellInCarpet (a i) ⊆ gridCellInCarpet A :=
    (show gridCellInCarpet (a i) ⊆ gridCellInterior A by
      fin_cases i
      · exact subset_union_right.trans hUV
      · exact subset_union_left.trans hUV).trans (gridCellInterior_subset _)
  have hA := interiorGrandchild_subset_gridCellInterior interiorModelCell
  have hAI : gridCellInCarpet A ⊆ gridCellInCarpet interiorModelCell := hA.trans (gridCellInterior_subset _)
  have hUnion (i : Fin 2) : gridCellInCarpet (a i) ⊆ gridCellInCarpet u ∪ gridCellInCarpet v := by
    fin_cases i
    · exact subset_union_right
    · exact subset_union_left
  have hF : ContinuousOn F (gridCellInCarpet A) := (continuousOn_equilibriumOnCarpet Φ hΦ).mono hAI
  have hFhold (x : Carpet) (hx : x ∈ gridCellInCarpet A) (y : Carpet) (hy' : y ∈ gridCellInCarpet A) :
      |(F x).1-(F y).1| ≤ L*distIn[θ₀] x y ∧
      |(F x).2-(F y).2| ≤ D*distIn[θ₀] x y^(p-1) := by
    dsimp only [F]
    rw [equilibriumOnCarpet_eq Φ x (hAI hx),equilibriumOnCarpet_eq Φ y (hAI hy'),
      @dist_comm Carpet pMetric[θ₀] x y]
    exact hHolder _ _
  have hFosc (E : Set Carpet) (hE : E ⊆ gridCellInCarpet A) (hEc : IsCompact E) (hEp : IsPreconnected E) :
      diamIn[θ₀] E ≤ K*Metric.diam ((Prod.fst ∘ F) '' E) := by
    have himg : (Prod.fst ∘ F) '' E = (Prod.fst ∘ Φ) '' {x | x.val ∈ E} := by
      ext z
      constructor
      · rintro ⟨x,hx,rfl⟩
        exact ⟨⟨x,hAI (hE hx)⟩,hx,congrArg Prod.fst (equilibriumOnCarpet_eq Φ x (hAI (hE hx))).symm⟩
      · rintro ⟨x,hx,rfl⟩
        exact ⟨x.val,hx,congrArg Prod.fst (equilibriumOnCarpet_eq Φ x.val x.property)⟩
    rw [himg]
    exact hlight E hE hEc hEp
  have hFarea (E : Set Carpet) (hE : IsCompact E) (hEA : E ⊆ gridCellInCarpet A) (x y b t : ℝ)
      (hZ : ∀ z ∈ E, F z ∈ Icc x y ×ˢ Icc b t) : (ν : Measure Carpet) E ≤ volume (Icc x y ×ˢ Icc b t) := by
    apply hArea₀ E hE (hEA.trans hA) x y b t
    intro z hz
    rw [← equilibriumOnCarpet_eq Φ z (hAI (hEA hz))]
    exact hZ z hz
  obtain ⟨ι,hι⟩ : ∃ ι : ℝ, ∀ i, ι = 1 ∧ StrictMono (Prod.fst ∘ F ∘ gridMapOnCarpet (a i) ∘ modelBottom) ∨
      ι = -1 ∧ StrictAnti (Prod.fst ∘ F ∘ gridMapOnCarpet (a i) ∘ modelBottom) := by
    rcases hmono with h | h
    · refine ⟨1,fun i ↦ Or.inl ⟨rfl,?_⟩⟩
      fin_cases i
      · exact h.2
      · exact h.1
    · refine ⟨-1,fun i ↦ Or.inr ⟨rfl,?_⟩⟩
      fin_cases i
      · exact h.2
      · exact h.1
  have hdir : σ*ι = 1 ∨ σ*ι = -1 := by
    have hi : ι = 1 ∨ ι = -1 := (hι 0).imp And.left And.left
    rcases hσ with rfl | rfl <;> rcases hi with rfl | rfl <;> norm_num
  let C₀ := max 1 (max c⁻¹ M)
  have hC₀ : 1 ≤ C₀ := le_max_left _ _
  have hLow : C₀⁻¹ ≤ c := (inv_le_comm₀ (zero_lt_one.trans_le hC₀) hc).mpr
    ((le_max_left _ _).trans (le_max_right _ _))
  have hHigh : M ≤ C₀ := (le_max_right _ _).trans (le_max_right _ _)
  have hBorel : borelIn[dCarpet] = borelIn[θ₀] := congrArg (fun t ↦ @borel Carpet t) hθ₀.topology_eq.symm
  obtain ⟨μ,hμ⟩ := measure_of_same_borel hBorel (ν : Measure Carpet)
  have hreg₀ (x : Carpet) (r : ℝ) (hr : 0 < r) (hr' : r ≤ diamIn[θ₀] (univ : Set Carpet)) :
      ENNReal.ofReal (C₀⁻¹*r^p) ≤ μ (ballIn[θ₀] x r) ∧ μ (ballIn[θ₀] x r) ≤ ENNReal.ofReal (C₀*r^p) := by
    rw [hdiam] at hr'
    rw [hμ]
    exact ⟨(ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hLow (Real.rpow_nonneg hr.le _))).trans (hν x r hr hr').1,
      (hν x r hr hr').2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hHigh (Real.rpow_nonneg hr.le _)))⟩
  let a' i w := bankPhysicalDescendant a i w
  let d i w := diamIn[θ₀] (gridCellInCarpet (a' i w))
  obtain ⟨_,_,_,hdiam₀⟩ := exists_quasisymmetric_gridCell_interior_ball hθ₀
  have hd (i : Fin 2) (w : BottomAddress) : 0 < d i w := (hdiam₀ _ (a' i w)).1
  have hSQ (i : Fin 2) : ∃ c A' : ℝ, 0 < c ∧ 0 < A' ∧
      ∃ P : BottomAddress → NormalizedCarpetProfile p c C₀ L D K (bankMirror i bankOrigin),
      (∀ w, (P w).metric = normalizedGridMetric θ₀ (a' i w) (hd i w)) ∧
      (∀ w, (P w).profile = normalizedProfileOnCell (a' i w) p (d i w) F (bankMirror i bankOrigin)) ∧
      (∀ w, ((P w).mass : Measure Carpet) univ ≤ ENNReal.ofReal A') := by
    obtain ⟨c,A',hc,hA',hP⟩ := exists_normalized_profiles_of_cell_restrictions (zero_lt_one.trans hp).le hC₀ hθ₀ μ hreg₀
      F (bankMirror i bankOrigin) hF hFhold hFosc (fun E hE hEA x y b t h ↦ by
        rw [hμ]; exact hFarea E hE hEA x y b t h)
    have hP' (w : BottomAddress) := hP _ (a' i w) ((bankPhysicalDescendant_subset a i w).trans (hsub i))
    choose _ P hmet hpF _ hmass _ using hP'
    exact ⟨c,A',hc,hA',P,hmet,hpF,hmass⟩
  choose c' A' hc' hA' P hmet hpF hmass using hSQ
  have hPmono (i : Fin 2) (w : BottomAddress) :
      ι = 1 ∧ StrictMono (Prod.fst ∘ (P i w).profile ∘ modelBottom) ∨
      ι = -1 ∧ StrictAnti (Prod.fst ∘ (P i w).profile ∘ modelBottom) := by
    rw [hpF]
    exact physical_descendant_bottom_mono a F i w (hd i w) (bankMirror i bankOrigin) (hι i)
  let G := bankPhysicalProfile a F s σ
  have hNear' : ∀ i, ∀ x ∈ gridCellInCarpet (a i), _ :=
    fun i x hx ↦ hNear x (hUnion i hx)
  have hSign' : ∀ i, ∀ x ∈ gridCellInCarpet (a i) \ B.perimeter, 0 < σ*((F x).2-s) :=
    fun i x hx ↦ hSign x ⟨hUnion i hx.1,hx.2⟩
  have hHeight := bankPhysical_normalized_height hθ₀ hB a ha F hp hC hD hσ hBottom hSign' hNear'
    (fun i x hx y hy ↦ (hFhold x (hsub i hx) y (hsub i hy)).2)
  obtain ⟨η,hη,hqs⟩ := hθ₀.exists_dist_le_mul
  let lo := (2*((η 2:ℝ)+1)*K)⁻¹
  have hlo : 0 < lo := inv_pos.mpr (mul_pos (mul_pos zero_lt_two (add_pos_of_nonneg_of_pos (η 2).coe_nonneg zero_lt_one)) hK)
  have hinc (i : Fin 2) (w : BottomAddress) :
      lo*d i w ≤ signedBottomIncrement w (Prod.fst ∘ G i) (σ*ι) ∧
        signedBottomIncrement w (Prod.fst ∘ G i) (σ*ι) ≤ L*d i w := by
    have hTop : topIn[(P i w).metric] = topIn[dCarpet] := by
      rw [hmet]
      exact normalizedGridMetric_topology_eq hθ₀ _ _
    have h' (x y z : Carpet) (t : ℝ≥0) (hx : x ≠ z) (hxy : dist x y ≤ t*dist x z) :
        distIn[(P i w).metric] x y ≤ η t*distIn[(P i w).metric] x z := by
      rw [hmet]
      exact normalizedGridMetric_dist_le_mul _ _ hqs x y z t hx hxy
    have hi := (P i w).bottom_voltage_increment_bounds hK hL.le
      (normalized_metric_quasisymmetric hTop η hη h') η h' ι (hPmono i w)
    have he := signedBottomIncrement_restrict p (G i) w (BottomAddress.corner 0) (d i w) (σ*ι)
    rw [BottomAddress.append_corner_zero,signedBottomIncrement_corner_zero] at he
    change (σ*ι)*((bankRestriction p (G i) w (d i w) (bottomPoint 1)).1-
      (bankRestriction p (G i) w (d i w) (bottomPoint 0)).1) =
      signedBottomIncrement w (Prod.fst ∘ G i) (σ*ι)/d i w at he
    rw [bankRestriction_physical a ha F s σ hBottom i w,← hpF i w,bankTransform_signed_endpoint_increment hσ] at he
    have hi' : lo ≤ ι*(((P i w).profile (bottomPoint 1)).1-((P i w).profile (bottomPoint 0)).1) ∧
        ι*(((P i w).profile (bottomPoint 1)).1-((P i w).profile (bottomPoint 0)).1) ≤ L := by
      rw [bottomPoint_one,bottomPoint_zero]
      exact hi
    rw [he] at hi'
    exact ⟨(le_div_iff₀ (hd i w)).mp hi'.1,(div_le_iff₀ (hd i w)).mp hi'.2⟩
  let Z : ReflectedBankFamily p G d :=
    ⟨bankPhysicalProfile_continuous a F (fun i ↦ hF.mono (hsub i)) s σ,
      bankPhysicalProfile_centered a ha F s σ hBottom,hd,bankPhysicalProfile_bottom a ha F s σ hBottom,
      bankPhysicalProfile_seam a hx hy F s σ,
      bankPhysicalProfile_positive a ha F s σ hSign',σ*ι,hdir,⟨lo,L,hlo,hL,hinc⟩,hHeight,
      exists_equilibrium_comparable_bank_limits W hp hp₂ hκ hcap hθ hθ₀ hM.le
        (fun x r hr h ↦ (hν x r hr h).2) hB a ha (fun i ↦ (hsub i).trans hAI)
        hσ hdir hBottom hL.le hD.le hK.le hc' (fun i ↦ (hA' i).le) P hmass hd hmet hpF hPmono
        (fun ε hε ↦ by
          obtain ⟨lo,_,hlo,_,h⟩ := hHeight ε hε
          exact ⟨lo,hlo,fun i w z hz ↦ (h i w z hz).1⟩)⟩
  exact Z.impossible hp

end AttainmentCarpet

end
