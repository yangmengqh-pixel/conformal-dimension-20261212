module

public import AttainmentCarpet.ModelComparisonProfile
public import AttainmentCarpet.ComparisonZeros
public import AttainmentCarpet.SlitChart
public import AttainmentCarpet.ColumnLogLimit

/-!
# Interior comparison for limiting conjugate pairs

The cutoff, the finite logarithmic bound and the chart use the same
two arrays. The peripheral information enters through the fibres and
the horizontal slits.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace AttainmentCarpet

namespace ModelComparisonArrays

local notation "O" => gridCellInterior (cornerVertex 0)

variable {F F' : Carpet → ℝ × ℝ} {T : ConvergentModelTiling univ F} {p : ℝ}
variable (D : ModelComparisonArrays T p F')

include D

theorem ae_log_bound_of_cutoff (hp : 1 < p) (hp₂ : p < 2)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ)
    (hF : Continuous F) (hF' : Continuous F')
    (hfinite : ∀ z ∈ (F '' O), (F ⁻¹' {z}).Finite)
    (hpos : ∀ x, 0 ≤ H (F := F) (F' := F') a b c x)
    (L : ℝ × ℝ → ℝ) (Q : Set (ℝ × ℝ)) (hQ : Q ⊆ (F '' O))
    (hL : ∀ x, F x ∈ Q → H (F := F) (F' := F') a b c x = L (F x))
    (N : Set Carpet) (hN : IsOpen N) (hNQ : F ⁻¹' Q ⊆ N)
    (χ : ∀ j, GridFace (T.m j) → ℝ) (C : ℝ)
    (hχ : ∀ᶠ j in atTop,
      (∀ u : Vertex (T.m j), (gridCellInCarpet u ∩ N).Nonempty →
        ∀ f, CellTouchesFace u f → χ j f = 1) ∧
      (∑ e ∈ edges (T.m j), |(dualFaceGraph (T.m j)).increment (χ j) e|^(p/(p-1))) ≤ C ∧
      (∀ i ≤ 3^(T.m j), faceCornerArray (χ j) i (3^(T.m j)) = 0) ∧
      (∀ i ≤ 3^(T.m j), faceCornerArray (χ j) 0 i = 0 ∧ faceCornerArray (χ j) (3^(T.m j)) i = 0))
    (hboundary : ∀ ε > (0:ℝ), ∀ᶠ j in atTop,
      |∑ e ∈ (edges (T.m j)).filter (fun e ↦ e.2.val.2.val = 0),
        (D.vertexDifference a b j e.2-D.vertexDifference a b j e.1)*
          ((χ j (rightFace e))^2/(D.faceDifference a b c j (rightFace e)+ε))| ≤ 1) :
    ∀ᵐ t : ℝ, ∃ M ≥ (0:ℝ), ∀ u v : ℝ, ({t} ×ˢ Icc u v) ⊆ Q → u < v →
      ∀ m : ℕ, (Real.log (L (t,v)+1/((m:ℝ)+1))-
        Real.log (L (t,u)+1/((m:ℝ)+1)))^2 ≤ (v-u)*M := by
  classical
  obtain ⟨B,hB,hA⟩ := D.coefficient_energy_bound hp hp₂ ha hb
  let q := p/(p-1)
  let K := ENNReal.ofReal ((2/a^(q-2))*(B^(1/(q/(q-2)))*C^(1/(q/2))+1))
  let P (j : ℕ) := (edges (T.m j)).filter (fun e ↦ χ j (leftFace e) = 1 ∧ χ j (rightFace e) = 1)
  refine T.ae_whole_model_column_log_bound_of_cutoff hF hfinite _ (continuous_H hF hF' a b c)
    hpos (D.faceDifference a b c) L Q hQ hL (D.faceDifference_limit ha hb c) N hN hNQ P
    (C := K) ?_ (by exact ENNReal.ofReal_lt_top) ?_
  · filter_upwards [hχ] with j hj e he
    have hu := hj.1 e.val.1 ⟨edgeMidpointInCarpet e,(edgeMidpointInCarpet_mem_cells e).1,he⟩
    obtain ⟨hleft,_,hright,_⟩ := cellTouchesCorner_left_right e
    exact Finset.mem_filter.mpr ⟨e.property,hu _ ⟨_,hleft,rfl⟩,hu _ ⟨_,hright,rfl⟩⟩
  · intro m
    refine T.liminf_modelColumnEnergy_bound hp hp₂ ha hb c D.voltage D.stream
      D.conjugate₁ D.conjugate₂ χ (C := C) hB ?_ ?_ _ (by positivity)
    · filter_upwards [hA,hχ] with j h₀ h₁
      exact ⟨h₀,h₁.2⟩
    · exact fun ε hε ↦ (D.faceDifference_add_pos ha hb c hpos ε hε).and (hboundary ε hε)

theorem ae_log_bound_on_compact_interior (hp : 1 < p) (hp₂ : p < 2)
    {κ : ℝ} (hκ : 0 < κ) (hcap : ∀ m > 0, κ ≤ oppositeColumnCapacity m p)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ)
    (hF : Continuous F) (hF' : Continuous F')
    (hfinite : ∀ z ∈ (F '' O), (F ⁻¹' {z}).Finite)
    (hpre : ∀ x, F x ∈ (F '' O) → x ∈ O)
    (hpos : ∀ x, 0 ≤ H (F := F) (F' := F') a b c x)
    (L : ℝ × ℝ → ℝ) (Q : Set (ℝ × ℝ)) (hQC : IsCompact Q) (hQ : Q ⊆ (F '' O))
    (hL : ∀ x, F x ∈ Q → H (F := F) (F' := F') a b c x = L (F x)) :
    ∀ᵐ t : ℝ, ∃ M ≥ (0:ℝ), ∀ u v : ℝ, ({t} ×ˢ Icc u v) ⊆ Q → u < v →
      ∀ m : ℕ, (Real.log (L (t,v)+1/((m:ℝ)+1))-
        Real.log (L (t,u)+1/((m:ℝ)+1)))^2 ≤ (v-u)*M := by
  classical
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  let E := F ⁻¹' Q
  have hE : IsCompact E := (hQC.isClosed.preimage hF).isCompact
  obtain ⟨N,C,hN,hEN,hcut⟩ := exists_uniform_interior_face_cutoff_on_compact E hE
    (fun x hx ↦ hpre x (hQ hx)) hp hκ hcap
  have hcut' := T.depth.eventually hcut
  let Cut (j : ℕ) (χ : GridFace (T.m j) → ℝ) :=
    (∀ f, χ f ∈ Icc 0 1) ∧ (∀ f ∈ boundaryFaces (T.m j), χ f = 0) ∧
    (∀ u : Vertex (T.m j), (gridCellInCarpet u ∩ N).Nonempty →
      ∀ f, CellTouchesFace u f → χ f = 1) ∧
    (∑ e ∈ edges (T.m j), |χ (leftFace e)-χ (rightFace e)|^(p/(p-1))) ≤ C
  let χ (j : ℕ) : GridFace (T.m j) → ℝ :=
    if h : ∃ f, Cut j f then h.choose else 0
  have hcut'' : ∀ᶠ j in atTop, Cut j (χ j) := by
    filter_upwards [hcut'] with j hj
    have he : ∃ f, Cut j f := hj
    simpa only [χ,dite_eq_left he] using he.choose_spec
  apply D.ae_log_bound_of_cutoff hp hp₂ ha hb c hF hF' hfinite hpos L Q hQ hL N hN hEN χ C
  · filter_upwards [hcut''] with j hj
    have hZ (i k : ℕ) (hi : i ≤ 3^(T.m j)) (hk : k ≤ 3^(T.m j))
        (h : i = 0 ∨ i = 3^(T.m j) ∨ k = 0 ∨ k = 3^(T.m j)) :
        faceCornerArray (χ j) i k = 0 := by
      rw [faceCornerArray_at _ hi hk]
      exact hj.2.1 _ ⟨_,h,rfl⟩
    exact ⟨hj.2.2.1,hj.2.2.2,fun i hi ↦ hZ i _ hi le_rfl (Or.inr (Or.inr (Or.inr rfl))),
      fun i hi ↦ ⟨hZ 0 i (Nat.zero_le _) hi (Or.inl rfl),hZ _ i le_rfl hi (Or.inr (Or.inl rfl))⟩⟩
  · intro ε _
    filter_upwards [hcut''] with j hj
    have hE₀ (e : Vertex (T.m j) × Vertex (T.m j)) (he :
        e ∈ (edges (T.m j)).filter (fun e ↦ e.2.val.2.val = 0)) : χ j (rightFace e) = 0 :=
      hj.2.1 _ ⟨rightCorner e,Or.inr (Or.inr (Or.inl (Finset.mem_filter.mp he).2)),rfl⟩
    rw [Finset.sum_eq_zero (fun e he ↦ by rw [hE₀ e he,zero_pow (by decide : (2:ℕ) ≠ 0),
      zero_div,mul_zero]),abs_zero]
    exact zero_le_one

theorem interior_comparison (hp : 1 < p) (hp₂ : p < 2)
    {κ : ℝ} (hκ : 0 < κ) (hcap : ∀ m > 0, κ ≤ oppositeColumnCapacity m p)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ)
    (hF : Continuous F) (hF' : Continuous F')
    (hfinite : ∀ z ∈ (F '' O), (F ⁻¹' {z}).Finite)
    (hlight : ∀ E : Set Carpet, E ⊆ O → IsCompact E → IsPreconnected E →
      (∃ t : ℝ, ∀ x ∈ E, (F x).1 = t) → E.Subsingleton)
    (hconst : ∀ (d : ℕ) (u : Vertex d), ∀ x ∈ (MissingBlock.center u.val).perimeter,
      ∀ y ∈ (MissingBlock.center u.val).perimeter, (F' y).2 = (F' x).2)
    (hslit : ∀ t u v : ℝ, u < v → (∀ s ∈ Ioo u v, (t,s) ∈ (F '' O)) →
      ∃ (d : ℕ) (w : Vertex d) (l r s : ℝ),
        F '' (MissingBlock.center w.val).perimeter = Icc l r ×ˢ {s} ∧
        t ∈ Ioo l r ∧ s ∈ Ioo u v)
    (hpos : ∀ x, 0 ≤ H (F := F) (F' := F') a b c x)
    {x : Carpet} (hx : x ∈ O) (hxH : H (F := F) (F' := F') a b c x = 0) :
    ∀ y, H (F := F) (F' := F') a b c y = 0 := by
  classical
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  let H₀ := H (F := F) (F' := F') a b c
  have hH := continuous_H hF hF' a b c
  have hO : IsOpen O := isOpen_gridCellInterior _
  have hchart (x : Carpet) (hx : x ∈ O) :
      (∀ y : Carpet, F y = F x → y ∈ O ∧ SamePeripheralClass x y) ∧
      ∃ r > (0:ℝ), Metric.closedBall (F x) r ⊆ (F '' O) := by
    have hf : {y | y ∈ gridCellInCarpet (cornerVertex 0) ∧ F y = F x}.Finite := by
      rw [gridCellInCarpet_corner_zero]
      exact (hfinite _ (mem_image_of_mem F hx)).subset (fun _ hy ↦ hy.2)
    obtain ⟨h,r,hr,hB,_⟩ := T.local_chart_at hF.continuousOn (cornerVertex 0)
      isOpen_univ Subset.rfl (subset_univ _) hx hf isOpen_univ (fun _ _ _ _ ↦ mem_univ _)
    exact ⟨fun y hy ↦ h y (gridCellInCarpet_corner_zero.symm ▸ mem_univ y) hy,r,hr,hB⟩
  have hΩ : IsOpen (F '' O) := by
    apply Metric.isOpen_iff.mpr
    rintro _ ⟨y,hy,rfl⟩
    obtain ⟨_,r,hr,hB⟩ := hchart y hy
    exact ⟨r,hr,Metric.ball_subset_closedBall.trans hB⟩
  have hpre (y : Carpet) (hy : F y ∈ (F '' O)) : y ∈ O := by
    obtain ⟨z,hz,hzy⟩ := hy
    exact ((hchart z hz).1 y hzy.symm).1
  have hHC (y z : Carpet) (h : SamePeripheralClass y z) (hf : (F y).2 = (F z).2) :
      H₀ y = H₀ z := by
    rcases h with rfl | ⟨d,w,hy,hz⟩
    · rfl
    · simp only [H₀,H,hf,hconst d w y hy z hz]
  obtain ⟨g,hg,hgF⟩ := exists_continuous_descent_on_image isCompact_univ (subset_univ O)
    hF.continuousOn hH.continuousOn (fun y hy z _ he ↦ (hHC y z ((hchart y hy).1 z he).2
      (congrArg Prod.snd he.symm)).symm)
  let L (z : ℝ × ℝ) := if hz : z ∈ (F '' O) then g ⟨z,hz⟩ else 0
  have hL (y : Carpet) (hy : y ∈ O) : L (F y) = H₀ y := by
    simpa only [L,dite_eq_left (mem_image_of_mem F hy)] using hgF y hy
  have hLC : ContinuousOn L (F '' O) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    convert hg using 1
    ext z
    simp only [Set.domRestrict_apply,L,dite_eq_left z.property]
  have hLpos (z : ℝ × ℝ) (hz : z ∈ (F '' O)) : 0 ≤ L z := by
    obtain ⟨y,hy,rfl⟩ := hz
    rw [hL y hy]
    exact hpos y
  have hOC := zero_on_open_model_of_column_types hO isPreconnected_openModelCarpet (subset_univ O)
    hF.continuousOn hΩ H₀ L hLC hL (fun y _ ↦ hpos y) hlight
    (x := x) (hx := hx) (hxH := hxH)
  have hz : ∀ y ∈ O, H₀ y = 0 := by
    apply hOC
    · intro y _
      obtain ⟨C,hC,hCC,hyC,hCB,hsub⟩ := D.sublevel hp ha hb c hF hF' y
      have hbO : gridPerimeterInCarpet (cornerVertex 0) = Oᶜ := by
        rw [← gridCell_sdiff_interior_eq_gridPerimeter,gridCellInCarpet_corner_zero,compl_eq_univ_sdiff]
      exact ⟨C,hC,hCC,hyC,hbO ▸ hCB,subset_univ _,hsub⟩
    · intro l r u v hQ
      let Q := Icc l r ×ˢ Icc u v
      have hQE : IsCompact Q := isCompact_Icc.prod isCompact_Icc
      have hcol := D.ae_log_bound_on_compact_interior hp hp₂ hκ hcap ha hb c hF hF' hfinite hpre hpos
        L Q hQE hQ (fun y hy ↦ (hL y (hpre y (hQ hy))).symm)
      refine ⟨{t | ¬ ∃ M ≥ (0:ℝ), ∀ u' v' : ℝ, ({t} ×ˢ Icc u' v') ⊆ Q → u' < v' →
        ∀ m : ℕ, (Real.log (L (t,v')+1/((m:ℝ)+1))-
          Real.log (L (t,u')+1/((m:ℝ)+1)))^2 ≤ (v'-u')*M},ae_iff.mp hcol,?_⟩
      intro t ht htgood s hs w hw
      obtain ⟨M,hM,hlog⟩ := not_not.mp htgood
      have htQ : t ∈ Icc l r := Ioo_subset_Icc_self ht
      have hnon (v' : ℝ) (hv' : v' ∈ Ioo u v) : 0 ≤ L (t,v') :=
        hLpos _ (hQ ⟨htQ,Ioo_subset_Icc_self hv'⟩)
      rcases lt_trichotomy s w with hsw | rfl | hws
      · exact same_zero_status_of_reciprocal_regularized_log_sq_bounds (hnon s hs) (hnon w hw)
          (fun m ↦ hlog s w (fun z hz ↦ ⟨(mem_singleton_iff.mp hz.1).symm ▸ htQ,
            hs.1.le.trans hz.2.1,hz.2.2.trans hw.2.le⟩) hsw m)
      · rfl
      · exact (same_zero_status_of_reciprocal_regularized_log_sq_bounds (hnon w hw) (hnon s hs)
          (fun m ↦ hlog w s (fun z hz ↦ ⟨(mem_singleton_iff.mp hz.1).symm ▸ htQ,
            hw.1.le.trans hz.2.1,hz.2.2.trans hs.2.le⟩) hws m)).symm
    · intro t u v huv hseg
      obtain ⟨d,w,l,r,s,himg,ht,hs⟩ := hslit t u v huv hseg
      refine ⟨l,r,s,ht,hs,?_⟩
      intro v' hv' hz
      have rep (t' : ℝ) (ht' : t' ∈ Ioo l r) :
          ∃ y ∈ (MissingBlock.center w.val).perimeter, F y = (t',s) := by
        change (t',s) ∈ F '' (MissingBlock.center w.val).perimeter
        rw [himg]
        exact ⟨Ioo_subset_Icc_self ht',rfl⟩
      obtain ⟨y,hy,hyF⟩ := rep t ht
      obtain ⟨z,hz',hzF⟩ := rep v' hv'
      rw [← hyF,← hzF]
      exact (hL z (hpre z (hzF.symm ▸ hz))).trans
        ((hHC z y (Or.inr ⟨d,w,hz',hy⟩) ((congrArg Prod.snd hzF).trans (congrArg Prod.snd hyF).symm)).trans
          (hL y (hpre y (hyF.symm ▸ hseg s hs))).symm)
  intro y
  have hclosed : IsClosed {z | H₀ z = 0} := isClosed_eq hH continuous_const
  exact closure_minimal (show O ⊆ {z | H₀ z = 0} from hz) hclosed (dense_openModelCarpet y)

end ModelComparisonArrays

end AttainmentCarpet
