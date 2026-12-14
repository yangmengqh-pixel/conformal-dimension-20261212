module

public import AttainmentCarpet.BankDescendantGap

/-!
# Rigidity at the reflected bank seam

A strict optimal corner ratio would improve itself across a descending
crosscut. With both optimal ratios equal to one, the seam gives a
nondegenerate continuum of constant voltage in the common limit.
-/

public section

open Set Filter Function
open scoped Topology

namespace AttainmentCarpet

namespace ReflectedBankFamily

variable {p : ℝ} {F : Fin 2 → Carpet → ℝ × ℝ} {d : Fin 2 → BottomAddress → ℝ}
variable (W : ReflectedBankFamily p F d)

include W

theorem corner_ratio_eq_one (hp : 1 < p) (i j : Fin 2) (hij : i ≠ j) :
    cornerUpperRatio (Prod.snd ∘ F i) (Prod.snd ∘ F j) = 1 := by
  let M := cornerUpperRatio (Prod.snd ∘ F i) (Prod.snd ∘ F j)
  have hM : 1 ≤ M := one_le_cornerUpperRatio (W.seam_stream i j) (W.positive j) (W.exists_upper_bound hp i j hij)
  suffices h : ¬ 1 < M from le_antisymm (le_of_not_gt h) hM
  intro hM₁
  obtain ⟨R,hR,hrat⟩ := W.eventual_corner_diameter_ratios hp id tendsto_id (fun _ ↦ BottomAddress.corner 0)
  have hrat' : ∀ᶠ n in atTop, ∀ i i', d i (BottomAddress.corner n) ≤ R*d i' (BottomAddress.corner n) := by
    simpa only [id_eq,BottomAddress.append_corner_zero] using hrat
  obtain ⟨L,k,hk,hlim,hchart,hcomp⟩ := W.compact BottomAddress.corner j ⟨R,hR,hrat'⟩
  let A n t := bankRestriction p (F t) (BottomAddress.corner (k n)) (d j (BottomAddress.corner (k n)))
  have horder : ∀ x, (L i x).2 ≤ M*(L j x).2 := W.common_limit_corner_order hp i j j hij k hk.tendsto_atTop
    (fun _ ↦ BottomAddress.corner 0) (by simpa only [BottomAddress.append_corner_zero] using hlim)
  have hposL := W.common_limit_pos hp (BottomAddress.corner ∘ k) j hR (hk.tendsto_atTop.eventually hrat') hlim
  have hseam (x : Carpet) (hx : x.val 0 = 0) : (L i x).2 = (L j x).2 := by
    have h := (W.common_corner_limit_seam k j hlim x hx).2
    fin_cases i <;> fin_cases j <;> first | rfl | exact h | exact h.symm
  have hpos_seam (x : Carpet) (hx : x.val 0 = 0) (hy : 0 < x.val 1) : (L i x).2 < M*(L j x).2 := by
    rw [hseam x hx]
    exact lt_mul_of_one_lt_left (hposL j x hy) hM₁
  let x₀ := modelLeft ⟨1/2,by constructor <;> norm_num⟩
  have hx₀ : (L i x₀).2 < M*(L j x₀).2 := hpos_seam x₀ rfl (by change 0 < (1:ℝ)/2; norm_num)
  have hnonneg (x : Carpet) : 0 ≤ M*(L j x).2-1*(L i x).2 := by rw [one_mul]; exact sub_nonneg.mpr (horder x)
  have hpos_interior (x : Carpet) (hx : x ∈ gridCellInterior (cornerVertex 0)) : (L i x).2 < M*(L j x).2 := by
    apply (horder x).lt_of_ne
    intro he
    have hh := hcomp.interior j i hij.symm M 1 (zero_lt_one.trans hM₁) zero_lt_one hnonneg
      ⟨x,hx,by rw [one_mul,← he,sub_self]⟩ x₀
    rw [one_mul,sub_eq_zero] at hh
    exact hx₀.ne hh.symm
  let G := bankVoltageDifference p M (L j) (L i)
  have hG : Continuous G := (continuous_const.mul (hchart j).continuous.fst).sub (hchart i).continuous.fst
  have hG' : ¬ ∃ g : ℝ, ∀ x : Carpet, x.val 1 = 0 → G x = g := by
    intro ⟨g,hg⟩
    have hh := hcomp.bottom j i hij.symm M 1 (zero_lt_one.trans hM₁) zero_lt_one hnonneg
      ⟨g,by simpa only [Real.one_rpow,one_mul,G,bankVoltageDifference] using hg⟩ x₀
    rw [one_mul,sub_eq_zero] at hh
    exact hx₀.ne hh.symm
  obtain ⟨v,sign,hv₀,hv₁,_,hsign⟩ := exists_triadic_signed_increment hG hG' W.direction_sign
  let I := signedBottomIncrement v (fun x ↦ sign*G x) W.direction
  let J := signedBottomIncrement v (Prod.fst ∘ L j) W.direction
  let δ := I/(2*(|J|+1))
  have hδ : 0 < δ := div_pos hsign (by positivity)
  have hδJ : δ*J ≤ I/2 := by
    calc
      δ*J ≤ δ*(|J|+1) := mul_le_mul_of_nonneg_left ((le_abs_self J).trans (le_add_of_nonneg_right zero_le_one)) hδ.le
      _ = I/2 := by
        dsimp only [δ]
        field_simp [show |J|+1 ≠ 0 from (add_pos_of_nonneg_of_pos (abs_nonneg J) zero_lt_one).ne']
  have htG (x : Carpet) : Tendsto (fun n ↦ sign*bankVoltageDifference p M (A n j) (A n i) x) atTop (𝓝 (sign*G x)) :=
    (((continuous_fst.continuousAt.tendsto.comp ((hlim j).tendsto_at x)).const_mul _).sub
      (continuous_fst.continuousAt.tendsto.comp ((hlim i).tendsto_at x))).const_mul sign
  have htJ (x : Carpet) : Tendsto (fun n ↦ (A n j x).1) atTop (𝓝 (L j x).1) :=
    continuous_fst.continuousAt.tendsto.comp ((hlim j).tendsto_at x)
  have hstrict : 0 < I-δ*J := by change 0 < I at hsign; linarith only [hsign,hδJ]
  have hret : ∀ᶠ n in atTop, δ*signedBottomIncrement v (Prod.fst ∘ A n j) W.direction ≤
      signedBottomIncrement v (fun x ↦ sign*bankVoltageDifference p M (A n j) (A n i) x) W.direction := by
    have ht := (signedBottomIncrement_tendsto htG v W.direction).sub
      ((signedBottomIncrement_tendsto htJ v W.direction).const_mul δ)
    exact (ht.eventually_const_lt hstrict).mono (fun n hn ↦ (sub_pos.mp hn).le)
  obtain ⟨η,hη,hgap⟩ := W.eventually_descendant_gap hp i j hij k hk.tendsto_atTop hδ sign
  let K := {x : Carpet | x.val 1 = v.centerY ∧ x.val 0 ≤ v.centerX}
  have hK : IsCompact K := by
    let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
    exact ((isClosed_eq continuous_carpetCoordinates.snd continuous_const).inter
      (isClosed_le continuous_carpetCoordinates.fst continuous_const)).isCompact
  have htop : ∀ x ∈ K, (L i x).2 < M*(L j x).2 := by
    intro x hx
    have hx' : x.val 1 = v.centerY ∧ x.val 0 ≤ v.centerX := hx
    have hy : x.val 1 ∈ Ioo (0:ℝ) 1 := hx'.1.symm ▸ ⟨v.centerY_pos,v.centerY_lt_one⟩
    rcases (carpet_mem_unit x 0).1.eq_or_lt with he | he
    · exact hpos_seam x he.symm hy.1
    · exact hpos_interior x (mem_corner_interior_of_coordinates
        ⟨he,(hx'.2.trans v.centerX_mem_interval.2).trans_lt hv₁⟩ hy)
  obtain ⟨η',hη',htop'⟩ := eventually_uniform_bank_improvement hK
    (hchart i).continuous.snd (hchart j).continuous.snd
    (uniformContinuous_snd.comp_tendstoUniformly (hlim i))
    (uniformContinuous_snd.comp_tendstoUniformly (hlim j)) (zero_lt_one.trans hM₁) htop
  obtain ⟨n,hnret,hngap,hntop⟩ := (hret.and (hgap.and htop')).exists
  let a := BottomAddress.corner (k n)
  let m := M-min (min η η') ((M-1)/2)
  have hm₁ : 1 ≤ m := by
    have h := min_le_right (min η η') ((M-1)/2)
    dsimp only [m]
    linarith only [h,hM₁]
  have hmM : m < M :=
    sub_lt_self _ (lt_min (lt_min hη hη') (half_pos (sub_pos.mpr hM₁)))
  have hmη : M-η ≤ m := sub_le_sub_left ((min_le_left _ _).trans (min_le_left _ _)) _
  have hmη' : M-η' ≤ m := sub_le_sub_left ((min_le_left _ _).trans (min_le_right _ _)) _
  let H (x : Carpet) := m*(A n j x).2-(A n i x).2
  have hA (t : Fin 2) : Continuous (A n t) := by
    have h := (W.continuous t).comp (continuous_gridMapOnCarpet a.vertex)
    exact (h.fst.sub continuous_const |>.div_const _).prodMk (h.snd.div_const _)
  have hH : Continuous H := (continuous_const.mul (hA j).snd).sub (hA i).snd
  have hAnonneg (t : Fin 2) (x : Carpet) : 0 ≤ (A n t x).2 :=
    div_nonneg (W.stream_nonneg t _) (Real.rpow_nonneg (W.diameter_pos j _).le _)
  let P (u : BottomAddress) := δ*signedBottomIncrement u (Prod.fst ∘ A n j) W.direction ≤
    signedBottomIncrement u (fun x ↦ sign*bankVoltageDifference p M (A n j) (A n i) x) W.direction
  obtain ⟨w,hw₀,hw,hw'⟩ := BottomAddress.exists_nested v (P := P) hnret
    (fun u hu ↦ u.exists_child_retaining_increment _ _ W.direction δ hu)
  have hsub : ∀ x, ∃ E : Set Carpet, IsPreconnected E ∧ x ∈ E ∧
      (E ∩ gridPerimeterInCarpet (cornerVertex 0)).Nonempty ∧ ∀ y ∈ E, H y ≤ H x := by
    intro x
    simpa only [H,A,a,one_mul] using (W.common_limit_constant a j).sublevel j i hij.symm m 1
      (zero_lt_one.trans_le hm₁) zero_lt_one x
  have hb (x : Carpet) (hx : x.val 1 = 0) : H x = 0 := by
    have hh := congrArg Prod.snd (a.embed_coordinates x)
    change a.length*x.val 1 = (gridMapOnCarpet a.vertex x).val 1 at hh
    rw [hx,mul_zero] at hh
    change m*((F j (gridMapOnCarpet a.vertex x)).2/(d j a)^(p-1))-
      (F i (gridMapOnCarpet a.vertex x)).2/(d j a)^(p-1) = 0
    rw [W.bottom j _ hh.symm,W.bottom i _ hh.symm,zero_div,mul_zero,sub_zero]
  have hs (x : Carpet) (hx : x.val 0 = 0) : 0 ≤ H x := by
    have hh := (W.bankRestriction_corner_seam (k n) j x hx).2
    have he : (A n i x).2 = (A n j x).2 := by fin_cases i <;> fin_cases j <;> first | rfl | exact hh | exact hh.symm
    exact sub_nonneg.mpr (he.trans_le (le_mul_of_one_le_left (hAnonneg j x) hm₁))
  obtain ⟨r,hr,hcross⟩ := descending_bank_crosscut_nonneg H hH hsub hb hs w hw'
    (hw₀.symm ▸ hv₀) (hw₀.symm ▸ hv₁) (by
      intro x hy hx
      rw [hw₀] at hy hx
      exact sub_nonneg.mpr ((hntop x ⟨hy,hx⟩).trans (mul_le_mul_of_nonneg_right hmη' (hAnonneg j x)))) (by
      intro ℓ x hy hx
      obtain ⟨t,ht⟩ := hw' ℓ
      rw [ht] at hy hx
      obtain ⟨z,hz,rfl⟩ := (w ℓ).segment_preimage t hy hx
      exact sub_nonneg.mpr ((hngap (w ℓ) (hw ℓ) z hz).trans (mul_le_mul_of_nonneg_right hmη (hAnonneg j _))))
  let r' := min r 1*a.length
  have hr' : 0 < r' := mul_pos (lt_min hr zero_lt_one) a.length_pos
  have hbound : CornerUpperBound (Prod.snd ∘ F i) (Prod.snd ∘ F j) m := by
    refine ⟨r',hr',fun x hx hy ↦ ?_⟩
    let z := (x.val 0/a.length,x.val 1/a.length)
    have hz : z ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 := by
      exact ⟨⟨div_nonneg (carpet_mem_unit x 0).1 a.length_pos.le,
        ((div_le_iff₀ a.length_pos).mpr (by rw [one_mul]; exact hx.trans (mul_le_of_le_one_left a.length_pos.le (min_le_right _ _))))⟩,
        ⟨div_nonneg (carpet_mem_unit x 1).1 a.length_pos.le,
        ((div_le_iff₀ a.length_pos).mpr (by rw [one_mul]; exact hy.trans (mul_le_of_le_one_left a.length_pos.le (min_le_right _ _))))⟩⟩
    have he : carpetCoordinates x = a.embed z := by
      rw [BottomAddress.corner_embed]
      exact Prod.ext (mul_div_cancel₀ _ a.length_pos.ne').symm (mul_div_cancel₀ _ a.length_pos.ne').symm
    obtain ⟨y,hyz,rfl⟩ := a.exists_preimage_of_embed hz he
    have hx' : y.val 0 ≤ r := by
      have hh := congrArg Prod.fst hyz
      change y.val 0 = _ at hh
      rw [hh]
      exact (div_le_iff₀ a.length_pos).mpr (hx.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) a.length_pos.le))
    have hy' : y.val 1 ≤ r := by
      have hh := congrArg Prod.snd hyz
      change y.val 1 = _ at hh
      rw [hh]
      exact (div_le_iff₀ a.length_pos).mpr (hy.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) a.length_pos.le))
    have hh := sub_nonneg.mp (hcross y hx' hy')
    change (F i (gridMapOnCarpet a.vertex y)).2/(d j a)^(p-1) ≤
      m*((F j (gridMapOnCarpet a.vertex y)).2/(d j a)^(p-1)) at hh
    rw [← mul_div_assoc] at hh
    exact (div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos (W.diameter_pos j a) _)).mp hh
  exact hmM.not_ge (cornerUpperRatio_le_of_bound (W.seam_stream i j) (W.positive j) hbound)

theorem impossible (hp : 1 < p) : False := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  obtain ⟨R,hR,hrat⟩ := W.eventual_corner_diameter_ratios hp id tendsto_id (fun _ ↦ BottomAddress.corner 0)
  have hrat' : ∀ᶠ n in atTop, ∀ i i', d i (BottomAddress.corner n) ≤ R*d i' (BottomAddress.corner n) := by
    simpa only [id_eq,BottomAddress.append_corner_zero] using hrat
  obtain ⟨L,k,hk,hlim,hchart,hcomp⟩ := W.compact BottomAddress.corner 1 ⟨R,hR,hrat'⟩
  have horder (i j : Fin 2) (hij : i ≠ j) : ∀ x, (L i x).2 ≤ (L j x).2 := by
    simpa only [W.corner_ratio_eq_one hp i j hij,one_mul] using
      W.common_limit_corner_order hp i j 1 hij k hk.tendsto_atTop (fun _ ↦ BottomAddress.corner 0)
        (by simpa only [BottomAddress.append_corner_zero] using hlim)
  have hz (x : Carpet) : 1*(L 0 x).2-1*(L 1 x).2 = 0 := by
    rw [one_mul,one_mul,sub_eq_zero]
    exact le_antisymm (horder 0 1 h01 x) (horder 1 0 h01.symm x)
  have hc := hcomp.equality 0 1 h01 1 1 zero_lt_one zero_lt_one hz
  have he (x : Carpet) : (L 0 x).1 = (L 1 x).1 := by
    have h := hc x bankOrigin
    have ho₀ := common_limit_centered (BottomAddress.corner ∘ k) 1 hlim 0
    have ho₁ := common_limit_centered (BottomAddress.corner ∘ k) 1 hlim 1
    simpa only [Real.one_rpow,one_mul,ho₀,ho₁,sub_self,sub_eq_zero] using h
  have hFlat : ∃ t : ℝ, ∀ x ∈ range modelLeft, (L 0 x).1 = t := by
    refine ⟨0,fun x hx ↦ ?_⟩
    rw [range_modelLeft] at hx
    have h := (W.common_corner_limit_seam k 1 hlim x hx).1
    linarith only [h,he x]
  let : PreconnectedSpace UnitInterval := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hside := (hchart 0).light_voltage (range modelLeft)
    (isCompact_range modelLeft_continuous) (isPreconnected_range modelLeft_continuous) hFlat
  let s : UnitInterval := ⟨0,le_rfl,zero_le_one⟩
  let t : UnitInterval := ⟨1,zero_le_one,le_rfl⟩
  have h : s = t := modelLeft_injective (hside (mem_range_self s) (mem_range_self t))
  exact zero_ne_one (congrArg Subtype.val h)

end ReflectedBankFamily

end AttainmentCarpet
