module

public import AttainmentCarpet.BankGapTransfer

/-!
# Strict comparison on all descendants retaining an increment

For a fixed signed increment inequality, the improvement applies on
the interior rectangle of every eligible descendant. The subsequence
argument allows the additional depth to vary arbitrarily.
-/

public section

open Set Filter Function
open scoped Topology

namespace AttainmentCarpet

@[expose] noncomputable def bankInteriorRectangle : Set Carpet :=
  carpetCoordinates ⁻¹' (Icc (1/6:ℝ) (5/6) ×ˢ Icc (1/6:ℝ) (1/2))

theorem isCompact_bankInteriorRectangle : IsCompact bankInteriorRectangle := by
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  exact ((isClosed_Icc.prod isClosed_Icc).preimage continuous_carpetCoordinates).isCompact

theorem bankInteriorRectangle_subset :
    bankInteriorRectangle ⊆ gridCellInterior (cornerVertex 0) := by
  intro x hx
  have hx' : carpetCoordinates x ∈ Icc (1/6:ℝ) (5/6) ×ˢ Icc (1/6:ℝ) (1/2) := hx
  apply mem_corner_interior_of_coordinates
  · exact ⟨(by norm_num : (0:ℝ) < 1/6).trans_le hx'.1.1,hx'.1.2.trans_lt (by norm_num)⟩
  · exact ⟨(by norm_num : (0:ℝ) < 1/6).trans_le hx'.2.1,hx'.2.2.trans_lt (by norm_num)⟩

theorem BottomAddress.segment_preimage (w : BottomAddress) (i : Fin 3) {x : Carpet}
    (hy : x.val 1 ∈ Icc (w.child i).centerY w.centerY)
    (hx : x.val 0 = (w.child i).centerX+(w.centerX-(w.child i).centerX)*
      ((x.val 1-(w.child i).centerY)/(w.centerY-(w.child i).centerY))) :
    ∃ z ∈ bankInteriorRectangle, gridMapOnCarpet w.vertex z = x := by
  obtain ⟨z,hz,h⟩ := w.segment_in_parent_rectangle i hy
  rw [← hx] at h
  obtain ⟨y,hy',hyx⟩ := w.exists_preimage_of_embed
    (show z ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1 from
      (prod_mono (Icc_subset_Icc (by norm_num) (by norm_num)) (Icc_subset_Icc (by norm_num) (by norm_num))) hz) h.symm
  exact ⟨y,show carpetCoordinates y ∈ _ by rw [hy']; exact hz,hyx⟩

namespace ReflectedBankFamily

variable {p : ℝ} {F : Fin 2 → Carpet → ℝ × ℝ} {d : Fin 2 → BottomAddress → ℝ}
variable (W : ReflectedBankFamily p F d)

include W

theorem eventually_descendant_gap (hp : 1 < p) (i j : Fin 2) (hij : i ≠ j)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) {δ : ℝ} (hδ : 0 < δ) (sign : ℝ) :
    let M := cornerUpperRatio (Prod.snd ∘ F i) (Prod.snd ∘ F j)
    let A n t := bankRestriction p (F t) (BottomAddress.corner (k n)) (d j (BottomAddress.corner (k n)))
    ∃ η > (0:ℝ), ∀ᶠ n in atTop, ∀ v : BottomAddress,
      δ*signedBottomIncrement v (Prod.fst ∘ A n j) W.direction ≤
        signedBottomIncrement v (fun x ↦ sign*bankVoltageDifference p M (A n j) (A n i) x) W.direction →
      ∀ x ∈ bankInteriorRectangle,
        (A n i (gridMapOnCarpet v.vertex x)).2 ≤ (M-η)*(A n j (gridMapOnCarpet v.vertex x)).2 := by
  intro M A
  have hM : 1 ≤ M := one_le_cornerUpperRatio (W.seam_stream i j) (W.positive j) (W.exists_upper_bound hp i j hij)
  obtain ⟨c,C,hc,_,hinc⟩ := W.increment
  let Bad (n : ℕ) (η : ℝ) (v : BottomAddress) (x : Carpet) : Prop :=
    δ*signedBottomIncrement v (Prod.fst ∘ A n j) W.direction ≤
      signedBottomIncrement v (fun z ↦ sign*bankVoltageDifference p M (A n j) (A n i) z) W.direction ∧
      x ∈ bankInteriorRectangle ∧
      (M-η)*(A n j (gridMapOnCarpet v.vertex x)).2 < (A n i (gridMapOnCarpet v.vertex x)).2
  by_contra! h
  let r (n : ℕ) := 1/((n:ℝ)+1)
  have hr : ∀ n, 0 < r n := fun n ↦ by dsimp [r]; positivity
  have hr₀ : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hbad (n : ℕ) : ∃ ℓ ≥ n, ∃ v x, Bad ℓ (r n) v x := by
    have hh := h (r n) (hr n)
    rw [frequently_atTop] at hh
    obtain ⟨ℓ,hℓ,v,hv,x,hx,hbad⟩ := hh n
    exact ⟨ℓ,hℓ,v,x,hv,hx,hbad⟩
  choose ℓ hℓ v x hx using hbad
  have hℓ' : Tendsto ℓ atTop atTop := tendsto_atTop_mono hℓ tendsto_id
  let w n := (BottomAddress.corner (k (ℓ n))).append (v n)
  obtain ⟨R,hR,hrat⟩ := W.eventual_corner_diameter_ratios hp (k ∘ ℓ) (hk.comp hℓ') v
  obtain ⟨L,σ,hσ,hlim,hchart,hcomp⟩ := W.compact w j ⟨R,hR,hrat⟩
  let D n t := bankRestriction p (F t) (w (σ n)) (d j (w (σ n)))
  have horder := W.common_limit_corner_order hp i j j hij (k ∘ ℓ ∘ σ)
    (hk.comp (hℓ'.comp hσ.tendsto_atTop)) (v ∘ σ) hlim
  have hinc_D (n : ℕ) : δ*c ≤ signedBottomIncrement (BottomAddress.corner 0)
      (fun z ↦ sign*bankVoltageDifference p M (D n j) (D n i) z) W.direction := by
    let a := BottomAddress.corner (k (ℓ (σ n)))
    let v' := v (σ n)
    let w' := w (σ n)
    have hda := W.diameter_pos j a
    have hdw := W.diameter_pos j w'
    have h₀ := (hx (σ n)).1
    change δ*signedBottomIncrement v' (Prod.fst ∘ bankRestriction p (F j) a (d j a)) W.direction ≤
      signedBottomIncrement v' (fun z ↦ sign*bankVoltageDifference p M (bankRestriction p (F j) a (d j a))
        (bankRestriction p (F i) a (d j a)) z) W.direction at h₀
    rw [signedBottomIncrement_restrict,signedBottomIncrement_restrict_voltageDifference,← mul_div_assoc] at h₀
    have h₁ := (div_le_div_iff_of_pos_right hda).mp h₀
    change δ*signedBottomIncrement w' (Prod.fst ∘ F j) W.direction ≤
      signedBottomIncrement w' (fun z ↦ sign*bankVoltageDifference p M (F j) (F i) z) W.direction at h₁
    change δ*c ≤ signedBottomIncrement (BottomAddress.corner 0) (fun z ↦ sign*bankVoltageDifference p M
      (bankRestriction p (F j) w' (d j w')) (bankRestriction p (F i) w' (d j w')) z) W.direction
    rw [signedBottomIncrement_restrict_voltageDifference,BottomAddress.append_corner_zero]
    apply (le_div_iff₀ hdw).mpr
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hinc j w').1 hδ.le).trans h₁
  have ht (z : Carpet) : Tendsto (fun n ↦ sign*bankVoltageDifference p M (D n j) (D n i) z)
      atTop (𝓝 (sign*bankVoltageDifference p M (L j) (L i) z)) := by
    have t₁ := continuous_fst.continuousAt.tendsto.comp ((hlim j).tendsto_at z)
    have t₂ := continuous_fst.continuousAt.tendsto.comp ((hlim i).tendsto_at z)
    exact ((t₁.const_mul _).sub t₂).const_mul sign
  have hinc_L : δ*c ≤ _ := ge_of_tendsto (signedBottomIncrement_tendsto ht (BottomAddress.corner 0) W.direction)
    (Eventually.of_forall hinc_D)
  have hstrict (z : Carpet) (hz : z ∈ bankInteriorRectangle) : (L i z).2 < M*(L j z).2 := by
    refine (horder z).lt_of_ne (fun he ↦ ?_)
    have hzero := hcomp.interior j i hij.symm M 1 (zero_lt_one.trans_le hM) zero_lt_one
      (fun z ↦ by rw [one_mul]; exact sub_nonneg.mpr (horder z))
      ⟨z,bankInteriorRectangle_subset hz,by rw [one_mul,← he,sub_self]⟩
    have heq := hcomp.equality j i hij.symm M 1 (zero_lt_one.trans_le hM) zero_lt_one hzero
      (bottomPoint (BottomAddress.corner 0).right) (bottomPoint (BottomAddress.corner 0).left)
    have he' : bankVoltageDifference p M (L j) (L i) (bottomPoint (BottomAddress.corner 0).right) =
        bankVoltageDifference p M (L j) (L i) (bottomPoint (BottomAddress.corner 0).left) := by
      simpa only [Real.one_rpow,one_mul,bankVoltageDifference] using heq
    have hg : signedBottomIncrement (BottomAddress.corner 0)
        (fun z ↦ sign*bankVoltageDifference p M (L j) (L i) z) W.direction = 0 := by
      simp only [signedBottomIncrement,BottomAddress.increment,bottomTrace,Function.comp_apply,he',sub_self,mul_zero]
    have hpos : 0 < δ*c := mul_pos hδ hc
    exact (not_le_of_gt hpos) (hinc_L.trans_eq hg)
  obtain ⟨η,hη,himprove⟩ := eventually_uniform_bank_improvement isCompact_bankInteriorRectangle
    (hchart i).continuous.snd (hchart j).continuous.snd
    (uniformContinuous_snd.comp_tendstoUniformly (hlim i))
    (uniformContinuous_snd.comp_tendstoUniformly (hlim j))
    (zero_lt_one.trans_le hM) hstrict
  have hr' := (hr₀.comp hσ.tendsto_atTop).eventually_lt_const hη
  obtain ⟨n,hn,hrn⟩ := (himprove.and hr').exists
  let z := x (σ n)
  have hz : z ∈ bankInteriorRectangle := (hx (σ n)).2.1
  have hh := hn z hz
  have hfail := (hx (σ n)).2.2
  have hDj : 0 ≤ (D n j z).2 :=
    div_nonneg (W.stream_nonneg j _) (Real.rpow_nonneg (W.diameter_pos j _).le _)
  have hbadD : (M-r (σ n))*(D n j z).2 < (D n i z).2 := by
    have hp₁ := Real.rpow_pos_of_pos (W.diameter_pos j (BottomAddress.corner (k (ℓ (σ n))))) (p-1)
    have hp₂ := Real.rpow_pos_of_pos (W.diameter_pos j (w (σ n))) (p-1)
    let u := BottomAddress.corner (k (ℓ (σ n)))
    let y := gridMapOnCarpet u.vertex (gridMapOnCarpet (v (σ n)).vertex z)
    change (M-r (σ n))*((F j y).2/(d j u)^(p-1)) < (F i y).2/(d j u)^(p-1) at hfail
    rw [← mul_div_assoc] at hfail
    have hraw := (div_lt_div_iff_of_pos_right hp₁).mp hfail
    change (M-r (σ n))*((F j (gridMapOnCarpet (w (σ n)).vertex z)).2/(d j (w (σ n)))^(p-1)) <
      (F i (gridMapOnCarpet (w (σ n)).vertex z)).2/(d j (w (σ n)))^(p-1)
    dsimp only [w]
    rw [← mul_div_assoc,BottomAddress.map_append]
    exact div_lt_div_of_pos_right hraw hp₂
  exact (not_lt_of_ge hh) ((mul_le_mul_of_nonneg_right (sub_le_sub_left hrn.le M) hDj).trans_lt hbadD)

end ReflectedBankFamily

end AttainmentCarpet
