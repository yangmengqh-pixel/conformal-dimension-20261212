module

public import AttainmentCarpet.ReflectedBankFamily

/-!
# Common limits on descendants of shrinking corner cells

A comparison at the top vertex bounds the ratio of the physical
diameters. The resulting limit obeys the optimal corner inequality.
-/

public section

open Set Filter Function
open scoped Topology

namespace AttainmentCarpet

namespace ReflectedBankFamily

variable {p : ℝ} {F : Fin 2 → Carpet → ℝ × ℝ} {d : Fin 2 → BottomAddress → ℝ}
variable (W : ReflectedBankFamily p F d)

include W

theorem eventual_corner_diameter_ratios (hp : 1 < p)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (w : ℕ → BottomAddress) :
    let v n := (BottomAddress.corner (k n)).append (w n)
    ∃ R > (0:ℝ), ∀ᶠ n in atTop, ∀ i j, d i (v n) ≤ R*d j (v n) := by
  intro v
  obtain ⟨B,hB⟩ := W.exists_upper_bound hp 0 1 (by decide)
  obtain ⟨B',hB'⟩ := W.exists_upper_bound hp 1 0 (by decide)
  obtain ⟨r,hr,h⟩ := hB
  obtain ⟨r',hr',h'⟩ := hB'
  obtain ⟨a,b,ha,hb,hheight⟩ := W.height 1 zero_lt_one
  let C := max B B'
  have hC : 1 ≤ C := (one_le_cornerUpperBound (W.seam_stream 0 1) (W.positive 1) ⟨r,hr,h⟩).trans (le_max_left _ _)
  let R := max 1 ((C*b/a)^(p-1)⁻¹)
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨R,hR,?_⟩
  filter_upwards [BottomAddress.eventually_append_corner_near k hk w r hr,
    BottomAddress.eventually_append_corner_near k hk w r' hr'] with n hn hn' i j
  let z := modelLeft ⟨1,zero_le_one,le_rfl⟩
  let x := gridMapOnCarpet (v n).vertex z
  have hh (t : Fin 2) : a*(d t (v n))^(p-1) ≤ (F t x).2 ∧ (F t x).2 ≤ b*(d t (v n))^(p-1) := by
    have H := hheight t (v n) z le_rfl
    have hd := Real.rpow_pos_of_pos (W.diameter_pos t (v n)) (p-1)
    exact ⟨(le_div_iff₀ hd).mp H.1,(div_le_iff₀ hd).mp H.2⟩
  have hcomp : (F i x).2 ≤ C*(F j x).2 := by
    fin_cases i <;> fin_cases j
    · exact le_mul_of_one_le_left (W.stream_nonneg _ _) hC
    · exact (h x (hn z).1 (hn z).2).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (W.stream_nonneg _ _))
    · exact (h' x (hn' z).1 (hn' z).2).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (W.stream_nonneg _ _))
    · exact le_mul_of_one_le_left (W.stream_nonneg _ _) hC
  have hCb : 0 ≤ C*b/a := div_nonneg (mul_nonneg (zero_le_one.trans hC) hb.le) ha.le
  have hpw : (d i (v n))^(p-1) ≤ (C*b/a)*(d j (v n))^(p-1) := by
    have h := (hh i).1.trans (hcomp.trans (mul_le_mul_of_nonneg_left (hh j).2 (zero_le_one.trans hC)))
    apply (mul_le_mul_iff_of_pos_left ha).mp
    convert h using 1
    field_simp [ha.ne']
  have hRpow : C*b/a ≤ R^(p-1) :=
    (Real.rpow_inv_le_iff_of_pos hCb hR.le (sub_pos.mpr hp)).mp (le_max_right _ _)
  apply (Real.rpow_le_rpow_iff (W.diameter_pos i _).le (mul_pos hR (W.diameter_pos j _)).le (sub_pos.mpr hp)).mp
  rw [Real.mul_rpow hR.le (W.diameter_pos j _).le]
  exact hpw.trans (mul_le_mul_of_nonneg_right hRpow (Real.rpow_nonneg (W.diameter_pos j _).le _))

theorem common_limit_pos (hp : 1 < p) (w : ℕ → BottomAddress) (j : Fin 2) {R : ℝ} (hR : 0 < R)
    (hr : ∀ᶠ n in atTop, ∀ i i', d i (w n) ≤ R*d i' (w n))
    {L : Fin 2 → Carpet → ℝ × ℝ}
    (hL : ∀ i, TendstoUniformly (fun n ↦ bankRestriction p (F i) (w n) (d j (w n))) (L i) atTop)
    (i : Fin 2) (x : Carpet) (hx : 0 < x.val 1) :
    0 < (L i x).2 := by
  obtain ⟨a,_,ha,_,hheight⟩ := W.height (x.val 1) hx
  have hpw : 0 < R^(p-1) := Real.rpow_pos_of_pos hR _
  refine (div_pos ha hpw).trans_le (ge_of_tendsto
    (continuous_snd.continuousAt.tendsto.comp ((hL i).tendsto_at x)) ?_)
  filter_upwards [hr] with n hn
  let w' := w n
  have hd : 0 < (d j w')^(p-1) := Real.rpow_pos_of_pos (W.diameter_pos j _) _
  have hdi : 0 < (d i w')^(p-1) := Real.rpow_pos_of_pos (W.diameter_pos i _) _
  have hh : a*(d i w')^(p-1) ≤ (F i (gridMapOnCarpet w'.vertex x)).2 := (le_div_iff₀ hdi).mp (hheight i w' x le_rfl).1
  have hj : (d j w')^(p-1) ≤ R^(p-1)*(d i w')^(p-1) := by
    rw [← Real.mul_rpow hR.le (W.diameter_pos i _).le]
    exact Real.rpow_le_rpow (W.diameter_pos j _).le (hn j i) (sub_pos.mpr hp).le
  apply (le_div_iff₀ hd).mpr
  exact (mul_le_mul_of_nonneg_left hj (div_pos ha hpw).le).trans (by
    rw [← mul_assoc,div_mul_cancel₀ _ hpw.ne']
    exact hh)

omit W in
theorem common_limit_centered (w : ℕ → BottomAddress) (j : Fin 2) {L : Fin 2 → Carpet → ℝ × ℝ}
    (hL : ∀ i, TendstoUniformly (fun n ↦ bankRestriction p (F i) (w n) (d j (w n))) (L i) atTop)
    (i : Fin 2) : (L i bankOrigin).1 = 0 := by
  have h := continuous_fst.continuousAt.tendsto.comp ((hL i).tendsto_at bankOrigin)
  have he (n : ℕ) : (bankRestriction p (F i) (w n) (d j (w n)) bankOrigin).1 = 0 := by
    simp [bankRestriction]
  exact tendsto_nhds_unique (by simpa only [Function.comp_def,he] using h) tendsto_const_nhds

theorem bankRestriction_corner_seam (n : ℕ) (j : Fin 2) (x : Carpet) (hx : x.val 0 = 0) :
    let w := BottomAddress.corner n
    let A i := bankRestriction p (F i) w (d j w) x
    (A 0).1 = -(A 1).1 ∧ (A 0).2 = (A 1).2 := by
  intro w A
  have h : (gridMapOnCarpet w.vertex x).val 0 = 0 := by
    have hh := congrArg Prod.fst (w.embed_coordinates x)
    change _ = (gridMapOnCarpet w.vertex x).val 0 at hh
    rw [BottomAddress.corner_embed,hx,mul_zero] at hh
    exact hh.symm
  have ho : gridMapOnCarpet w.vertex bankOrigin = bankOrigin := by
    rw [← bottomPoint_zero,w.map_left,BottomAddress.corner_left]
  have hs := W.seam _ h
  simp only [A,bankRestriction,ho,W.centered,Prod.fst_zero,sub_zero,hs.1,hs.2,neg_div]
  trivial

theorem common_corner_limit_seam (k : ℕ → ℕ) (j : Fin 2) {L : Fin 2 → Carpet → ℝ × ℝ}
    (hL : ∀ i, TendstoUniformly (fun n ↦ bankRestriction p (F i) (BottomAddress.corner (k n))
      (d j (BottomAddress.corner (k n)))) (L i) atTop) (x : Carpet) (hx : x.val 0 = 0) :
    (L 0 x).1 = -(L 1 x).1 ∧ (L 0 x).2 = (L 1 x).2 := by
  have h₀ := (hL 0).tendsto_at x
  have h₁ := (hL 1).tendsto_at x
  have h₀f := continuous_fst.continuousAt.tendsto.comp h₀
  have h₁f := (continuous_fst.continuousAt.tendsto.comp h₁).neg
  have h₀s := continuous_snd.continuousAt.tendsto.comp h₀
  have h₁s := continuous_snd.continuousAt.tendsto.comp h₁
  exact ⟨tendsto_nhds_unique_of_eventuallyEq h₀f h₁f
    (Eventually.of_forall (fun n ↦ (W.bankRestriction_corner_seam (k n) j x hx).1)),
    tendsto_nhds_unique_of_eventuallyEq h₀s h₁s
    (Eventually.of_forall (fun n ↦ (W.bankRestriction_corner_seam (k n) j x hx).2))⟩

theorem common_limit_corner_order (hp : 1 < p) (i j q : Fin 2) (hij : i ≠ j)
    (k : ℕ → ℕ) (hk : Tendsto k atTop atTop) (w : ℕ → BottomAddress)
    {L : Fin 2 → Carpet → ℝ × ℝ}
    (hL : ∀ t, TendstoUniformly (fun n ↦
      let v := (BottomAddress.corner (k n)).append (w n)
      bankRestriction p (F t) v (d q v)) (L t) atTop) :
    ∀ x, (L i x).2 ≤ cornerUpperRatio (Prod.snd ∘ F i) (Prod.snd ∘ F j)*(L j x).2 := by
  let v n := (BottomAddress.corner (k n)).append (w n)
  apply corner_stream_limit_nonneg (fun n ↦ gridMapOnCarpet (v n).vertex) (fun n ↦ (d q (v n))^(p-1))
    (fun n ↦ Real.rpow_pos_of_pos (W.diameter_pos q _) _) (BottomAddress.eventually_append_corner_near k hk w)
    (fun ε hε ↦ cornerUpperBound_of_lt (W.stream_nonneg j) (W.exists_upper_bound hp i j hij) (lt_add_of_pos_right _ hε))
    (uniformContinuous_snd.comp_tendstoUniformly (hL i))
    (uniformContinuous_snd.comp_tendstoUniformly (hL j))

end ReflectedBankFamily

end AttainmentCarpet
