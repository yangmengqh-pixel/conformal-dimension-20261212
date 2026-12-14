module

public import AttainmentCarpet.BankCornerLimits

/-!
# Transferring strict comparison and signed increments

A compact interior rectangle has a uniform strict stream inequality.
On a descendant, additive voltage centers cancel from every increment,
and the common positive stream scale preserves an inequality.
-/

public section

open Set Filter Function
open scoped Topology

namespace AttainmentCarpet

theorem eventually_uniform_bank_improvement {K : Set Carpet} (hK : IsCompact K)
    {S T : Carpet → ℝ} {Sₙ Tₙ : ℕ → Carpet → ℝ}
    (hS : Continuous S) (hT : Continuous T)
    (hSₙ : TendstoUniformly Sₙ S atTop) (hTₙ : TendstoUniformly Tₙ T atTop)
    {M : ℝ} (hM : 0 < M) (hstrict : ∀ x ∈ K, S x < M*T x) :
    ∃ η > (0:ℝ), ∀ᶠ n in atTop, ∀ x ∈ K, Sₙ n x ≤ (M-η)*Tₙ n x := by
  rcases K.eq_empty_or_nonempty with h | h
  · exact ⟨1,zero_lt_one,Eventually.of_forall (fun n x hx ↦ False.elim (by rwa [h] at hx))⟩
  let H (x : Carpet) := M*T x-S x
  have hH : Continuous H := (continuous_const.mul hT).sub hS
  obtain ⟨x,hx,hmin⟩ := hK.exists_isMinOn h hH.continuousOn
  obtain ⟨y,hy,hmax⟩ := hK.exists_isMaxOn h hT.continuousOn
  let m := H x
  have hm : 0 < m := sub_pos.mpr (hstrict x hx)
  let B := max 1 (T y+1)
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  let η := m/(2*B)
  have hη : 0 < η := div_pos hm (mul_pos zero_lt_two hB)
  have he := div_pos hm (mul_pos (by norm_num : (0:ℝ) < 4) (add_pos hM zero_lt_one))
  refine ⟨η,hη,?_⟩
  filter_upwards [Metric.tendstoUniformly_iff.mp hSₙ (m/4) (by linarith only [hm]),
    Metric.tendstoUniformly_iff.mp hTₙ (m/(4*(M+1))) he,
    Metric.tendstoUniformly_iff.mp hTₙ 1 zero_lt_one] with n hn hm' h₁ z hz
  have ha := hn z
  have hb := hm' z
  have hc := h₁ z
  simp only [Real.dist_eq,abs_lt] at ha hb hc
  have hmin' : m ≤ M*T z-S z := hmin hz
  have hmax' : T z ≤ T y := hmax hz
  have hB' : Tₙ n z ≤ B := (show Tₙ n z ≤ T y+1 by linarith only [hc.1,hmax']).trans (le_max_right _ _)
  have hq : M*(m/(4*(M+1))) ≤ m/4 := by
    calc
      M*(m/(4*(M+1))) ≤ (M+1)*(m/(4*(M+1))) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) he.le
      _ = m/4 := by field_simp [show M+1 ≠ 0 from (add_pos hM zero_lt_one).ne']
  have hb' := mul_lt_mul_of_pos_left hb.2 hM
  have hηB : η*B = m/2 := by dsimp [η]; field_simp [hB.ne']
  have hηz : η*Tₙ n z ≤ m/2 := (mul_le_mul_of_nonneg_left hB' hη.le).trans_eq hηB
  rw [mul_sub] at hb'
  rw [sub_mul]
  linarith only [ha.1,hb',hmin',hq,hηz]

@[expose] noncomputable def bankVoltageDifference (p M : ℝ) (A B : Carpet → ℝ × ℝ)
    (x : Carpet) : ℝ := M^(p/(p-1)-1)*(A x).1-(B x).1

@[expose] noncomputable def signedBottomIncrement (w : BottomAddress) (u : Carpet → ℝ) (ι : ℝ) : ℝ :=
  w.increment (bottomTrace u) ι

theorem signedBottomIncrement_endpoints (w : BottomAddress) (u : Carpet → ℝ) (ι : ℝ) :
    signedBottomIncrement w u ι =
      ι*(u (gridMapOnCarpet w.vertex (bottomPoint 1))-u (gridMapOnCarpet w.vertex (bottomPoint 0))) := by
  rw [w.map_left,w.map_right]
  rfl

theorem signedBottomIncrement_tendsto {uₙ : ℕ → Carpet → ℝ} {u : Carpet → ℝ}
    (hu : ∀ x, Tendsto (fun n ↦ uₙ n x) atTop (𝓝 (u x))) (w : BottomAddress) (ι : ℝ) :
    Tendsto (fun n ↦ signedBottomIncrement w (uₙ n) ι) atTop (𝓝 (signedBottomIncrement w u ι)) :=
  ((hu (bottomPoint w.right)).sub (hu (bottomPoint w.left))).const_mul ι

theorem exists_triadic_signed_increment {u : Carpet → ℝ} (hu : Continuous u)
    (hne : ¬ ∃ g : ℝ, ∀ x : Carpet, x.val 1 = 0 → u x = g) {ι : ℝ}
    (hι : ι = 1 ∨ ι = -1) :
    ∃ (w : BottomAddress) (sign : ℝ), 0 < w.left ∧ w.right < 1 ∧
      (sign = 1 ∨ sign = -1) ∧ 0 < signedBottomIncrement w (fun x ↦ sign*u x) ι := by
  have hne' : ∃ t ∈ Icc (0:ℝ) 1, ∃ s ∈ Icc (0:ℝ) 1, bottomTrace u t ≠ bottomTrace u s := by
    by_contra! h
    apply hne
    refine ⟨u (bottomPoint 0),fun x hx ↦ ?_⟩
    rw [← bottomPoint_eq_of_y_zero hx]
    exact h _ (carpet_mem_unit x 0) _ ⟨le_rfl,zero_le_one⟩
  obtain ⟨w,hleft,hright,h⟩ := exists_triadic_bottom_nonzero_increment _
    (hu.comp bottomPoint_continuous).continuousOn hne'
  let a := signedBottomIncrement w u ι
  have ha : a ≠ 0 := mul_ne_zero (by rcases hι with h | h <;> simp [h]) (sub_ne_zero.mpr h.symm)
  rcases lt_or_gt_of_ne ha with h | h
  · refine ⟨w,-1,hleft,hright,Or.inr rfl,?_⟩
    change 0 < ι*(-1*u (bottomPoint w.right)- -1*u (bottomPoint w.left))
    change ι*(u (bottomPoint w.right)-u (bottomPoint w.left)) < 0 at h
    linarith only [h]
  · exact ⟨w,1,hleft,hright,Or.inl rfl,by simpa only [signedBottomIncrement,BottomAddress.increment,
      bottomTrace,Function.comp_apply,one_mul,a] using h⟩

theorem BottomAddress.map_append (w v : BottomAddress) (x : Carpet) :
    gridMapOnCarpet (w.append v).vertex x = gridMapOnCarpet w.vertex (gridMapOnCarpet v.vertex x) := by
  exact (congrArg (fun u : Vertex (w.depth+v.depth) ↦ gridMapOnCarpet u x) (vertex_append w v)).trans
    (gridMapOnCarpet_subcellVertex _ _ x)

theorem signedBottomIncrement_restrict (p : ℝ) (F : Carpet → ℝ × ℝ) (w v : BottomAddress)
    (d ι : ℝ) :
    signedBottomIncrement v (Prod.fst ∘ bankRestriction p F w d) ι =
      signedBottomIncrement (w.append v) (Prod.fst ∘ F) ι / d := by
  rw [signedBottomIncrement_endpoints,signedBottomIncrement_endpoints,w.map_append,w.map_append]
  dsimp only [Function.comp_apply,bankRestriction]
  rw [← sub_div,sub_sub_sub_cancel_right,← mul_div_assoc]

theorem signedBottomIncrement_sub (w : BottomAddress) (u v : Carpet → ℝ) (a ι : ℝ) :
    signedBottomIncrement w (fun x ↦ a*u x-v x) ι =
      a*signedBottomIncrement w u ι-signedBottomIncrement w v ι := by
  simp only [signedBottomIncrement,BottomAddress.increment,bottomTrace,Function.comp_apply]
  ring

theorem signedBottomIncrement_mul (w : BottomAddress) (u : Carpet → ℝ) (a ι : ℝ) :
    signedBottomIncrement w (fun x ↦ a*u x) ι = a*signedBottomIncrement w u ι := by
  simp only [signedBottomIncrement,BottomAddress.increment,bottomTrace,Function.comp_apply]
  ring

theorem signedBottomIncrement_restrict_voltageDifference (p M sign ι : ℝ) (A B : Carpet → ℝ × ℝ)
    (w v : BottomAddress) (d : ℝ) :
    signedBottomIncrement v (fun x ↦ sign*bankVoltageDifference p M (bankRestriction p A w d)
      (bankRestriction p B w d) x) ι =
      signedBottomIncrement (w.append v) (fun x ↦ sign*bankVoltageDifference p M A B x) ι / d := by
  simp only [bankVoltageDifference,signedBottomIncrement_mul,signedBottomIncrement_sub]
  change sign*(M^(p/(p-1)-1)*signedBottomIncrement v (Prod.fst ∘ bankRestriction p A w d) ι-
    signedBottomIncrement v (Prod.fst ∘ bankRestriction p B w d) ι) =
    sign*(M^(p/(p-1)-1)*signedBottomIncrement (w.append v) (Prod.fst ∘ A) ι-
    signedBottomIncrement (w.append v) (Prod.fst ∘ B) ι)/d
  rw [signedBottomIncrement_restrict,signedBottomIncrement_restrict,div_eq_mul_inv,div_eq_mul_inv,div_eq_mul_inv]
  ring

theorem BottomAddress.append_corner_zero (w : BottomAddress) : w.append (corner 0) = w := by
  cases w
  simp [corner,append]

end AttainmentCarpet
