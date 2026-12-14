module

public import AttainmentCarpet.BottomChartStrip
public import AttainmentCarpet.ColumnLogLimit
public import AttainmentCarpet.SlitColumnZeros

/-!
# A logarithmic column estimate down to the bottom

When the descended stream difference vanishes at the bottom, one may
first move the lower endpoint down at fixed regularization. The estimate
then forces a zero in the interior.
-/

public section

open Set Filter MeasureTheory
open scoped Topology

namespace AttainmentCarpet

theorem exists_interior_zero_of_bottom_column_bound {X : Type*} [MetricSpace X]
    {K O : Set X} (hK : IsCompact K) (hOK : O ⊆ K) {F : X → ℝ × ℝ} (hF : ContinuousOn F K)
    (H : X → ℝ) (hH : ContinuousOn H K) (G : ℝ × ℝ → ℝ)
    (hdesc : ∀ x ∈ O, G (F x) = H x) (hpos : ∀ x ∈ K, 0 ≤ H x)
    {a b η : ℝ} (hab : a < b) (hη : 0 < η) (hstrip : Icc a b ×ˢ Ioc 0 η ⊆ F '' O)
    (hzero : ∀ x ∈ K, F x ∈ Icc a b ×ˢ ({0} : Set ℝ) → H x = 0)
    (hcol : ∀ᵐ t : ℝ, ∃ M ≥ (0:ℝ), ∀ s v : ℝ,
      ({t} ×ˢ Icc s v) ⊆ Icc a b ×ˢ Ioc 0 η → s < v → ∀ m : ℕ,
        (Real.log (G (t,v)+1/((m:ℝ)+1))-Real.log (G (t,s)+1/((m:ℝ)+1)))^2 ≤ (v-s)*M) :
    ∃ x ∈ O, H x = 0 := by
  let bad : Set ℝ := {t | ¬ ∃ M ≥ (0:ℝ), ∀ s v : ℝ,
      ({t} ×ˢ Icc s v) ⊆ Icc a b ×ˢ Ioc 0 η → s < v → ∀ m : ℕ,
        (Real.log (G (t,v)+1/((m:ℝ)+1))-Real.log (G (t,s)+1/((m:ℝ)+1)))^2 ≤ (v-s)*M}
  have hbad : volume bad = 0 := ae_iff.mp hcol
  obtain ⟨t,ht,htB⟩ := exists_good_in_open_interval hbad hab
  obtain ⟨M,_,hM⟩ := not_not.mp htB
  have htI : t ∈ Icc a b := Ioo_subset_Icc_self ht
  have htop : (t,η) ∈ F '' O := hstrip ⟨htI,hη,le_rfl⟩
  obtain ⟨x,hx,hxF⟩ := htop
  have hGtop : G (t,η) = H x := by rw [← hxF]; exact hdesc x hx
  let s (n : ℕ) := η/((n:ℝ)+2)
  have hs₀ (n : ℕ) : 0 < s n := by dsimp [s]; positivity
  have hsη (n : ℕ) : s n < η := by
    change η/((n:ℝ)+2) < η
    apply (div_lt_iff₀ (by positivity)).mpr
    exact (mul_one η).symm.trans_lt (mul_lt_mul_of_pos_left (by linarith only [Nat.cast_nonneg (α := ℝ) n]) hη)
  have hsLim : Tendsto s atTop (𝓝 0) := by
    have h := (tendsto_const_div_atTop_nhds_zero_nat η).comp ((tendsto_add_atTop_iff_nat 2).mpr tendsto_id)
    apply h.congr
    intro n
    simp only [s,Function.comp_apply,id_eq,Nat.cast_add,Nat.cast_ofNat]
  have hG : Tendsto (fun n ↦ G (t,s n)) atTop (𝓝 0) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    obtain ⟨δ,hδ,hh⟩ := near_compact_fibre_value hK hF hH
      (z := (t,0)) (c := 0) (fun u hu he ↦ hzero u hu (he ▸ ⟨htI,rfl⟩)) hε
    filter_upwards [hsLim.eventually_lt_const hδ] with n hn
    have hz : (t,s n) ∈ F '' O := hstrip ⟨htI,hs₀ n,(hsη n).le⟩
    obtain ⟨u,hu,huF⟩ := hz
    have hdist : dist (F u) (t,0) ≤ δ := by
      rw [huF,Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,max_eq_right (abs_nonneg _),abs_of_pos (hs₀ n)]
      exact hn.le
    have he := hh u (hOK hu) hdist
    simpa only [Real.dist_eq,← huF,hdesc u hu] using he
  refine ⟨x,hx,?_⟩
  rw [← hGtop]
  apply eq_zero_of_reciprocal_regularized_log_sq_bound (C := η*M) (hGtop.symm ▸ hpos x (hOK hx))
  intro m
  let r := 1/((m:ℝ)+1)
  have hr : 0 < r := by dsimp [r]; positivity
  have hu : Tendsto (fun n ↦ G (t,s n)+r) atTop (𝓝 r) := by
    simpa only [zero_add] using hG.add_const r
  have hlog := (Real.continuousAt_log hr.ne').tendsto.comp hu
  have hl := (tendsto_const_nhds (x := Real.log (G (t,η)+r))).sub hlog |>.pow 2
  have hR : Tendsto (fun n ↦ (η-s n)*M) atTop (𝓝 (η*M)) := by
    simpa only [sub_zero] using (hsLim.const_sub η).mul_const M
  exact le_of_tendsto_of_tendsto hl hR (Eventually.of_forall (fun n ↦ hM (s n) η
    (by rintro ⟨u,v⟩ ⟨rfl,hv⟩; exact ⟨htI,(hs₀ n).trans_le hv.1,hv.2⟩) (hsη n) m))

end AttainmentCarpet
