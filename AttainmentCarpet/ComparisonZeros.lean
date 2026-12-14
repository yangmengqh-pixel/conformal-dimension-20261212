module

public import AttainmentCarpet.ZeroPropagation
public import AttainmentCarpet.LocalContinuum

/-!
# A zero in the interior forces the stream difference to vanish

The local column assertion and horizontal slits yield the classification
on open rectangles. A stopped sublevel continuum through a zero
supplies a nontrivial interval of abscissae by lightness.
-/

public section

open Set MeasureTheory

namespace AttainmentCarpet

theorem zero_on_open_model_of_column_types {X : Type*} [MetricSpace X]
    {K O : Set X} (hO : IsOpen O) (hOC : IsPreconnected O) (hOK : O ⊆ K)
    {F : X → ℝ × ℝ} (hF : ContinuousOn F K) (hΩ : IsOpen (F '' O))
    (H : X → ℝ) (G : ℝ × ℝ → ℝ) (hG : ContinuousOn G (F '' O))
    (hdesc : ∀ x ∈ O, G (F x) = H x) (hH : ∀ x ∈ K, 0 ≤ H x)
    (hlight : ∀ D : Set X, D ⊆ O → IsCompact D → IsPreconnected D →
      (∃ t : ℝ, ∀ x ∈ D, (F x).1 = t) → D.Subsingleton)
    (hsub : ∀ x ∈ O, ∃ C : Set X, IsCompact C ∧ IsPreconnected C ∧
      x ∈ C ∧ (C ∩ Oᶜ).Nonempty ∧ C ⊆ K ∧ ∀ y ∈ C, H y ≤ H x)
    (hcol : ∀ a b c d : ℝ, Icc a b ×ˢ Icc c d ⊆ F '' O →
      ∃ N : Set ℝ, volume N = 0 ∧
        ∀ t ∈ Ioo a b, t ∉ N → ∀ u ∈ Ioo c d, ∀ v ∈ Ioo c d,
          (G (t,u) = 0 ↔ G (t,v) = 0))
    (hslit : ∀ t c d : ℝ, c < d → (∀ s ∈ Ioo c d, (t,s) ∈ F '' O) →
      ∃ l r s : ℝ, t ∈ Ioo l r ∧ s ∈ Ioo c d ∧
        ∀ t' ∈ Ioo l r, (t',s) ∈ F '' O → G (t',s) = G (t,s))
    {x : X} (hx : x ∈ O) (hxH : H x = 0) : ∀ y ∈ O, H y = 0 := by
  obtain ⟨C,hC,hCC,hxC,⟨z,hzC,hzO⟩,hCK,hCsub⟩ := hsub x hx
  obtain ⟨r,hr,hball⟩ := Metric.isOpen_iff.mp hO x hx
  have hrz : r/2 < dist z x := (half_lt_self hr).trans_le (le_of_not_gt fun h ↦ hzO (hball h))
  obtain ⟨D,hD,hDC,hxD,hDsub,y,hyD,hySp⟩ :=
    exists_local_continuum_reaching_sphere hC hCC hxC hzC (half_pos hr) hrz
  have hDO : D ⊆ O := fun u hu ↦ hball
    (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp (hDsub hu).2).trans_lt (half_lt_self hr)))
  have hDzero (u : X) (hu : u ∈ D) : H u = 0 :=
    (hCsub u (hDsub hu).1).trans_eq hxH |>.antisymm (hH u (hOK (hDO hu)))
  have hxy : y ≠ x := by
    intro he
    have h := Metric.mem_sphere.mp hySp
    rw [he,dist_self] at h
    exact (half_pos hr).ne h
  have hnonflat : ∃ u ∈ D, (F u).1 ≠ (F x).1 := by
    by_contra! h
    exact hxy (hlight D hDO hD hDC ⟨(F x).1,h⟩ hyD hxD)
  obtain ⟨u,hu,hu'⟩ := hnonflat
  have hFu : ContinuousOn F D := hF.mono (hDO.trans hOK)
  let E := F '' D
  have hE : IsCompact E := hD.image_of_continuousOn hFu
  have hEO : E ⊆ F '' O := image_mono hDO
  have hEc : IsPreconnected E := hDC.image F hFu
  have hπ := (hEc.image Prod.fst continuous_fst.continuousOn).ordConnected
  have hπ₀ : (F x).1 ∈ Prod.fst '' E := mem_image_of_mem _ (mem_image_of_mem _ hxD)
  have hπ₁ : (F u).1 ∈ Prod.fst '' E := mem_image_of_mem _ (mem_image_of_mem _ hu)
  have hπI : Ioo (min (F x).1 (F u).1) (max (F x).1 (F u).1) ⊆ Prod.fst '' E := by
    rcases le_total (F x).1 (F u).1 with h | h
    · rw [min_eq_left h,max_eq_right h]
      exact Ioo_subset_Icc_self.trans (hπ.out hπ₀ hπ₁)
    · rw [min_eq_right h,max_eq_left h]
      exact Ioo_subset_Icc_self.trans (hπ.out hπ₁ hπ₀)
  have hπlt : min (F x).1 (F u).1 < max (F x).1 (F u).1 := by
    rcases lt_or_gt_of_ne hu' with h | h
    · rwa [min_eq_right h.le,max_eq_left h.le]
    · rwa [min_eq_left h.le,max_eq_right h.le]
  have hzE (v : ℝ × ℝ) (hv : v ∈ E) : G v = 0 := by
    obtain ⟨w,hw,rfl⟩ := hv
    exact (hdesc w (hDO hw)).trans (hDzero w hw)
  have hpatch (v : ℝ × ℝ) (hv : v ∈ F '' O) :
      ∃ R : Set (ℝ × ℝ), IsOpen R ∧ v ∈ R ∧ R ⊆ F '' O ∧
        ((∀ w ∈ R, G w = 0) ∨ ∃ N : Set ℝ, volume N = 0 ∧ ∀ w ∈ R, G w = 0 → w.1 ∈ N) := by
    obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp hΩ v hv
    let b := ρ/2
    have hb : 0 < b := half_pos hρ
    let Q := Icc (v.1-b) (v.1+b) ×ˢ Icc (v.2-b) (v.2+b)
    let R := Ioo (v.1-b) (v.1+b) ×ˢ Ioo (v.2-b) (v.2+b)
    have hQ : Q ⊆ F '' O := by
      rintro ⟨a,d⟩ ⟨ha,hd⟩
      apply hball
      rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
      change |a-v.1| < ρ ∧ |d-v.2| < ρ
      have hA : |a-v.1| ≤ b := abs_le.mpr ⟨by linarith only [ha.1],by linarith only [ha.2]⟩
      have hD : |d-v.2| ≤ b := abs_le.mpr ⟨by linarith only [hd.1],by linarith only [hd.2]⟩
      exact ⟨hA.trans_lt (half_lt_self hρ),hD.trans_lt (half_lt_self hρ)⟩
    have hR : R ⊆ F '' O := (prod_mono Ioo_subset_Icc_self Ioo_subset_Icc_self).trans hQ
    refine ⟨R,isOpen_Ioo.prod isOpen_Ioo,⟨⟨sub_lt_self _ hb,lt_add_of_pos_right _ hb⟩,
      ⟨sub_lt_self _ hb,lt_add_of_pos_right _ hb⟩⟩,hR,?_⟩
    obtain ⟨N,hN,hNcol⟩ := hcol _ _ _ _ hQ
    have hRslit (t : ℝ) (ht : t ∈ Ioo (v.1-b) (v.1+b)) :
        ∃ l r s : ℝ, t ∈ Ioo l r ∧ s ∈ Ioo (v.2-b) (v.2+b) ∧
          ∀ u ∈ Ioo l r, u ∈ Ioo (v.1-b) (v.1+b) → G (u,s) = G (t,s) := by
      obtain ⟨l,r,s,htr,hs,hh⟩ := hslit t (v.2-b) (v.2+b) (by linarith only [hb])
        (fun s hs ↦ hR ⟨ht,hs⟩)
      exact ⟨l,r,s,htr,hs,fun u hu hur ↦ hh u hu (hR ⟨hur,hs⟩)⟩
    rcases zero_on_rectangle_or_null_zero_projection G (hG.mono hR) hN hNcol hRslit with h | h
    · exact Or.inl h
    · exact Or.inr ⟨N,hN,h⟩
  have hzero := vanishes_of_local_null_projection_or_zero hΩ (hOC.image F (hF.mono hOK))
    hpatch hE hEO hzE hπlt hπI
  exact fun y hy ↦ (hdesc y hy).symm.trans (hzero (F y) (mem_image_of_mem _ hy))

end AttainmentCarpet
