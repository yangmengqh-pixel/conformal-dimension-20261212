module

public import AttainmentCarpet.ColumnEndpointLimits
import Mathlib.Topology.MetricSpace.Thickening

/-!
# An open-image strip above a singleton bottom interval

A compact part of the bottom image has a collar that misses the
other boundary images. Connectedness fills the part of the collar
above the bottom. Its full preimage remains in the cutoff region.
-/

public section

open Set

namespace AttainmentCarpet

theorem exists_strip_above_chart_bottom {X : Type*} [MetricSpace X]
    {K O W B : Set X} (hK : IsCompact K) (hOK : O ⊆ K) (hdense : K ⊆ closure O)
    {F : X → ℝ × ℝ} (hF : ContinuousOn F K) (hΩ : IsOpen (F '' O))
    (hpos : ∀ x ∈ O, 0 < (F x).2)
    (hB : IsCompact B) (hBK : B ⊆ K)
    (hdiff : ∀ x ∈ K, x ∉ O → x ∈ B ∨ (F x).2 = 0)
    (hW : IsOpen W)
    {a b : ℝ} (hab : a < b)
    (hbottom : Icc a b ×ˢ ({0} : Set ℝ) ⊆ F '' K)
    (hsep : Disjoint (Icc a b ×ˢ ({0} : Set ℝ)) (F '' B))
    (hWbot : ∀ x ∈ K, F x ∈ Icc a b ×ˢ ({0} : Set ℝ) → x ∈ W) :
    ∃ η > (0:ℝ), (Icc a b ×ˢ Ioc 0 η) ⊆ F '' O ∧
      ∀ x ∈ K, F x ∈ Icc a b ×ˢ Icc 0 η → x ∈ W := by
  let L : Set (ℝ × ℝ) := Icc a b ×ˢ {0}
  have hL : IsCompact L := isCompact_Icc.prod isCompact_singleton
  let V := (F '' B ∪ F '' (K ∩ Wᶜ))ᶜ
  have hK' : IsCompact (K ∩ Wᶜ) := hK.inter_right hW.isClosed_compl
  have hV : IsOpen V := ((hB.image_of_continuousOn (hF.mono hBK)).isClosed.union
    (hK'.image_of_continuousOn (hF.mono inter_subset_left)).isClosed).isOpen_compl
  have hLV : L ⊆ V := by
    intro z hz h
    rcases h with h | ⟨x,⟨hx,hxW⟩,rfl⟩
    · exact Set.disjoint_left.mp hsep hz h
    · exact hxW (hWbot x hx hz)
  obtain ⟨η,hη,hηV⟩ := hL.exists_cthickening_subset_open hV hLV
  have hstrip : Icc a b ×ˢ Icc 0 η ⊆ V := by
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    apply hηV
    have hmem : (t,0) ∈ L := ⟨ht,rfl⟩
    apply Metric.mem_cthickening_of_dist_le _ (t,0) η L hmem
    simp only [Prod.dist_eq,dist_self,Real.dist_eq,sub_zero,max_eq_right (abs_nonneg s)]
    exact (abs_of_nonneg hs.1).trans_le hs.2
  let R : Set (ℝ × ℝ) := Icc a b ×ˢ Ioc 0 η
  have hcover : R ⊆ (F '' O) ∪ (F '' K)ᶜ := by
    intro z hz
    by_cases hzK : z ∈ F '' K
    · obtain ⟨x,hx,rfl⟩ := hzK
      left
      by_cases hxO : x ∈ O
      · exact mem_image_of_mem _ hxO
      · rcases hdiff x hx hxO with hB' | he
        · exact False.elim (hstrip ⟨hz.1,hz.2.1.le,hz.2.2⟩ (Or.inl (mem_image_of_mem _ hB')))
        · exact False.elim (hz.2.1.ne' he)
    · exact Or.inr hzK
  let t₀ := (a+b)/2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by dsimp [t₀]; linarith only [hab],by dsimp [t₀]; linarith only [hab]⟩
  obtain ⟨x,hx,hxF⟩ := hbottom (show (t₀,0) ∈ L from ⟨Ioo_subset_Icc_self ht₀,rfl⟩)
  let U := Ioo a b ×ˢ Iio η
  have hU : IsOpen U := isOpen_Ioo.prod isOpen_Iio
  have hxU : F x ∈ U := by rw [hxF]; exact ⟨ht₀,hη⟩
  have hxCL : F x ∈ closure (F '' O) := by
    have hFx := hF x hx
    apply (hFx.mono (show O ⊆ K from hOK)).mem_closure_image (hdense hx)
  obtain ⟨w,hw,hwΩ⟩ := mem_closure_iff_nhds.mp hxCL U (hU.mem_nhds hxU)
  obtain ⟨y,hy,rfl⟩ := hwΩ
  have hwR : F y ∈ R := ⟨Ioo_subset_Icc_self hw.1,hpos y hy,hw.2.le⟩
  have hconn : IsPreconnected R := isPreconnected_Icc.prod isPreconnected_Ioc
  have hdis : Disjoint (F '' O) (F '' K)ᶜ :=
    Set.disjoint_left.mpr fun _ hz hzc ↦ hzc (image_mono hOK hz)
  refine ⟨η,hη,?_,?_⟩
  · rcases hconn.subset_or_subset hΩ (hK.image_of_continuousOn hF).isClosed.isOpen_compl hdis hcover with h | h
    · exact h
    · exact False.elim (h hwR (mem_image_of_mem _ (hOK hy)))
  · intro x hx hxF
    by_contra hxW
    exact hstrip hxF (Or.inr (mem_image_of_mem _ ⟨hx,hxW⟩))

end AttainmentCarpet
