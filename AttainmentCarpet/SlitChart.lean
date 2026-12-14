module

public import AttainmentCarpet.LocalModelChart

/-!
# Descent through the chart and slit intersections

Compactness makes a fibre-constant function continuous on the local
image. A vertical segment without a slit interior would give a
nondegenerate continuum of constant voltage.
-/

public section

open Function Set

namespace AttainmentCarpet

theorem exists_continuous_descent_on_image {X Y Z : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y] [TopologicalSpace Z]
    {K O : Set X} (hK : IsCompact K) (hOK : O ⊆ K) {F : X → Y} {G : X → Z}
    (hF : ContinuousOn F K) (hG : ContinuousOn G K)
    (hfib : ∀ x ∈ O, ∀ y ∈ K, F y = F x → G y = G x) :
    ∃ V : F '' O → Z, Continuous V ∧ ∀ x (hx : x ∈ O), V ⟨F x,mem_image_of_mem _ hx⟩ = G x := by
  classical
  let rep (z : F '' O) := z.property.choose
  have hr (z : F '' O) : rep z ∈ O ∧ F (rep z) = z.val := z.property.choose_spec
  let V (z : F '' O) := G (rep z)
  refine ⟨V,continuous_iff_isClosed.mpr ?_,?_⟩
  · intro C hC
    have hC' : IsCompact (K ∩ G ⁻¹' C) := by
      exact hK.of_isClosed_subset (hG.preimage_isClosed_of_isClosed hK.isClosed hC) inter_subset_left
    have hImg : IsClosed (F '' (K ∩ G ⁻¹' C)) :=
      (hC'.image_of_continuousOn (hF.mono inter_subset_left)).isClosed
    have he : V ⁻¹' C = Subtype.val ⁻¹' (F '' (K ∩ G ⁻¹' C)) := by
      ext z
      constructor
      · intro hz
        exact ⟨rep z,⟨hOK (hr z).1,hz⟩,(hr z).2⟩
      · rintro ⟨x,⟨hx,hxC⟩,hFz⟩
        have hGz := hfib _ (hr z).1 x hx (hFz.trans (hr z).2.symm)
        change G (rep z) ∈ C
        exact hGz ▸ hxC
    rw [he]
    exact hImg.preimage continuous_subtypeVal
  · intro x hx
    let z : F '' O := ⟨F x,mem_image_of_mem _ hx⟩
    exact (hfib _ (hr z).1 x (hOK hx) (hr z).2.symm).symm

theorem preimage_isPreconnected_of_singleton_fibres {X Y : Type*}
    [TopologicalSpace X] [T2Space X] [TopologicalSpace Y] [T2Space Y]
    {K : Set X} (hK : IsCompact K) {F : X → Y} (hF : ContinuousOn F K)
    {C : Set Y} (hC : IsClosed C) (hpre : IsPreconnected C) (hCK : C ⊆ F '' K)
    (hInj : InjOn F (K ∩ F ⁻¹' C)) : IsPreconnected (K ∩ F ⁻¹' C) := by
  let E := K ∩ F ⁻¹' C
  have hE : IsCompact E :=
    hK.of_isClosed_subset (hF.preimage_isClosed_of_isClosed hK.isClosed hC) inter_subset_left
  let : CompactSpace E := isCompact_iff_compactSpace.mp hE
  let f : E → Y := fun x ↦ F x.val
  have hf : Continuous f := continuousOn_iff_continuous_domRestrict.mp (hF.mono inter_subset_left)
  have hEmbed := (hf.isClosedEmbedding (fun x y h ↦ Subtype.ext (hInj x.property y.property h))).isEmbedding
  have hRange : f '' (univ : Set E) = C := by
    apply Subset.antisymm
    · rintro _ ⟨x,_,rfl⟩
      exact x.property.2
    · intro y hy
      obtain ⟨x,hx,rfl⟩ := hCK hy
      exact ⟨⟨x,hx,hy⟩,mem_univ _,rfl⟩
  have hpre' := hEmbed.isInducing.isPreconnected_image.mp (hRange.symm ▸ hpre)
  have hImage : Subtype.val '' (univ : Set E) = E := by rw [image_univ,Subtype.range_val]
  change IsPreconnected E
  rw [← hImage]
  exact hpre'.image _ continuous_subtypeVal.continuousOn

theorem open_vertical_segment_meets_slit
    {K O : Set Carpet} (hK : IsCompact K) (hOK : O ⊆ K) {F : Carpet → ℝ × ℝ}
    (hF : ContinuousOn F K)
    (hfib : ∀ x ∈ O, ∀ y ∈ K, F y = F x → SamePeripheralClass x y)
    (hlight : ∀ E : Set Carpet, E ⊆ K → IsCompact E → IsPreconnected E →
      (∃ t : ℝ, ∀ x ∈ E, (F x).1 = t) → E.Subsingleton)
    (hPeripheral : ∀ (d : ℕ) (a : Vertex d),
      (O ∩ (MissingBlock.center a.val).perimeter).Nonempty →
      let P := (MissingBlock.center a.val).perimeter
      ∃ (l r s : ℝ), P ⊆ O ∧ l < r ∧ F '' P = Icc l r ×ˢ {s} ∧
        {x ∈ P | (F x).1 = l}.Subsingleton ∧ {x ∈ P | (F x).1 = r}.Subsingleton)
    {t bot top : ℝ} (hbt : bot < top) (hSeg : ∀ s ∈ Ioo bot top, (t,s) ∈ F '' O) :
    ∃ (d : ℕ) (a : Vertex d) (l r s : ℝ), F '' (MissingBlock.center a.val).perimeter = Icc l r ×ˢ {s} ∧
      t ∈ Ioo l r ∧ s ∈ Ioo bot top := by
  by_contra hNo
  have hsingle (s : ℝ) (hs : s ∈ Ioo bot top) :
      {x ∈ K | F x = (t,s)}.Subsingleton := by
    obtain ⟨x,hx,hxs⟩ := hSeg s hs
    have hxUnique (y : Carpet) (hy : y ∈ K) (hys : F y = (t,s)) : y = x := by
      have h := hfib x hx y hy (hys.trans hxs.symm)
      rcases h with he | ⟨d,a,hxP,hyP⟩
      · exact he.symm
      obtain ⟨l,r,s',_,_,hImg,hL,hR⟩ := hPeripheral d a ⟨x,hx,hxP⟩
      have hz := mem_image_of_mem F hxP
      rw [hImg,hxs] at hz
      have ht : t ∈ Icc l r := hz.1
      have hs' : s = s' := hz.2
      subst s'
      by_cases hl : t = l
      · exact hL ⟨hyP,(congrArg Prod.fst hys).trans hl⟩ ⟨hxP,(congrArg Prod.fst hxs).trans hl⟩
      by_cases hr : t = r
      · exact hR ⟨hyP,(congrArg Prod.fst hys).trans hr⟩ ⟨hxP,(congrArg Prod.fst hxs).trans hr⟩
      exact False.elim (hNo ⟨d,a,l,r,s,hImg,⟨lt_of_le_of_ne ht.1 (Ne.symm hl),lt_of_le_of_ne ht.2 hr⟩,hs⟩)
    exact fun y hy z hz ↦ (hxUnique y hy.1 hy.2).trans (hxUnique z hz.1 hz.2).symm
  let s₀ := (2*bot+top)/3
  let s₁ := (bot+2*top)/3
  have h₀ : bot < s₀ := by dsimp [s₀]; linarith only [hbt]
  have h₁ : s₁ < top := by dsimp [s₁]; linarith only [hbt]
  have h₀₁ : s₀ < s₁ := by dsimp [s₀,s₁]; linarith only [hbt]
  let C := ({t} : Set ℝ) ×ˢ Icc s₀ s₁
  let E := K ∩ F ⁻¹' C
  have hC : IsClosed C := isClosed_singleton.prod isClosed_Icc
  have hpre : IsPreconnected C := isPreconnected_singleton.prod isPreconnected_Icc
  have hCO : C ⊆ F '' O := by
    rintro ⟨z,s⟩ hz
    rcases (show z = t from hz.1) with rfl
    exact hSeg s ⟨h₀.trans_le hz.2.1,hz.2.2.trans_lt h₁⟩
  have hCK := hCO.trans (image_mono hOK)
  have hI : InjOn F E := by
    intro x hx y hy hxy
    let s := (F x).2
    have hxC : F x ∈ C := hx.2
    have he : F x = (t,s) := Prod.ext hxC.1 rfl
    have hs : s ∈ Ioo bot top := ⟨h₀.trans_le hxC.2.1,hxC.2.2.trans_lt h₁⟩
    exact hsingle s hs ⟨hx.1,he⟩ ⟨hy.1,hxy.symm.trans he⟩
  have hE : IsCompact E :=
    hK.of_isClosed_subset (hF.preimage_isClosed_of_isClosed hK.isClosed hC) inter_subset_left
  have hEpre := preimage_isPreconnected_of_singleton_fibres hK hF hC hpre hCK hI
  have hFlat : ∃ t' : ℝ, ∀ x ∈ E, (F x).1 = t' := ⟨t,fun _ hx ↦ hx.2.1⟩
  have hsub := hlight E inter_subset_left hE hEpre hFlat
  have haC : (t,s₀) ∈ C := ⟨rfl,le_rfl,h₀₁.le⟩
  have hbC : (t,s₁) ∈ C := ⟨rfl,h₀₁.le,le_rfl⟩
  obtain ⟨a,ha,haF⟩ := hCK haC
  obtain ⟨b,hb,hbF⟩ := hCK hbC
  have haE : a ∈ E := ⟨ha,show F a ∈ C by rwa [haF]⟩
  have hbE : b ∈ E := ⟨hb,show F b ∈ C by rwa [hbF]⟩
  have hab := hsub haE hbE
  exact h₀₁.ne (congrArg Prod.snd (haF.symm.trans ((congrArg F hab).trans hbF)))

end AttainmentCarpet
