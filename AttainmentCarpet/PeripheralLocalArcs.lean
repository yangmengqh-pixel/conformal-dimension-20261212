module

public import AttainmentCarpet.PeripheralParametrization
public import Mathlib.Topology.Order.IntermediateValue

/-!
# Strict monotonicity on a peripheral arc away from the extrema

The complement of a short open arc is connected around the closing
point and contains both extrema. A repeated value on the short arc
would therefore give a third point at the same level.
-/

public section

open Set Function

namespace AttainmentCarpet

theorem strict_on_arc_of_two_point_fibres {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 4))
    (hclose : f 0 = f 4) {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 4)
    {l r : ℝ} (hmin : ∀ t ∈ Icc 0 4, l ≤ f t) (hmax : ∀ t ∈ Icc 0 4, f t ≤ r)
    (extrema : ∃ t₀ ∈ Icc 0 4, ∃ t₁ ∈ Icc 0 4, t₀ ∉ Ioo a b ∧ t₁ ∉ Ioo a b ∧ f t₀ = l ∧ f t₁ = r)
    (hthree : ∀ s ∈ Ioo a b, ∀ t ∈ Ioo a b, ∀ w ∈ Icc 0 4,
      f s = f t → f s = f w → s = t ∨ s = w ∨ t = w) :
    StrictMonoOn f (Ioo a b) ∨ StrictAntiOn f (Ioo a b) := by
  let A := f '' Icc 0 a
  let B := f '' Icc b 4
  have ha₄ : a ≤ 4 := (hab.trans hb).le
  have h₀b : 0 ≤ b := (ha.trans hab).le
  have hA := isPreconnected_Icc.image f (hf.mono (Icc_subset_Icc le_rfl ha₄))
  have hB := isPreconnected_Icc.image f (hf.mono (Icc_subset_Icc h₀b le_rfl))
  have hAB : IsPreconnected (A ∪ B) := IsPreconnected.union (f 0)
    (mem_image_of_mem f ⟨le_rfl,ha.le⟩) (hclose.symm ▸ mem_image_of_mem f ⟨hb.le,le_rfl⟩) hA hB
  have hrep (t : ℝ) (ht : t ∈ Icc 0 4) (hto : t ∉ Ioo a b) : f t ∈ A ∪ B := by
    by_cases h : t ≤ a
    · exact Or.inl (mem_image_of_mem f ⟨ht.1,h⟩)
    · exact Or.inr (mem_image_of_mem f ⟨le_of_not_gt fun h' ↦ hto ⟨lt_of_not_ge h,h'⟩,ht.2⟩)
  obtain ⟨x,hx,y,hy,hx',hy',hxL,hyR⟩ := extrema
  have hI : Icc l r ⊆ A ∪ B := hAB.ordConnected.out ((hxL : f x = l) ▸ hrep x hx hx')
    ((hyR : f y = r) ▸ hrep y hy hy')
  have hj : Ioo a b ⊆ Icc (0:ℝ) 4 := Ioo_subset_Icc_self.trans (Icc_subset_Icc ha.le hb.le)
  have hinj : InjOn f (Ioo a b) := by
    intro s hs t ht he
    have hu := hI (show f s ∈ Icc l r from ⟨hmin s (hj hs),hmax s (hj hs)⟩)
    have hw : ∃ w ∈ Icc 0 4, w ∉ Ioo a b ∧ f w = f s := by
      rcases hu with ⟨w,hw,heq⟩ | ⟨w,hw,heq⟩
      · exact ⟨w,⟨hw.1,hw.2.trans ha₄⟩,fun h ↦ h.1.not_ge hw.2,heq⟩
      · exact ⟨w,⟨h₀b.trans hw.1,hw.2⟩,fun h ↦ h.2.not_ge hw.1,heq⟩
    obtain ⟨w,hw,hwo,hw'⟩ := hw
    rcases hthree s hs t ht w hw he hw'.symm with h | h | h
    · exact h
    · exact False.elim (hwo (h ▸ hs))
    · exact False.elim (hwo (h ▸ ht))
  exact (hf.mono hj).strictMonoOn_of_injOn_Ioo hab hinj

theorem MissingBlock.perimeterVoltage_strict_on_arc {n : ℕ} (B : MissingBlock n) (hB : B.Valid)
    (U : Carpet → ℝ) (hU : ContinuousOn U B.perimeter)
    {a b : ℝ} (ha : 0 < a) (hab : a < b) (hb : b < 4)
    {l r : ℝ} (hval : ∀ x ∈ B.perimeter, U x ∈ Icc l r)
    (hthree : ∀ x ∈ B.perimeter, ∀ y ∈ B.perimeter, ∀ z ∈ B.perimeter,
      U x = U y → U x = U z → x = y ∨ x = z ∨ y = z)
    (hExt : ∃ t₀ t₁ : Icc (0:ℝ) 4, t₀.val ∉ Ioo a b ∧ t₁.val ∉ Ioo a b ∧
      U (B.perimeterPoint hB t₀) = l ∧ U (B.perimeterPoint hB t₁) = r) :
    let f := fun t : ℝ ↦ if h : t ∈ Icc (0:ℝ) 4 then U (B.perimeterPoint hB ⟨t,h⟩) else 0
    StrictMonoOn f (Ioo a b) ∨ StrictAntiOn f (Ioo a b) := by
  classical
  intro f
  have hF (t : Icc (0:ℝ) 4) : f t = U (B.perimeterPoint hB t) := dite_eq_left t.property
  have hFcont : ContinuousOn f (Icc 0 4) := by
    apply continuousOn_iff_continuous_domRestrict.mpr
    exact (hU.comp_continuous (B.continuous_perimeterPoint hB) (B.perimeterPoint_mem hB)).congr (fun t ↦ (hF t).symm)
  have hclose' : B.perimeterPoint hB ⟨0,by norm_num⟩ = B.perimeterPoint hB ⟨4,by norm_num⟩ := by
    apply Subtype.ext
    rw [B.perimeterPoint_val,B.perimeterPoint_val]
    exact B.perimeterLoop_close
  have hclose : f 0 = f 4 := (hF ⟨0,by norm_num⟩).trans
    ((congrArg U hclose').trans (hF ⟨4,by norm_num⟩).symm)
  have hV (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4) : f t ∈ Icc l r := by
    rw [show f t = U (B.perimeterPoint hB ⟨t,ht⟩) from hF ⟨t,ht⟩]
    exact hval _ (B.perimeterPoint_mem hB _)
  have hfib (s : ℝ) (hs : s ∈ Ioo a b) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 4)
      (hst : B.perimeterPoint hB ⟨s,⟨ha.le.trans hs.1.le,hs.2.le.trans hb.le⟩⟩ =
        B.perimeterPoint hB ⟨t,ht⟩) : s = t := by
    have hs' : s ∈ Ioo (0:ℝ) 4 := ⟨ha.trans hs.1,hs.2.trans hb⟩
    rcases le_total s t with h | h
    · rcases B.perimeterPoint_ordered_eq hB h hst with he | he
      · exact congrArg Subtype.val he
      · exact False.elim (hs'.1.ne' he.1)
    · rcases B.perimeterPoint_ordered_eq hB h hst.symm with he | he
      · exact (congrArg Subtype.val he).symm
      · exact False.elim (hs'.2.ne he.2)
  apply strict_on_arc_of_two_point_fibres hFcont hclose ha hab hb
    (fun t ht ↦ (hV t ht).1) (fun t ht ↦ (hV t ht).2)
  · obtain ⟨t₀,t₁,h₀,h₁,h₂,h₃⟩ := hExt
    exact ⟨t₀,t₀.property,t₁,t₁.property,h₀,h₁,(hF t₀).trans h₂,(hF t₁).trans h₃⟩
  · intro s hs t ht w hw hst hsw
    let s' : Icc (0:ℝ) 4 := ⟨s,⟨ha.le.trans hs.1.le,hs.2.le.trans hb.le⟩⟩
    let t' : Icc (0:ℝ) 4 := ⟨t,⟨ha.le.trans ht.1.le,ht.2.le.trans hb.le⟩⟩
    let w' : Icc (0:ℝ) 4 := ⟨w,hw⟩
    have h := hthree _ (B.perimeterPoint_mem hB s') _ (B.perimeterPoint_mem hB t') _ (B.perimeterPoint_mem hB w')
      ((hF s').symm.trans (hst.trans (hF t'))) ((hF s').symm.trans (hsw.trans (hF w')))
    exact h.imp (hfib s hs t t'.property) (Or.imp (hfib s hs w hw) (hfib t ht w hw))

end AttainmentCarpet
