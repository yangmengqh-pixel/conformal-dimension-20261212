module

public import AttainmentCarpet.ModelBoundaryCoordinates

/-!
# A compact interior interval of the bottom chart image

Strict monotonicity on the model bottom separates a smaller image
interval from both vertical walls.
-/

public section

open Set Function

namespace AttainmentCarpet

theorem exists_bottom_chart_interval (F : Carpet → ℝ × ℝ) (hF : Continuous F)
    (hS : ∀ x, 0 < x.val 1 → 0 < (F x).2)
    (hS₀ : ∀ x, x.val 1 = 0 → (F x).2 = 0)
    (hmono : StrictMono (Prod.fst ∘ F ∘ modelBottom) ∨ StrictAnti (Prod.fst ∘ F ∘ modelBottom)) :
    ∃ l r : ℝ, l < r ∧ Icc l r ×ˢ ({0} : Set ℝ) ⊆ range F ∧
      ∀ x, F x ∈ Icc l r ×ˢ ({0} : Set ℝ) → x.val 0 ∈ Ioo (0:ℝ) 1 := by
  let f := Prod.fst ∘ F ∘ modelBottom
  have hf : Continuous f := hF.fst.comp modelBottom_continuous
  let a : UnitInterval := ⟨1/3,by constructor <;> norm_num⟩
  let b : UnitInterval := ⟨2/3,by constructor <;> norm_num⟩
  let o : UnitInterval := ⟨0,⟨le_rfl,zero_le_one⟩⟩
  let w : UnitInterval := ⟨1,⟨zero_le_one,le_rfl⟩⟩
  have hab : a < b := show (1/3:ℝ) < 2/3 by norm_num
  have hoa : o < a := show (0:ℝ) < 1/3 by norm_num
  have hbw : b < w := show (2/3:ℝ) < 1 by norm_num
  let l := min (f a) (f b)
  let r := max (f a) (f b)
  have hI : Icc l r ⊆ range f := by
    let : PreconnectedSpace UnitInterval := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
    have hK : IsPreconnected (univ : Set UnitInterval) := isPreconnected_univ
    have hr := (hK.image f hf.continuousOn).ordConnected
    rw [image_univ] at hr
    rcases le_total (f a) (f b) with h | h
    · simpa only [l,r,min_eq_left h,max_eq_right h] using hr.out (mem_range_self a) (mem_range_self b)
    · simpa only [l,r,min_eq_right h,max_eq_left h] using hr.out (mem_range_self b) (mem_range_self a)
  have hend (t : UnitInterval) (ht : f t ∈ Icc l r) : t ∈ Ioo o w := by
    rcases hmono with hmono | hanti
    · change StrictMono f at hmono
      have hh := hmono hab
      rw [show l = f a from min_eq_left hh.le,show r = f b from max_eq_right hh.le] at ht
      exact ⟨hoa.trans_le (hmono.le_iff_le.mp ht.1), (hmono.le_iff_le.mp ht.2).trans_lt hbw⟩
    · change StrictAnti f at hanti
      have hh := hanti hab
      rw [show l = f b from min_eq_right hh.le,show r = f a from max_eq_left hh.le] at ht
      exact ⟨hoa.trans_le (hanti.le_iff_ge.mp ht.2), (hanti.le_iff_ge.mp ht.1).trans_lt hbw⟩
  refine ⟨l,r,?_,?_ ,?_⟩
  · rcases hmono with h | h
    · exact lt_of_le_of_lt (min_le_left _ _) ((h hab).trans_le (le_max_right _ _))
    · exact lt_of_le_of_lt (min_le_right _ _) ((h hab).trans_le (le_max_left _ _))
  · intro z hz
    obtain ⟨t,ht⟩ := hI hz.1
    exact ⟨modelBottom t,Prod.ext ht ((hS₀ _ rfl).trans hz.2.symm)⟩
  · intro x hx
    have hx₀ : x.val 1 = 0 := by
      have hy : 0 ≤ x.val 1 := ((iInter_subset stage 0 x.property) (1 : Fin 2)).1
      exact le_antisymm (le_of_not_gt fun h ↦ (hS _ h).ne' hx.2) hy
    obtain ⟨t,rfl⟩ := range_modelBottom.symm ▸ (show x ∈ {x : Carpet | x.val 1 = 0} from hx₀)
    exact hend t hx.1

end AttainmentCarpet
