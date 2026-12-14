module

public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# A closed traversal with at most two level crossings

Four strictly alternating values are impossible. Once a minimum and
maximum are placed in parameter order, this gives monotonicity on the
two arcs. Absence of constant subintervals makes the arcs strict.
-/

public section

open Set

namespace AttainmentCarpet

/-- No ordered list of four samples alternates strictly across a common level. -/
@[expose] def NoAlternatingFour (f : ℝ → ℝ) (I : Set ℝ) : Prop :=
  ∀ ⦃a b c d : ℝ⦄, a ∈ I → b ∈ I → c ∈ I → d ∈ I → a ≤ b → b ≤ c → c ≤ d →
    ∀ u : ℝ, ¬ ((f a < u ∧ u < f b ∧ f c < u ∧ u < f d) ∨
      (u < f a ∧ f b < u ∧ u < f c ∧ f d < u))

theorem NoAlternatingFour.neg {f : ℝ → ℝ} {I : Set ℝ} (h : NoAlternatingFour f I) :
    NoAlternatingFour (fun t ↦ -f t) I := by
  intro a b c d ha hb hc hd hab hbc hcd u he
  rcases he with ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩
  · exact h ha hb hc hd hab hbc hcd (-u) <| Or.inr
      ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃],by linarith only [h₄]⟩
  · exact h ha hb hc hd hab hbc hcd (-u) <| Or.inl
      ⟨by linarith only [h₁],by linarith only [h₂],by linarith only [h₃],by linarith only [h₄]⟩

theorem monotone_arcs_of_noAlternatingFour {f : ℝ → ℝ} {a b m M : ℝ}
    (hm : m ∈ Icc a b) (hM : M ∈ Icc a b) (hmM : m ≤ M)
    (hmin : ∀ t ∈ Icc a b, f m ≤ f t) (hmax : ∀ t ∈ Icc a b, f t ≤ f M)
    (h : NoAlternatingFour f (Icc a b)) :
    MonotoneOn f (Icc m M) ∧ AntitoneOn f (Icc M b) ∧ AntitoneOn f (Icc a m) := by
  have hmid : Icc m M ⊆ Icc a b := Icc_subset_Icc hm.1 hM.2
  have hright : Icc M b ⊆ Icc a b := Icc_subset_Icc hM.1 le_rfl
  have hleft : Icc a m ⊆ Icc a b := Icc_subset_Icc le_rfl hm.2
  refine ⟨?_,?_,?_⟩
  · intro x hx y hy hxy
    by_contra! hbad
    let u := (f x + f y)/2
    have hlo : f y < u := by dsimp [u]; linarith only [hbad]
    have hhi : u < f x := by dsimp [u]; linarith only [hbad]
    exact h hm (hmid hx) (hmid hy) hM hx.1 hxy hy.2 u <| Or.inl
      ⟨(hmin _ (hmid hy)).trans_lt hlo,hhi,hlo,hhi.trans_le (hmax _ (hmid hx))⟩
  · intro x hx y hy hxy
    by_contra! hbad
    let u := (f x + f y)/2
    have hlo : f x < u := by dsimp [u]; linarith only [hbad]
    have hhi : u < f y := by dsimp [u]; linarith only [hbad]
    exact h hm hM (hright hx) (hright hy) hmM hx.1 hxy u <| Or.inl
      ⟨(hmin _ (hright hx)).trans_lt hlo,hhi.trans_le (hmax _ (hright hy)),hlo,hhi⟩
  · intro x hx y hy hxy
    by_contra! hbad
    let u := (f x + f y)/2
    have hlo : f x < u := by dsimp [u]; linarith only [hbad]
    have hhi : u < f y := by dsimp [u]; linarith only [hbad]
    exact h (hleft hx) (hleft hy) hm hM hxy hy.2 hmM u <| Or.inl
      ⟨hlo,hhi,(hmin _ (hleft hx)).trans_lt hlo,hhi.trans_le (hmax _ (hleft hy))⟩

private theorem strictMonoOn_of_no_plateau {f : ℝ → ℝ} {a b : ℝ}
    (hmono : MonotoneOn f (Icc a b))
    (hfree : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → ∃ z ∈ Icc x y, f z ≠ f x) :
    StrictMonoOn f (Icc a b) := by
  intro x hx y hy hxy
  have hle := hmono hx hy hxy.le
  apply lt_of_le_of_ne hle
  intro he
  obtain ⟨z,hz,hne⟩ := hfree x hx y hy hxy
  have hz' : z ∈ Icc a b := ⟨hx.1.trans hz.1,hz.2.trans hy.2⟩
  exact hne (le_antisymm ((hmono hz' hy hz.2).trans_eq he.symm) (hmono hx hz' hz.1))

private theorem strictAntiOn_of_no_plateau {f : ℝ → ℝ} {a b : ℝ}
    (hmono : AntitoneOn f (Icc a b))
    (hfree : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → ∃ z ∈ Icc x y, f z ≠ f x) :
    StrictAntiOn f (Icc a b) := by
  have hneg : MonotoneOn (fun t ↦ -f t) (Icc a b) := fun _ hx _ hy hxy ↦ neg_le_neg (hmono hx hy hxy)
  have hs := strictMonoOn_of_no_plateau hneg
    (fun x hx y hy hxy ↦ by
      obtain ⟨z,hz,hne⟩ := hfree x hx y hy hxy
      exact ⟨z,hz,neg_injective.ne hne⟩)
  intro x hx y hy hxy
  exact neg_lt_neg_iff.mp (hs hx hy hxy)

theorem strict_arcs_of_noAlternatingFour {f : ℝ → ℝ} {a b m M : ℝ}
    (hm : m ∈ Icc a b) (hM : M ∈ Icc a b) (hmM : m ≤ M)
    (hmin : ∀ t ∈ Icc a b, f m ≤ f t) (hmax : ∀ t ∈ Icc a b, f t ≤ f M)
    (h : NoAlternatingFour f (Icc a b))
    (hfree : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → ∃ z ∈ Icc x y, f z ≠ f x) :
    StrictMonoOn f (Icc m M) ∧ StrictAntiOn f (Icc M b) ∧ StrictAntiOn f (Icc a m) := by
  obtain ⟨hmiddle,hright,hleft⟩ := monotone_arcs_of_noAlternatingFour hm hM hmM hmin hmax h
  have restrict {x y : ℝ} (hxy : Icc x y ⊆ Icc a b) :
      ∀ u ∈ Icc x y, ∀ v ∈ Icc x y, u < v → ∃ z ∈ Icc u v, f z ≠ f u :=
    fun u hu v hv huv ↦ hfree u (hxy hu) v (hxy hv) huv
  exact ⟨strictMonoOn_of_no_plateau hmiddle (restrict (Icc_subset_Icc hm.1 hM.2)),
    strictAntiOn_of_no_plateau hright (restrict (Icc_subset_Icc hM.1 le_rfl)),
    strictAntiOn_of_no_plateau hleft (restrict (Icc_subset_Icc le_rfl hm.2))⟩

theorem eq_or_endpoints_of_strictAntiOn_end_arcs {f : ℝ → ℝ} {a b m M : ℝ}
    (hclose : f a = f b) (hright : StrictAntiOn f (Icc M b)) (hleft : StrictAntiOn f (Icc a m))
    {x y : ℝ} (hx : x ∈ Icc M b ∪ Icc a m) (hy : y ∈ Icc M b ∪ Icc a m) (he : f x = f y) :
    x = y ∨ (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  have hcross {u v : ℝ} (hu : u ∈ Icc M b) (hv : v ∈ Icc a m) (h : f u = f v) :
      u = b ∧ v = a := by
    have hb : b ∈ Icc M b := ⟨hu.1.trans hu.2,le_rfl⟩
    have ha : a ∈ Icc a m := ⟨le_rfl,hv.1.trans hv.2⟩
    have hlu : f b ≤ f u := hright.antitoneOn hu hb hu.2
    have huv : f v ≤ f a := hleft.antitoneOn ha hv hv.1
    refine ⟨?_,?_⟩
    · by_contra hne
      have hlt := hright hu hb (lt_of_le_of_ne hu.2 hne)
      exact hlt.not_ge (h.trans_le (huv.trans_eq hclose))
    · by_contra hne
      have hlt := hleft ha hv (lt_of_le_of_ne hv.1 (Ne.symm hne))
      exact hlt.not_ge (hclose.le.trans (hlu.trans_eq h))
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Or.inl (hright.injOn hx hy he)
  · exact Or.inr (Or.inr (hcross hx hy he))
  · exact Or.inr (Or.inl (hcross hy hx he.symm).symm)
  · exact Or.inl (hleft.injOn hx hy he)

theorem cycle_fibre_of_ordered_extrema {X : Type*} (P : ℝ → X) {f : ℝ → ℝ} {a b m M : ℝ}
    (hP : P a = P b) (hclose : f a = f b)
    (hm : m ∈ Icc a b) (hM : M ∈ Icc a b) (hmM : m ≤ M)
    (hmin : ∀ t ∈ Icc a b, f m ≤ f t) (hmax : ∀ t ∈ Icc a b, f t ≤ f M)
    (h : NoAlternatingFour f (Icc a b))
    (hfree : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → ∃ z ∈ Icc x y, f z ≠ f x) :
    (∀ x ∈ Icc a b, f x = f m → P x = P m) ∧ (∀ x ∈ Icc a b, f x = f M → P x = P M) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, f x = f y → f x = f z →
        P x = P y ∨ P x = P z ∨ P y = P z := by
  obtain ⟨hmiddle,hright,hleft⟩ := strict_arcs_of_noAlternatingFour hm hM hmM hmin hmax h hfree
  let mid := Icc m M
  let ends := Icc M b ∪ Icc a m
  have hpart {x : ℝ} (hx : x ∈ Icc a b) (hn : x ∉ mid) : x ∈ ends := by
    by_cases hm' : m ≤ x
    · exact Or.inl ⟨le_of_not_ge (fun hM' ↦ hn ⟨hm',hM'⟩),hx.2⟩
    · exact Or.inr ⟨hx.1,le_of_not_ge hm'⟩
  have hI {x y : ℝ} (hx : x ∈ mid) (hy : y ∈ mid) (he : f x = f y) :
      P x = P y := congrArg P (hmiddle.injOn hx hy he)
  have hE {x y : ℝ} (hx : x ∈ ends) (hy : y ∈ ends) (he : f x = f y) : P x = P y := by
    rcases eq_or_endpoints_of_strictAntiOn_end_arcs hclose hright hleft hx hy he with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · rfl
    · exact hP
    · exact hP.symm
  refine ⟨?_,?_,?_⟩
  · intro x hx he
    by_cases hx' : x ∈ mid
    · exact hI hx' ⟨le_rfl,hmM⟩ he
    · exact hE (hpart hx hx') (Or.inr ⟨hm.1,le_rfl⟩) he
  · intro x hx he
    by_cases hx' : x ∈ mid
    · exact hI hx' ⟨hmM,le_rfl⟩ he
    · exact hE (hpart hx hx') (Or.inl ⟨le_rfl,hM.2⟩) he
  · intro x hx y hy z hz hxy hxz
    by_cases hx' : x ∈ mid <;> by_cases hy' : y ∈ mid <;> by_cases hz' : z ∈ mid
    · exact Or.inl (hI hx' hy' hxy)
    · exact Or.inl (hI hx' hy' hxy)
    · exact Or.inr (Or.inl (hI hx' hz' hxz))
    · exact Or.inr (Or.inr (hE (hpart hy hy') (hpart hz hz') (hxy.symm.trans hxz)))
    · exact Or.inr (Or.inr (hI hy' hz' (hxy.symm.trans hxz)))
    · exact Or.inr (Or.inl (hE (hpart hx hx') (hpart hz hz') hxz))
    · exact Or.inl (hE (hpart hx hx') (hpart hy hy') hxy)
    · exact Or.inl (hE (hpart hx hx') (hpart hy hy') hxy)

theorem cycle_fibre_of_noAlternatingFour {X : Type*} (P : ℝ → X) {f : ℝ → ℝ} {a b m M : ℝ}
    (hP : P a = P b) (hclose : f a = f b)
    (hm : m ∈ Icc a b) (hM : M ∈ Icc a b)
    (hmin : ∀ t ∈ Icc a b, f m ≤ f t) (hmax : ∀ t ∈ Icc a b, f t ≤ f M)
    (h : NoAlternatingFour f (Icc a b))
    (hfree : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y → ∃ z ∈ Icc x y, f z ≠ f x) :
    (∀ x ∈ Icc a b, f x = f m → P x = P m) ∧ (∀ x ∈ Icc a b, f x = f M → P x = P M) ∧
      ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, ∀ z ∈ Icc a b, f x = f y → f x = f z →
        P x = P y ∨ P x = P z ∨ P y = P z := by
  rcases le_total m M with hmM | hMm
  · exact cycle_fibre_of_ordered_extrema P hP hclose hm hM hmM hmin hmax h hfree
  · have hfree' (x : ℝ) (hx : x ∈ Icc a b) (y : ℝ) (hy : y ∈ Icc a b) (hxy : x < y) :
        ∃ z ∈ Icc x y, -f z ≠ -f x := by
      obtain ⟨z,hz,hne⟩ := hfree x hx y hy hxy
      exact ⟨z,hz,neg_injective.ne hne⟩
    obtain ⟨h₁,h₂,h₃⟩ := cycle_fibre_of_ordered_extrema P (f := fun t ↦ -f t) hP (congrArg Neg.neg hclose)
      hM hm hMm (fun t ht ↦ neg_le_neg (hmax t ht)) (fun t ht ↦ neg_le_neg (hmin t ht)) h.neg hfree'
    exact ⟨fun x hx he ↦ h₂ x hx (congrArg Neg.neg he),fun x hx he ↦ h₁ x hx (congrArg Neg.neg he),
      fun x hx y hy z hz hxy hxz ↦ h₃ x hx y hy z hz (congrArg Neg.neg hxy) (congrArg Neg.neg hxz)⟩

end AttainmentCarpet
