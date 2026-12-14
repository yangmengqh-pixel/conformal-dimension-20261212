module

public import AttainmentCarpet.PeripheralLocalArcs
public import AttainmentCarpet.AdjacentBankCells
public import Mathlib.Order.Interval.Set.Infinite

/-!
# An interval in the interior of a central hole's top side

Choose a compact phase interval away from the voltage extrema.
Its horizontal physical parameter runs in the opposite direction
to the perimeter parameter.
-/

public section

open Set
open scoped Topology

namespace AttainmentCarpet

theorem topMiddleChild_modelBottom_eq_perimeterPoint {n : ℕ} (a : Vertex n) (t : UnitInterval) :
    let B := MissingBlock.center a.val
    let r : Icc (0:ℝ) 4 := ⟨3-t.val,⟨by linarith only [t.property.2],by linarith only [t.property.1]⟩⟩
    gridMapOnCarpet (topMiddleChild a) (modelBottom t) = B.perimeterPoint a.property r := by
  intro B r
  have hr : r.val ∈ Icc (2:ℝ) 3 :=
    ⟨by change 2 ≤ 3-t.val; linarith only [t.property.2],
      by change 3-t.val ≤ 3; linarith only [t.property.1]⟩
  have hh := B.perimeterPoint_top_coords a.property r hr
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · change gridMap (topMiddleChild a) (modelBottom t).val 0 = (B.perimeterPoint a.property r).val 0
    rw [gridMap_apply,hh.1]
    have he : gridIndex (topMiddleChild a) 0 = 3*gridIndex a 0+1 := by rw [topMiddleChild,gridIndex_subcellVertex]; rfl
    change (t.val+(gridIndex (topMiddleChild a) 0:ℝ))/(3:ℝ)^(n+1) =
      ((B.bounds.x:ℝ)+B.bounds.width*(3-(3-t.val)))/(3:ℝ)^(n+1)
    rw [he,show B.bounds.x = 3*gridIndex a 0+1 from rfl,show B.bounds.width = 1 from rfl,Nat.cast_one,one_mul]
    congr 1
    ring
  · change gridMap (topMiddleChild a) (modelBottom t).val 1 = (B.perimeterPoint a.property r).val 1
    rw [gridMap_apply,hh.2]
    have he : gridIndex (topMiddleChild a) 1 = 3*gridIndex a 1+2 := by rw [topMiddleChild,gridIndex_subcellVertex]; rfl
    change (0+(gridIndex (topMiddleChild a) 1:ℝ))/(3:ℝ)^(n+1) =
      ((B.bounds.y:ℝ)+B.bounds.width)/(3:ℝ)^(n+1)
    rw [he,show B.bounds.y = 3*gridIndex a 1+1 from rfl,show B.bounds.width = 1 from rfl]
    push_cast
    ring

theorem exists_top_bank_phase_interval {n : ℕ} (A : Vertex n) (U : Carpet → ℝ)
    (hU : ContinuousOn U (MissingBlock.center A.val).perimeter) {l r : ℝ} (hlr : l < r)
    (hImg : U '' (MissingBlock.center A.val).perimeter = Icc l r)
    (hmin : {x ∈ (MissingBlock.center A.val).perimeter | U x = l}.Subsingleton)
    (hmax : {x ∈ (MissingBlock.center A.val).perimeter | U x = r}.Subsingleton)
    (hThree : ∀ x ∈ (MissingBlock.center A.val).perimeter, ∀ y ∈ (MissingBlock.center A.val).perimeter,
      ∀ z ∈ (MissingBlock.center A.val).perimeter,
      U x = U y → U x = U z → x = y ∨ x = z ∨ y = z) :
    ∃ a b : ℝ, 2 < a ∧ a < b ∧ b < 3 ∧
      (∀ (t : Icc (0:ℝ) 4), t.val ∈ Icc a b →
        U ((MissingBlock.center A.val).perimeterPoint A.property t) ∈ Ioo l r) ∧
      let u := U ∘ (MissingBlock.center A.val).perimeterPoint A.property
      StrictMonoOn u {t | t.val ∈ Ioo a b} ∨ StrictAntiOn u {t | t.val ∈ Ioo a b} := by
  classical
  let B := MissingBlock.center A.val
  let f (t : ℝ) := if h : t ∈ Icc (0:ℝ) 4 then U (B.perimeterPoint A.property ⟨t,h⟩) else 0
  have hf (t : Icc (0:ℝ) 4) : f t = U (B.perimeterPoint A.property t) := dite_eq_left t.property
  have hfc : ContinuousOn f (Icc 0 4) :=
    continuousOn_iff_continuous_domRestrict.mpr
      ((hU.comp_continuous (B.continuous_perimeterPoint A.property) (B.perimeterPoint_mem A.property)).congr
        (fun t ↦ (hf t).symm))
  let C := Ioo (2:ℝ) 3
  have hC : IsOpen C := isOpen_Ioo
  have hCI : C ⊆ Icc (0:ℝ) 4 := fun _ h ↦ ⟨by linarith only [h.1],by linarith only [h.2]⟩
  let E := C ∩ f ⁻¹' ({l,r} : Set ℝ)
  have hSub₀ (q : ℝ) (hq : q = l ∨ q = r) (x y : ℝ)
      (hx : x ∈ {t ∈ C | f t = q}) (hy : y ∈ {t ∈ C | f t = q}) (hxy : x ≤ y) : x = y := by
    let x' : Icc (0:ℝ) 4 := ⟨x,hCI hx.1⟩
    let y' : Icc (0:ℝ) 4 := ⟨y,hCI hy.1⟩
    have hxe : U (B.perimeterPoint A.property x') = q := (hf x').symm.trans hx.2
    have hye : U (B.perimeterPoint A.property y') = q := (hf y').symm.trans hy.2
    have he : B.perimeterPoint A.property x' = B.perimeterPoint A.property y' := by
      rcases hq with rfl | rfl
      · exact hmin ⟨B.perimeterPoint_mem A.property x',hxe⟩ ⟨B.perimeterPoint_mem A.property y',hye⟩
      · exact hmax ⟨B.perimeterPoint_mem A.property x',hxe⟩ ⟨B.perimeterPoint_mem A.property y',hye⟩
    rcases B.perimeterPoint_ordered_eq A.property hxy he with h | h
    · exact congrArg Subtype.val h
    · exact False.elim (by have hx₂ := hx.1.1; change (2:ℝ) < x at hx₂; linarith only [hx₂,h.1])
  have hSub (q : ℝ) (hq : q = l ∨ q = r) : {t ∈ C | f t = q}.Subsingleton := by
    intro x hx y hy
    rcases le_total x y with h | h
    · exact hSub₀ q hq x y hx hy h
    · exact (hSub₀ q hq y x hy hx h).symm
  have hEf : E.Finite := by
    apply ((hSub l (Or.inl rfl)).finite.union (hSub r (Or.inr rfl)).finite).subset
    rintro x ⟨hx,hxe⟩
    rcases hxe with h | h
    · exact Or.inl ⟨hx,h⟩
    · exact Or.inr ⟨hx,h⟩
  obtain ⟨t,ht,htE⟩ : (C \ E).Nonempty :=
    (Set.Ioo_infinite (by norm_num : (2:ℝ) < 3)).sdiff hEf |>.nonempty
  have htF : f t ∈ Ioo l r := by
    have he : f t ∈ Icc l r := by
      rw [← hImg]
      exact ⟨B.perimeterPoint A.property ⟨t,hCI ht⟩,B.perimeterPoint_mem A.property _, (hf ⟨t,hCI ht⟩).symm⟩
    exact ⟨lt_of_le_of_ne he.1 (fun h ↦ htE ⟨ht,Or.inl h.symm⟩),
      lt_of_le_of_ne he.2 (fun h ↦ htE ⟨ht,Or.inr h⟩)⟩
  have hOpen : IsOpen (C ∩ f ⁻¹' Ioo l r) := (hfc.mono hCI).isOpen_inter_preimage hC isOpen_Ioo
  obtain ⟨δ,hδ,hBall⟩ := Metric.isOpen_iff.mp hOpen t ⟨ht,htF⟩
  let a := t-δ/2
  let b := t+δ/2
  have hAB : Icc a b ⊆ C ∩ f ⁻¹' Ioo l r := by
    intro x hx
    apply hBall
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    have h₀ : t-δ/2 ≤ x := hx.1
    have h₁ : x ≤ t+δ/2 := hx.2
    exact ⟨by linarith only [h₀,hδ],by linarith only [h₁,hδ]⟩
  have hab : a < b := by dsimp [a,b]; linarith only [hδ]
  have ha := (hAB ⟨le_rfl,hab.le⟩).1.1
  have hb := (hAB ⟨hab.le,le_rfl⟩).1.2
  have hv (t : Icc (0:ℝ) 4) (ht : t.val ∈ Icc a b) : U (B.perimeterPoint A.property t) ∈ Ioo l r :=
    (hf t) ▸ (hAB ht).2
  refine ⟨a,b,ha,hab,hb,hv,?_⟩
  have hExt (q : ℝ) (hq : q ∈ Icc l r) : ∃ t : Icc (0:ℝ) 4, U (B.perimeterPoint A.property t) = q := by
    obtain ⟨x,hx,hxU⟩ := hImg.symm ▸ hq
    obtain ⟨t,ht⟩ := (B.range_perimeterPoint A.property).symm ▸ hx
    exact ⟨t,(congrArg U ht).trans hxU⟩
  obtain ⟨t₀,ht₀⟩ := hExt l ⟨le_rfl,hlr.le⟩
  obtain ⟨t₁,ht₁⟩ := hExt r ⟨hlr.le,le_rfl⟩
  have hval (x : Carpet) (hx : x ∈ B.perimeter) : U x ∈ Icc l r := hImg ▸ mem_image_of_mem U hx
  have hmono := B.perimeterVoltage_strict_on_arc A.property U hU (zero_lt_two.trans ha) hab
    (hb.trans (by norm_num)) hval hThree
    ⟨t₀,t₁,fun h ↦ (hv t₀ (Ioo_subset_Icc_self h)).1.ne ht₀.symm,
      fun h ↦ (hv t₁ (Ioo_subset_Icc_self h)).2.ne ht₁,ht₀,ht₁⟩
  change StrictMonoOn f (Ioo a b) ∨ StrictAntiOn f (Ioo a b) at hmono
  exact hmono.imp (fun h x hx y hy hxy ↦ by simpa only [Function.comp_apply,hf x,hf y] using h hx hy hxy)
    (fun h x hx y hy hxy ↦ by simpa only [Function.comp_apply,hf x,hf y] using h hx hy hxy)

end AttainmentCarpet
