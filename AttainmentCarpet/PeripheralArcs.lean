module

public import AttainmentCarpet.PeripheralVoltage
import Mathlib.Topology.Order.IntermediateValue

/-!
# Peripheral fibres of a light limiting voltage

A constant voltage on a genuine subarc would contradict lightness.
The two monotone arcs then have at most two points over a level,
and each extreme has a unique point.
-/

public section

open Set

namespace AttainmentCarpet

/-- Voltage along the perimeter traversal, with an arbitrary zero extension. -/
noncomputable def perimeterVoltage {n : ℕ} (B : MissingBlock n) (hB : B.Valid)
    {K : Set Carpet} (hBK : B.perimeter ⊆ K) (U : K → ℝ) (t : ℝ) : ℝ :=
  if ht : t ∈ Icc 0 4 then U ⟨B.perimeterPoint hB ⟨t,ht⟩,hBK (B.perimeterPoint_mem hB ⟨t,ht⟩)⟩ else 0

theorem perimeterVoltage_at {n : ℕ} (B : MissingBlock n) (hB : B.Valid)
    {K : Set Carpet} (hBK : B.perimeter ⊆ K) (U : K → ℝ) (t : Icc (0 : ℝ) 4) :
    perimeterVoltage B hB hBK U t = U ⟨B.perimeterPoint hB t,hBK (B.perimeterPoint_mem hB t)⟩ :=
  dite_eq_left t.property

theorem MissingBlock.peripheral_voltage_fibres {n : ℕ} (B : MissingBlock n) (hB : B.Valid)
    {K : Set Carpet} (hBK : B.perimeter ⊆ K) (U : K → ℝ) (hU : Continuous U)
    (hlight : ∀ E : Set K, IsCompact E → IsPreconnected E →
      (∃ q : ℝ, ∀ x ∈ E, U x = q) → E.Subsingleton)
    (hFour : NoAlternatingFour (perimeterVoltage B hB hBK U) (Icc 0 4)) :
    let C : Set K := {x | x.val ∈ B.perimeter}
    ∃ (l r : ℝ), l < r ∧ U '' C = Icc l r ∧
      {x ∈ C | U x = l}.Subsingleton ∧ {x ∈ C | U x = r}.Subsingleton ∧
      ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, U x = U y → U x = U z → x = y ∨ x = z ∨ y = z := by
  classical
  let C : Set K := {x | x.val ∈ B.perimeter}
  let P (t : Icc (0 : ℝ) 4) : K := ⟨B.perimeterPoint hB t,hBK (B.perimeterPoint_mem hB t)⟩
  let f := perimeterVoltage B hB hBK U
  have hP : Continuous P := B.continuous_perimeterPoint hB |>.subtype_mk _
  have hf (t : Icc (0 : ℝ) 4) : f t = U (P t) := perimeterVoltage_at B hB hBK U t
  have hfc : ContinuousOn f (Icc 0 4) := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (hU.comp hP).congr (fun t ↦ (hf t).symm)
  let a : Icc (0 : ℝ) 4 := ⟨0,by norm_num⟩
  let b : Icc (0 : ℝ) 4 := ⟨4,by norm_num⟩
  have hcloseP : P a = P b := by
    apply Subtype.ext
    apply Subtype.ext
    rw [B.perimeterPoint_val,B.perimeterPoint_val]
    exact B.perimeterLoop_close
  have hclose : f 0 = f 4 := (hf a).trans ((congrArg U hcloseP).trans (hf b).symm)
  have hfree (x : ℝ) (hx : x ∈ Icc 0 4) (y : ℝ) (hy : y ∈ Icc 0 4) (hxy : x < y) :
      ∃ z ∈ Icc x y, f z ≠ f x := by
    by_contra! hconst
    let incl (t : Icc x y) : Icc (0 : ℝ) 4 := ⟨t,⟨hx.1.trans t.property.1,t.property.2.trans hy.2⟩⟩
    let Q := P ∘ incl
    have hQ : Continuous Q := hP.comp (continuous_subtypeVal.subtype_mk _)
    let : CompactSpace (Icc x y) := isCompact_iff_compactSpace.mp isCompact_Icc
    let : PreconnectedSpace (Icc x y) := Subtype.preconnectedSpace isPreconnected_Icc
    have hE := hlight (range Q) (isCompact_range hQ) (isPreconnected_range hQ)
      ⟨f x,fun w hw ↦ by
        obtain ⟨t,rfl⟩ := hw
        exact (hf (incl t)).symm.trans (hconst t.val t.property)⟩
    let z := (x+y)/2
    have hxz : x < z := by dsimp [z]; linarith only [hxy]
    have hzy : z < y := by dsimp [z]; linarith only [hxy]
    let v : Icc x y := ⟨x,le_rfl,hxy.le⟩
    let w : Icc x y := ⟨z,hxz.le,hzy.le⟩
    have he := hE (mem_range_self v) (mem_range_self w)
    have hEq : B.perimeterPoint hB (incl v) = B.perimeterPoint hB (incl w) := congrArg Subtype.val he
    rcases B.perimeterPoint_ordered_eq hB (show incl v ≤ incl w from hxz.le) hEq with heq | heq
    · exact hxz.ne (congrArg Subtype.val heq)
    · exact (hzy.trans_le hy.2).ne heq.2
  obtain ⟨s,hs,hmin⟩ := isCompact_Icc.exists_isMinOn ⟨0,a.property⟩ hfc
  obtain ⟨t,ht,hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨0,a.property⟩ hfc
  have hmin' := isMinOn_iff.mp hmin
  have hmax' := isMaxOn_iff.mp hmax
  have hlt : f s < f t := by
    obtain ⟨z,hz,hne⟩ := hfree 0 a.property 4 b.property (by norm_num)
    apply lt_of_le_of_ne (hmin' _ ht)
    intro he
    exact hne ((le_antisymm (hmax' _ hz) (he ▸ hmin' _ hz)).trans
      (le_antisymm (hmax' _ a.property) (he ▸ hmin' _ a.property)).symm)
  let F (z : ℝ) : K := if hz : z ∈ Icc 0 4 then P ⟨z,hz⟩ else P a
  have hF {z : ℝ} (hz : z ∈ Icc 0 4) : F z = P ⟨z,hz⟩ := dite_eq_left hz
  have hFb : F 0 = F 4 := (hF a.property).trans (hcloseP.trans (hF b.property).symm)
  obtain ⟨hMin,hMax,hFib⟩ := cycle_fibre_of_noAlternatingFour F hFb hclose hs ht hmin' hmax' hFour hfree
  have hPrange : range P = C := by
    apply Subset.antisymm
    · rintro _ ⟨z,rfl⟩
      exact B.perimeterPoint_mem hB z
    · intro w hw
      have hw' : w.val ∈ range (B.perimeterPoint hB) := (B.range_perimeterPoint hB).symm ▸ hw
      obtain ⟨z,hz⟩ := hw'
      exact ⟨z,Subtype.ext hz⟩
  have repr (x : K) (hx : x ∈ C) : ∃ z ∈ Icc 0 4, F z = x ∧ f z = U x := by
    obtain ⟨z,hz⟩ := hPrange.symm ▸ hx
    exact ⟨z,z.property,(hF z.property).trans hz,(hf z).trans (congrArg U hz)⟩
  have himg : U '' C = f '' Icc 0 4 := by
    apply Subset.antisymm
    · rintro _ ⟨x,hx,rfl⟩
      obtain ⟨z,hz,_,he⟩ := repr x hx
      exact ⟨z,hz,he⟩
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨P ⟨z,hz⟩,B.perimeterPoint_mem hB ⟨z,hz⟩,(hf ⟨z,hz⟩).symm⟩
  have hImage : U '' C = Icc (f s) (f t) := by
    rw [himg]
    apply Subset.antisymm
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨hmin' _ hz,hmax' _ hz⟩
    · exact (isPreconnected_Icc.image _ hfc).ordConnected.out ⟨s,hs,rfl⟩ ⟨t,ht,rfl⟩
  refine ⟨f s,f t,hlt,hImage,?_,?_,?_⟩
  · intro x hx y hy
    obtain ⟨z,hz,hzx,hzU⟩ := repr x hx.1
    obtain ⟨w,hw,hwy,hwU⟩ := repr y hy.1
    exact hzx.symm.trans ((hMin _ hz (hzU.trans hx.2)).trans
      ((hMin _ hw (hwU.trans hy.2)).symm.trans hwy))
  · intro x hx y hy
    obtain ⟨z,hz,hzx,hzU⟩ := repr x hx.1
    obtain ⟨w,hw,hwy,hwU⟩ := repr y hy.1
    exact hzx.symm.trans ((hMax _ hz (hzU.trans hx.2)).trans
      ((hMax _ hw (hwU.trans hy.2)).symm.trans hwy))
  · intro x hx y hy z hz hxy hxz
    obtain ⟨u,hu,hux,huU⟩ := repr x hx
    obtain ⟨v,hv,hvy,hvU⟩ := repr y hy
    obtain ⟨w,hw,hwz,hwU⟩ := repr z hz
    rw [← hux,← hvy,← hwz]
    exact hFib _ hu _ hv _ hw (huU.trans (hxy.trans hvU.symm)) (huU.trans (hxz.trans hwU.symm))

end AttainmentCarpet
