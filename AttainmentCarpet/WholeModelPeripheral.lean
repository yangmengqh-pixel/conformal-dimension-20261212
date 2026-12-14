module

public import AttainmentCarpet.ModelTilingSource
public import AttainmentCarpet.PeripheralVoltage
public import AttainmentCarpet.PeripheralArcs
public import AttainmentCarpet.PeripheralStream

/-!
# Peripheral slits of a normalized equilibrium model

Convergence on the entire model provides both the finite crossing
bound for voltage and the single stream value on each peripheral face.
-/

public section

open Set Filter Function

namespace AttainmentCarpet

namespace ModelTilingSource

variable {p : ℝ} {m : ℕ → ℕ} (W : ModelTilingSource p m)
variable {F : Carpet → ℝ × ℝ} (hF : W.IncidentLimit F)

include hF

theorem stream_constant_on_perimeter (hm : Tendsto m atTop atTop)
    {d : ℕ} (B : MissingBlock d) (hB : B.Valid) :
    ∀ x ∈ B.perimeter, ∀ y ∈ B.perimeter, (F x).2 = (F y).2 := by
  intro x hx y hy
  let G (x : (univ : Set Carpet)) := F x.val
  apply B.limit_stream_eq_on_perimeter hB G W.k m W.cell W.voltageLabel W.stream
    W.centerStream W.scale p (fun j ↦ ⟨_,W.is_stream j⟩) hm _ (x := ⟨x,mem_univ _⟩)
    (y := ⟨y,mem_univ _⟩) hx hy
  intro ε hε
  filter_upwards [hF.1 ε hε,hF.2 ε hε] with j hjV hjS z u hzu i l hi hl
  let w : GridCorner (m j) := ⟨(gridIndex u 0+i,gridIndex u 1+l),by
    have hu := u.val.1.isLt
    change gridIndex u 0+i ≤ 3^(m j)
    exact (Nat.add_le_add_left hi _).trans hu,by
    have hu := u.val.2.isLt
    change gridIndex u 1+l ≤ 3^(m j)
    exact (Nat.add_le_add_left hl _).trans hu⟩
  let f : GridFace (m j) := Quot.mk _ w
  have hw : CellTouchesFace u f := ⟨w,⟨Nat.le_add_right _ _,Nat.add_le_add_left hi _,
    Nat.le_add_right _ _,Nat.add_le_add_left hl _⟩,rfl⟩
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  have hv := hjV z.val u hzu
  have hs := hjS z.val u f hzu hw
  change |(F z.val).1-W.voltageLabel j u| < ε ∧ |(F z.val).2-W.streamLabel j f| < ε
  rw [abs_sub_comm (F z.val).1,abs_sub_comm (F z.val).2]
  exact ⟨hv,hs⟩

theorem peripheral_profile (hp : 1 < p) (hm : Tendsto m atTop atTop) (hm₀ : ∀ j, 0 < m j)
    (hFc : Continuous F)
    (hlight : ∀ E : Set Carpet, IsCompact E → IsPreconnected E →
      (∃ t : ℝ, ∀ x ∈ E, (F x).1 = t) → E.Subsingleton)
    {d : ℕ} (B : MissingBlock d) (hB : B.Valid) :
    ∃ (l r s : ℝ), l < r ∧ F '' B.perimeter = Icc l r ×ˢ {s} ∧
      {x ∈ B.perimeter | (F x).1 = l}.Subsingleton ∧
      {x ∈ B.perimeter | (F x).1 = r}.Subsingleton ∧
      ∀ x ∈ B.perimeter, ∀ y ∈ B.perimeter, ∀ z ∈ B.perimeter,
        (F x).1 = (F y).1 → (F x).1 = (F z).1 → x = y ∨ x = z ∨ y = z := by
  let K := (univ : Set Carpet)
  let U (x : K) := (F x.val).1
  let hf : B.perimeter ⊆ K := subset_univ _
  have hU : Continuous U := hFc.fst.comp continuous_subtypeVal
  have hFour := B.noAlternatingFour_of_restricted_voltage_limit hB hf U (perimeterVoltage B hB hf U)
    (perimeterVoltage_at B hB hf U) hp W.k m W.cell W.voltage W.stream W.centerVoltage W.scale W.scale_pos hm
    (fun j ↦ ⟨Nat.zero_lt_of_lt (Nat.lt_add_of_pos_right (hm₀ j)),W.electrode j,W.range_voltage j,
      W.is_stream j,(W.height j).le⟩) (fun ε hε ↦ (hF.1 ε hε).mono (fun j hj x u hxu ↦ hj x.val u hxu))
  have hlightK (E : Set K) (hE : IsCompact E) (hConn : IsPreconnected E)
      (hflat : ∃ t : ℝ, ∀ x ∈ E, U x = t) : E.Subsingleton := by
    obtain ⟨t,ht⟩ := hflat
    have h := hlight _ (hE.image continuous_subtypeVal) (hConn.image _ continuous_subtypeVal.continuousOn)
      ⟨t,by rintro _ ⟨x,hx,rfl⟩; exact ht x hx⟩
    exact fun x hx y hy ↦ Subtype.ext (h (mem_image_of_mem _ hx) (mem_image_of_mem _ hy))
  obtain ⟨l,r,hlr,hImg,hL,hR,hFib⟩ := B.peripheral_voltage_fibres hB hf U hU hlightK hFour
  let z := B.perimeterPoint hB ⟨0,by norm_num⟩
  have hz : z ∈ B.perimeter := B.perimeterPoint_mem hB _
  let s := (F z).2
  have hs (x : Carpet) (hx : x ∈ B.perimeter) : (F x).2 = s :=
    W.stream_constant_on_perimeter hF hm B hB x hx z hz
  have hval (x : Carpet) (hx : x ∈ B.perimeter) : (F x).1 ∈ Icc l r := by
    rw [← hImg]
    exact ⟨⟨x,mem_univ _⟩,hx,rfl⟩
  refine ⟨l,r,s,hlr,?_ ,
    fun x hx y hy ↦ congrArg Subtype.val (hL (x := ⟨x,mem_univ _⟩) (y := ⟨y,mem_univ _⟩) hx hy),
    fun x hx y hy ↦ congrArg Subtype.val (hR (x := ⟨x,mem_univ _⟩) (y := ⟨y,mem_univ _⟩) hx hy),?_⟩
  · ext t
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨hval x hx,hs x hx⟩
    · intro ht
      obtain ⟨x,hx,hx₀⟩ := hImg.symm ▸ ht.1
      exact ⟨x.val,hx,Prod.ext hx₀ ((hs x.val hx).trans ht.2.symm)⟩
  · intro x hx y hy z' hz' hxy hxz'
    rcases hFib ⟨x,mem_univ _⟩ hx ⟨y,mem_univ _⟩ hy ⟨z',mem_univ _⟩ hz' hxy hxz' with h | h | h
    · exact Or.inl (congrArg Subtype.val h)
    · exact Or.inr (Or.inl (congrArg Subtype.val h))
    · exact Or.inr (Or.inr (congrArg Subtype.val h))

end ModelTilingSource

end AttainmentCarpet
