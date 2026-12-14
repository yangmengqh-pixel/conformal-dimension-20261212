module

public import AttainmentCarpet.CarpetHorizontalMirror
public import AttainmentCarpet.SidePorts

/-!
# Model boundary coordinates and the common vertical seam

A right cell and its horizontally reflected left neighbor have the
same left boundary as physical subsets of the original carpet.
-/

public section

open Set Function Topology

namespace AttainmentCarpet

abbrev UnitInterval := Icc (0:ℝ) 1

@[expose] noncomputable def modelBottom (t : UnitInterval) : Carpet :=
  ⟨WithLp.toLp 2 ![t.val,0],outerPerimeter_subset_carpet (by
    constructor
    · intro i
      fin_cases i
      · exact t.property
      · exact ⟨le_rfl,zero_le_one⟩
    · exact ⟨1,Or.inl rfl⟩)⟩

@[expose] noncomputable def modelLeft (t : UnitInterval) : Carpet :=
  ⟨WithLp.toLp 2 ![0,t.val],outerPerimeter_subset_carpet (by
    constructor
    · intro i
      fin_cases i
      · exact ⟨le_rfl,zero_le_one⟩
      · exact t.property
    · exact ⟨0,Or.inl rfl⟩)⟩

theorem modelBottom_val (t : UnitInterval) : (modelBottom t).val = WithLp.toLp 2 ![t.val,0] := rfl
theorem modelLeft_val (t : UnitInterval) : (modelLeft t).val = WithLp.toLp 2 ![0,t.val] := rfl

theorem modelBottom_continuous : Continuous modelBottom := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_subtypeVal
  · exact continuous_const

theorem modelLeft_continuous : Continuous modelLeft := by
  apply Continuous.subtype_mk
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
  apply continuous_pi
  intro i
  fin_cases i
  · exact continuous_const
  · exact continuous_subtypeVal

theorem modelBottom_injective : Injective modelBottom :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun x : Carpet ↦ x.val 0) h)

theorem modelLeft_injective : Injective modelLeft :=
  fun _ _ h ↦ Subtype.ext (congrArg (fun x : Carpet ↦ x.val 1) h)

theorem range_modelBottom : range modelBottom = {x : Carpet | x.val 1 = 0} := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    rfl
  · intro hx
    refine ⟨⟨x.val 0,(iInter_subset stage 0 x.property) 0⟩,Subtype.ext ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · rfl
    · exact hx.symm

theorem range_modelLeft : range modelLeft = {x : Carpet | x.val 0 = 0} := by
  ext x
  constructor
  · rintro ⟨t,rfl⟩
    rfl
  · intro hx
    refine ⟨⟨x.val 1,(iInter_subset stage 0 x.property) 1⟩,Subtype.ext ?_⟩
    apply PiLp.ext
    intro i
    fin_cases i
    · exact hx.symm
    · rfl

theorem adjacent_cells_reflected_seam {n : ℕ} (a b : Vertex n)
    (hx : gridIndex b 0 = gridIndex a 0+1) (hy : gridIndex b 1 = gridIndex a 1)
    (t : UnitInterval) :
    gridMapOnCarpet b (modelLeft t) =
      gridMapOnCarpet a (horizontalMirrorCarpet (modelLeft t)) := by
  apply Subtype.ext
  apply PiLp.ext
  intro i
  change gridMap b (modelLeft t).val i = gridMap a (horizontalMirrorPlane (modelLeft t).val) i
  rw [gridMap_apply,gridMap_apply]
  fin_cases i
  · change (0+(gridIndex b 0 : ℝ))/3^n = (1-0+gridIndex a 0)/3^n
    rw [hx,Nat.cast_add,Nat.cast_one]
    ring
  · change (t.val+(gridIndex b 1 : ℝ))/3^n = (t.val+gridIndex a 1)/3^n
    rw [hy]

theorem modelBottom_image_interval_isPreconnected {l r : ℝ} (hl : 0 ≤ l) (hr : r ≤ 1) :
    IsPreconnected (modelBottom '' {t : UnitInterval | t.val ∈ Icc l r}) := by
  apply IsPreconnected.image _ _ modelBottom_continuous.continuousOn
  apply (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : UnitInterval → ℝ)).isInducing.isPreconnected_image.mp
  change IsPreconnected (Subtype.val '' (Subtype.val ⁻¹' Icc l r : Set UnitInterval))
  rw [image_preimage_eq_of_subset]
  · exact isPreconnected_Icc
  rw [Subtype.range_val]
  exact fun _ ht ↦ ⟨hl.trans ht.1,ht.2.trans hr⟩

end AttainmentCarpet
