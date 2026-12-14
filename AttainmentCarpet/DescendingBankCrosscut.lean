module

public import AttainmentCarpet.CornerRatioLimit
public import AttainmentCarpet.FiniteLinearCrosscut

/-!
# Comparison below a descending sequence of crosscut segments

Finite truncations suffice. The stream difference on their bottom
horizontal edge tends uniformly to zero as that edge approaches the bank.
-/

public section

open Set Filter Function
open scoped Topology

namespace AttainmentCarpet

theorem carpetCoordinates_injective : Injective carpetCoordinates := by
  intro x y h
  apply Subtype.ext
  apply PiLp.ext
  intro i
  fin_cases i
  · exact congrArg Prod.fst h
  · exact congrArg Prod.snd h

theorem BottomAddress.exists_preimage_of_embed (w : BottomAddress) {x : Carpet} {z : ℝ × ℝ}
    (hz : z ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1) (hx : carpetCoordinates x = w.embed z) :
    ∃ a : Carpet, carpetCoordinates a = z ∧ gridMapOnCarpet w.vertex a = x := by
  have he : w.embed z ∈ w.square := by
    refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
    · exact le_add_of_nonneg_right (mul_nonneg w.length_pos.le hz.1.1)
    · exact add_le_add_right (mul_le_of_le_one_right w.length_pos.le hz.1.2) _
    · exact mul_nonneg w.length_pos.le hz.2.1
    · exact mul_le_of_le_one_right w.length_pos.le hz.2.2
  have hc : x ∈ gridCellInCarpet w.vertex := w.mem_gridCell_iff x |>.mpr (hx ▸ he)
  obtain ⟨a,ha⟩ := (show x ∈ range (gridMapOnCarpet w.vertex) by rwa [range_gridMapOnCarpet])
  refine ⟨a,?_,ha⟩
  have hh : w.embed (carpetCoordinates a) = w.embed z := (w.embed_coordinates a).trans (ha ▸ hx)
  apply Prod.ext
  · have h := add_left_cancel (congrArg Prod.fst hh)
    exact mul_left_cancel₀ w.length_pos.ne' h
  · exact mul_left_cancel₀ w.length_pos.ne' (congrArg Prod.snd hh)

theorem mem_corner_interior_of_coordinates {x : Carpet}
    (hx : x.val 0 ∈ Ioo (0:ℝ) 1) (hy : x.val 1 ∈ Ioo (0:ℝ) 1) :
    x ∈ gridCellInterior (cornerVertex 0) := by
  change ∀ j : Fin 2, (gridIndex (cornerVertex 0) j : ℝ) < (3:ℝ)^0*x.val j ∧
    (3:ℝ)^0*x.val j < (gridIndex (cornerVertex 0) j : ℝ)+1
  intro j
  fin_cases j
  · simpa [cornerVertex,gridIndex] using hx
  · simpa [cornerVertex,gridIndex] using hy

theorem eventually_bank_collar {H : Carpet → ℝ} (hH : Continuous H)
    (hbottom : ∀ x, x.val 1 = 0 → H x = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ a > (0:ℝ), ∀ x : Carpet, x.val 1 ≤ a → -ε ≤ H x := by
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  let E := {x : Carpet | H x ≤ -ε}
  have hE : IsCompact E := (isClosed_le hH continuous_const).isCompact
  rcases E.eq_empty_or_nonempty with h | h
  · exact ⟨1,zero_lt_one,fun x _ ↦ le_of_not_ge (fun hx ↦ by
      have hh : x ∈ E := hx
      rw [h] at hh
      exact hh)⟩
  obtain ⟨z,hz,hmin⟩ := hE.exists_isMinOn h
    ((PiLp.continuous_apply 2 _ 1).comp continuous_subtypeVal).continuousOn
  have hz₀ : 0 < z.val 1 := by
    refine (carpet_mem_unit z 1).1.lt_of_ne (Ne.symm ?_)
    intro hz₀
    have hh : H z ≤ -ε := hz
    rw [hbottom z hz₀] at hh
    linarith only [hh,hε]
  refine ⟨z.val 1/2,by positivity,fun x hx ↦ le_of_not_ge (fun hh ↦ ?_)⟩
  have hl : z.val 1 ≤ x.val 1 := hmin (show x ∈ E from hh)
  linarith only [hl,hx,hz₀]

namespace BottomAddress

theorem centerX_mem_interval (w : BottomAddress) : w.centerX ∈ w.interval := by
  change w.left ≤ w.left+w.length/2 ∧ w.left+w.length/2 ≤ w.left+w.length
  constructor <;> linarith only [w.length_pos]

theorem centerY_pos (w : BottomAddress) : 0 < w.centerY := by
  rw [centerY]
  exact half_pos w.length_pos

theorem centerY_lt_one (w : BottomAddress) : w.centerY < 1 := by
  have h := w.right_le_one
  have hl := w.left_nonneg
  dsimp only [right] at h
  dsimp only [centerY]
  linarith only [h,hl]

end BottomAddress

theorem descending_bank_crosscut_nonneg
    (H : Carpet → ℝ) (hH : Continuous H)
    (hpath : ∀ x, ∃ E : Set Carpet, IsPreconnected E ∧ x ∈ E ∧
      (E ∩ gridPerimeterInCarpet (cornerVertex 0)).Nonempty ∧ ∀ y ∈ E, H y ≤ H x)
    (hbottom : ∀ x, x.val 1 = 0 → H x = 0)
    (hseam : ∀ x, x.val 0 = 0 → 0 ≤ H x)
    (w : ℕ → BottomAddress) (hw : ∀ j, ∃ i, w (j+1) = (w j).child i)
    (hleft : 0 < (w 0).left) (hright : (w 0).right < 1)
    (htop : ∀ x, x.val 1 = (w 0).centerY → x.val 0 ≤ (w 0).centerX → 0 ≤ H x)
    (hgraph : ∀ j x, x.val 1 ∈ Icc (w (j+1)).centerY (w j).centerY →
      x.val 0 = (w (j+1)).centerX+((w j).centerX-(w (j+1)).centerX)*
        ((x.val 1-(w (j+1)).centerY)/((w j).centerY-(w (j+1)).centerY)) → 0 ≤ H x) :
    ∃ r > (0:ℝ), ∀ x : Carpet, x.val 0 ≤ r → x.val 1 ≤ r → 0 ≤ H x := by
  let u j := (w j).centerX
  let v j := (w j).centerY
  have hv : StrictAnti v := strictAnti_nat_of_succ_lt (fun j ↦ by
    obtain ⟨i,hi⟩ := hw j
    change (w (j+1)).centerY < (w j).centerY
    rw [hi,BottomAddress.centerY_child,BottomAddress.centerY]
    linarith only [(w j).length_pos])
  have hv₀ : ∀ j, 0 < v j := fun j ↦ (w j).centerY_pos
  have hv₁ : v 0 < 1 := (w 0).centerY_lt_one
  have hlim : Tendsto v atTop (𝓝 0) := by
    simpa only [v,BottomAddress.centerY,zero_div] using
      (BottomAddress.nested_length_tendsto_zero w hw).div_const 2
  have hu (j : ℕ) : u j ∈ (w 0).interval :=
    BottomAddress.nested_interval_mono w hw (Nat.zero_le j) (w j).centerX_mem_interval
  refine ⟨min (w 0).left (v 0),lt_min hleft (hv₀ 0),?_⟩
  intro x hx hy
  by_cases hy₀ : x.val 1 = 0
  · rw [hbottom x hy₀]
  have hypos : 0 < x.val 1 := lt_of_le_of_ne (carpet_mem_unit x 1).1 (Ne.symm hy₀)
  have hε (ε : ℝ) (hε : 0 < ε) : 0 ≤ H x+ε := by
    obtain ⟨a,ha,hcollar⟩ := eventually_bank_collar hH hbottom hε
    obtain ⟨N,hN⟩ := (hlim.eventually_lt_const (lt_min ha hypos)).exists
    let f := FiniteLinearCrosscut.graph u v N
    have hf := FiniteLinearCrosscut.graph_continuous u v N
    have hg (z : ℝ) (hz : z ∈ Icc (v N) (v 0)) : f z ∈ (w 0).interval := by
      by_cases he : z = v N
      · rw [show f z = u N from FiniteLinearCrosscut.graph_eq_of_le_last u v hv he.le]
        exact hu N
      have hN' : ∃ j, j ≤ N ∧ v j ≤ z := ⟨N,le_rfl,hz.1⟩
      let k := Nat.find hN'
      have hk : k ≤ N ∧ v k ≤ z := Nat.find_spec hN'
      by_cases hk₀ : k = 0
      · have hz' : v 0 ≤ z := by simpa only [hk₀] using hk.2
        rw [show f z = u 0 from FiniteLinearCrosscut.graph_eq_of_first_le u v hv hz']
        exact hu 0
      let j := k-1
      have hj : j+1 = k := Nat.sub_add_cancel (Nat.pos_of_ne_zero hk₀)
      have hjk : j < k := by omega
      have hbad : ¬ (j ≤ N ∧ v j ≤ z) := Nat.find_min hN' hjk
      have hz' : z ∈ Icc (v (j+1)) (v j) :=
        ⟨hj.symm ▸ hk.2,le_of_not_ge (fun h ↦ hbad ⟨hjk.le.trans hk.1,h⟩)⟩
      rw [show f z = _ from FiniteLinearCrosscut.graph_eq_piece u v hv (hjk.trans_le hk.1) hz']
      let t := (z-v (j+1))/(v j-v (j+1))
      have hd : 0 < v j-v (j+1) := sub_pos.mpr (hv (Nat.lt_succ_self _))
      have ht₀ : 0 ≤ t := div_nonneg (sub_nonneg.mpr hz'.1) hd.le
      have ht₁ : t ≤ 1 := (div_le_iff₀ hd).mpr (by rw [one_mul]; exact sub_le_sub_right hz'.2 _)
      change u (j+1)+(u j-u (j+1))*t ∈ (w 0).interval
      have hconv : u (j+1)+(u j-u (j+1))*t = (1-t)*u (j+1)+t*u j := by ring
      rw [hconv]
      exact convex_Icc _ _ (hu (j+1)) (hu j) (sub_nonneg.mpr ht₁) ht₀ (by ring)
    let π (z : Carpet) := (z.val 0,z.val 1-v N)
    let g (s : ℝ) := f (s+v N)
    have hπ : Continuous π := continuous_carpetCoordinates.fst.prodMk
      (continuous_carpetCoordinates.snd.sub continuous_const)
    have hgv (z : Carpet) : g (π z).2 = f (z.val 1) := by
      dsimp only [g,π]
      rw [sub_add_cancel]
    have hcomp := crosscut_chart_region_nonneg π hπ (fun z ↦ H z+ε)
      (gridPerimeterInCarpet (cornerVertex 0)) (fun z ↦ by
        obtain ⟨E,hE,hz,hB,h⟩ := hpath z
        exact ⟨E,hE,hz,hB,fun y hy ↦ add_le_add_left (h y hy) _⟩)
      g (hf.comp (continuous_id.add continuous_const)) (η := v 0-v N)
    refine hcomp ?_ ?_ x ?_ ?_ ?_ ?_
    · intro z hz h
      rw [hgv] at h
      change 0 < z.val 1-v N ∧ z.val 1-v N < v 0-v N ∧ 0 < z.val 0 ∧ z.val 0 < f (z.val 1) at h
      have hz' : z.val 1 ∈ Icc (v N) (v 0) :=
        ⟨(sub_pos.mp h.1).le,by linarith only [h.2.1]⟩
      rcases mem_corner_perimeter_coord hz with he | he | he | he
      · exact h.2.2.1.ne' he
      · exact ((h.2.2.2.trans_le (hg _ hz').2).trans hright).ne he
      · exact ((hv₀ N).trans_le hz'.1).ne' he
      · exact (hz'.2.trans_lt hv₁).ne he
    · intro z hz₀ hz₁ _ hz₂ hb
      rw [hgv] at hz₂
      change 0 ≤ z.val 1-v N at hz₀
      change z.val 1-v N ≤ v 0-v N at hz₁
      have hz' : z.val 1 ∈ Icc (v N) (v 0) := ⟨sub_nonneg.mp hz₀,by linarith only [hz₁]⟩
      rcases hb with hb | hb | hb | hb
      · have he : z.val 1 = v N := sub_eq_zero.mp hb
        have hN' : v N < a := (lt_min_iff.mp hN).1
        have h := hcollar z (he.trans_le hN'.le)
        linarith only [h]
      · have he : z.val 1 = v 0 := by
          change z.val 1-v N = v 0-v N at hb
          linarith only [hb]
        rw [show f (z.val 1) = u 0 from FiniteLinearCrosscut.graph_eq_of_first_le u v hv he.ge] at hz₂
        exact add_nonneg (htop z he hz₂) hε.le
      · exact add_nonneg (hseam z hb) hε.le
      · have hN' : v N < a := (lt_min_iff.mp hN).1
        by_cases he : z.val 1 = v N
        · have h := hcollar z (he.trans_le hN'.le)
          linarith only [h]
        by_cases ht : z.val 1 = v 0
        · rw [show f (z.val 1) = u 0 from FiniteLinearCrosscut.graph_eq_of_first_le u v hv ht.ge] at hz₂
          exact add_nonneg (htop z ht hz₂) hε.le
        have hex : ∃ j, j ≤ N ∧ v j ≤ z.val 1 := ⟨N,le_rfl,hz'.1⟩
        let k := Nat.find hex
        have hk : k ≤ N ∧ v k ≤ z.val 1 := Nat.find_spec hex
        have hk₀ : 0 < k := by
          refine Nat.pos_of_ne_zero (fun he₀ ↦ ht (le_antisymm hz'.2 ?_))
          simpa only [he₀] using hk.2
        let j := k-1
        have hj : j+1 = k := Nat.sub_add_cancel hk₀
        have hjk : j < k := by omega
        have hmin := Nat.find_min hex hjk
        have hzj : z.val 1 ∈ Icc (v (j+1)) (v j) :=
          ⟨hj.symm ▸ hk.2,le_of_not_ge (fun hh ↦ hmin ⟨hjk.le.trans hk.1,hh⟩)⟩
        rw [hgv,show f (z.val 1) = _ from FiniteLinearCrosscut.graph_eq_piece u v hv (hjk.trans_le hk.1) hzj] at hb
        exact add_nonneg (hgraph j z hzj hb) hε.le
    · exact sub_nonneg.mpr (lt_min_iff.mp hN).2.le
    · exact sub_le_sub_right (hy.trans (min_le_right _ _)) _
    · exact (carpet_mem_unit x 0).1
    · rw [hgv]
      exact (hx.trans (min_le_left _ _)).trans (hg _ ⟨(lt_min_iff.mp hN).2.le,hy.trans (min_le_right _ _)⟩).1
  by_contra! h
  have hp : 0 < -H x/2 := by linarith only [h]
  linarith only [h,hε (-H x/2) hp]

end AttainmentCarpet
