module

public import AttainmentCarpet.NestedBottomIntervals
public import AttainmentCarpet.WholeModelColumns
public import AttainmentCarpet.CrosscutComparison
public import AttainmentCarpet.CellBoundaries
public import AttainmentCarpet.AdjacentBankCells

/-!
# A finite upper bound for the stream ratio near the shared corner

The positive bottom increments choose a descending chain of thirds.
The stream estimates on that chain bound a vertical line. Comparison
on the resulting rectangle bounds a corner neighborhood.
-/

public section

open Set Filter Function

namespace AttainmentCarpet

@[expose] def carpetCoordinates (x : Carpet) : ℝ × ℝ := (x.val 0,x.val 1)

theorem continuous_carpetCoordinates : Continuous carpetCoordinates :=
  ((PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal).prodMk
    ((PiLp.continuous_apply 2 _ 1).comp continuous_subtypeVal)

theorem carpet_mem_unit (x : Carpet) (i : Fin 2) : x.val i ∈ Icc (0:ℝ) 1 :=
  (iInter_subset stage 0 x.property) i

theorem mem_corner_perimeter_coord {x : Carpet} (hx : x ∈ gridPerimeterInCarpet (cornerVertex 0)) :
    x.val 0 = 0 ∨ x.val 0 = 1 ∨ x.val 1 = 0 ∨ x.val 1 = 1 := by
  obtain ⟨_,i,h | h⟩ := mem_gridPerimeter_iff.mp hx <;> fin_cases i
  · exact Or.inl (by simpa [gridIndex,cornerVertex] using h)
  · exact Or.inr (Or.inr (Or.inl (by simpa [gridIndex,cornerVertex] using h)))
  · exact Or.inr (Or.inl (by simpa [gridIndex,cornerVertex] using h))
  · exact Or.inr (Or.inr (Or.inr (by simpa [gridIndex,cornerVertex] using h)))

theorem BottomAddress.mem_gridCell_iff (w : BottomAddress) (x : Carpet) :
    x ∈ gridCellInCarpet w.vertex ↔ carpetCoordinates x ∈ w.square := by
  rw [gridCellInCarpet_iff_mem_gridSquare,mem_gridSquare_iff]
  have h₃ : (0:ℝ) < 3^w.depth := by positivity
  have hh (i : Fin 2) : (gridIndex w.vertex i : ℝ) ≤ (3:ℝ)^w.depth*x.val i ∧
      (3:ℝ)^w.depth*x.val i ≤ (gridIndex w.vertex i : ℝ)+1 ↔
      x.val i ∈ Icc ((gridIndex w.vertex i : ℝ)*w.length) (((gridIndex w.vertex i : ℝ)+1)*w.length) := by
    change _ ↔ x.val i ∈ Icc ((gridIndex w.vertex i : ℝ)/(3:ℝ)^w.depth)
      (((gridIndex w.vertex i : ℝ)+1)/(3:ℝ)^w.depth)
    rw [mem_Icc,div_le_iff₀ h₃,le_div_iff₀ h₃,mul_comm (x.val i)]
  constructor
  · intro h
    obtain ⟨hx₀,hx₁⟩ := (hh 0).mp (h 0)
    obtain ⟨hy₀,hy₁⟩ := (hh 1).mp (h 1)
    simp only [w.vertex_index.1,add_mul,one_mul] at hx₀ hx₁
    simp only [w.vertex_index.2,Nat.cast_zero,zero_mul,zero_add,one_mul] at hy₀ hy₁
    exact ⟨⟨hx₀,hx₁⟩,hy₀,hy₁⟩
  · rintro ⟨hx,hy⟩ i
    apply (hh i).mpr
    fin_cases i
    · change x.val 0 ∈ Icc ((gridIndex w.vertex 0 : ℝ)*w.length) (((gridIndex w.vertex 0 : ℝ)+1)*w.length)
      simpa only [w.vertex_index.1,add_mul,one_mul,BottomAddress.interval,BottomAddress.left,
        BottomAddress.right,carpetCoordinates] using hx
    · change x.val 1 ∈ Icc ((gridIndex w.vertex 1 : ℝ)*w.length) (((gridIndex w.vertex 1 : ℝ)+1)*w.length)
      simpa only [w.vertex_index.2,Nat.cast_zero,zero_mul,zero_add,one_mul,carpetCoordinates] using hy

theorem exists_stream_ratio_bound_above_height (S T : Carpet → ℝ) (hS : Continuous S) (hT : Continuous T)
    (hpos : ∀ x, 0 < x.val 1 → 0 < T x) {ε : ℝ} (hε : 0 < ε) :
    ∃ B > (0:ℝ), ∀ x, ε ≤ x.val 1 → S x ≤ B*T x := by
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  let E := {x : Carpet | ε ≤ x.val 1}
  have hE : IsCompact E := (isClosed_le continuous_const ((PiLp.continuous_apply 2 _ 1).comp continuous_subtypeVal)).isCompact
  rcases E.eq_empty_or_nonempty with h | h
  · exact ⟨1,zero_lt_one,fun x hx ↦ False.elim (by have he : x ∈ E := hx; rw [h] at he; exact he)⟩
  obtain ⟨x,hx,hmin⟩ := hE.exists_isMinOn h hT.continuousOn
  obtain ⟨y,hy,hmax⟩ := hE.exists_isMaxOn h hS.continuousOn
  have hTx : 0 < T x := hpos x (hε.trans_le hx)
  let A := max 1 (S y)
  let B := A/T x
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B,div_pos hA hTx,fun z hz ↦ ?_⟩
  have hB : 0 ≤ B := (div_pos hA hTx).le
  have hB' : B*T x = A := div_mul_cancel₀ _ hTx.ne'
  exact ((hmax hz).trans (le_max_right _ _)).trans (hB' ▸ mul_le_mul_of_nonneg_left (hmin hz) hB)

theorem exists_corner_stream_bound
    (S T : Carpet → ℝ) (hS : Continuous S) (hT : Continuous T)
    (hTpos : ∀ x, 0 < x.val 1 → 0 < T x)
    (hbottom : ∀ x, x.val 1 = 0 → S x = 0 ∧ T x = 0)
    (hseam : ∀ x, x.val 0 = 0 → S x = T x)
    (hpath : ∀ B ≥ (1:ℝ), ∀ x : Carpet, ∃ E : Set Carpet,
      IsPreconnected E ∧ x ∈ E ∧ (E ∩ gridPerimeterInCarpet (cornerVertex 0)).Nonempty ∧
      ∀ y ∈ E, B*T y-S y ≤ B*T x-S x)
    {α c C : ℝ} (hα : 0 < α) (hc : 0 < c) (hC : 0 < C)
    (d₁ d₂ : BottomAddress → ℝ) (hd₁ : ∀ w, 0 < d₁ w) (hd₂ : ∀ w, 0 < d₂ w)
    (f₁ f₂ : ℝ → ℝ) (ι : ℝ)
    (hinc : ∀ w, c*d₁ w ≤ w.increment f₁ ι ∧ w.increment f₂ ι ≤ C*d₂ w ∧ 0 < w.increment f₂ ι)
    (hbank : ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ w x, x ∈ gridCellInCarpet w.vertex →
      w.length/3 ≤ x.val 1 → S x ≤ b*(d₁ w)^α ∧ a*(d₂ w)^α ≤ T x) :
    ∃ (r B : ℝ), 0 < r ∧ 1 ≤ B ∧ ∀ x : Carpet, x.val 0 ≤ r → S x ≤ B*T x := by
  let w₀ : BottomAddress := ⟨1,⟨1,by decide⟩⟩
  have hw₀ : w₀.interval ⊆ Ioo (0:ℝ) 1 := by
    intro x hx
    have h₀ : w₀.left = (1:ℝ)/3 := by norm_num [w₀,BottomAddress.left,BottomAddress.length]
    have h₁ : w₀.right = (2:ℝ)/3 := by norm_num [w₀,BottomAddress.right,BottomAddress.left,BottomAddress.length]
    rw [BottomAddress.interval,h₀,h₁] at hx
    exact ⟨by linarith only [hx.1],by linarith only [hx.2]⟩
  let m := w₀.increment f₁ ι / w₀.increment f₂ ι
  have hm : 0 < m := div_pos ((mul_pos hc (hd₁ _)).trans_le (hinc w₀).1) (hinc w₀).2.2
  obtain ⟨w,hw₀',hw,hw'⟩ := BottomAddress.exists_nested w₀
    (P := fun w ↦ w.increment f₁ ι ≤ m*w.increment f₂ ι)
    (le_of_eq (div_mul_cancel₀ _ (hinc w₀).2.2.ne').symm)
    (fun w h ↦ w.exists_child_retaining_ratio f₁ f₂ ι m h)
  obtain ⟨x₀,hx₀⟩ := BottomAddress.exists_mem_all_nested_intervals w hw'
  have hx₀' : x₀ ∈ Ioo (0:ℝ) 1 := hw₀ (hw₀' ▸ hx₀ 0)
  let R := m*C/c
  have hR : 0 < R := div_pos (mul_pos hm hC) hc
  have hratio (j : ℕ) : d₁ (w j) ≤ R*d₂ (w j) := by
    have hh := (hinc (w j)).1.trans ((hw j).trans (mul_le_mul_of_nonneg_left (hinc (w j)).2.1 hm.le))
    rw [show R*d₂ (w j) = (m*(C*d₂ (w j)))/c by dsimp [R]; ring]
    apply (le_div_iff₀ hc).mpr
    exact (mul_comm _ _).le.trans hh
  obtain ⟨a,b,ha,hb,hbank'⟩ := hbank
  let bound := b*R^α/a
  have hbound : 0 < bound := div_pos (mul_pos hb (Real.rpow_pos_of_pos hR _)) ha
  have hline (x : Carpet) (hx : x.val 0 = x₀) (hy : 0 < x.val 1)
      (hy' : x.val 1 ≤ (w 0).length) : S x ≤ bound*T x := by
    obtain ⟨j,hj,hjy⟩ := BottomAddress.exists_nested_length_band w hw' hy hy'
    have hcell : x ∈ gridCellInCarpet (w j).vertex := by
      rw [BottomAddress.mem_gridCell_iff]
      refine ⟨?_,hy.le,hjy⟩
      change x.val 0 ∈ (w j).interval
      rw [hx]
      exact hx₀ j
    have h := hbank' (w j) x hcell hj.le
    have h₁ := Real.rpow_le_rpow (hd₁ (w j)).le (hratio j) hα.le
    rw [Real.mul_rpow hR.le (hd₂ (w j)).le] at h₁
    have h₂ := mul_le_mul_of_nonneg_left h.2 hbound.le
    apply h.1.trans ((mul_le_mul_of_nonneg_left h₁ hb.le).trans ?_)
    exact (show b*(R^α*(d₂ (w j))^α) = bound*(a*(d₂ (w j))^α) by
      dsimp [bound]; field_simp [ha.ne']).le.trans h₂
  let ε := min 1 (w 0).length
  have hε : 0 < ε := lt_min zero_lt_one (w 0).length_pos
  obtain ⟨m',hm',habove⟩ := exists_stream_ratio_bound_above_height S T hS hT hTpos hε
  let B := max 1 (max bound m')
  have hB : 1 ≤ B := le_max_left _ _
  have hB₀ : bound ≤ B := (le_max_left _ _).trans (le_max_right _ _)
  have hB₁ : m' ≤ B := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨x₀,B,hx₀'.1,hB,?_⟩
  intro x hx
  have hcomp := crosscut_chart_region_nonneg carpetCoordinates continuous_carpetCoordinates
    (fun y ↦ B*T y-S y) (gridPerimeterInCarpet (cornerVertex 0)) (hpath B hB)
    (fun _ ↦ x₀) continuous_const (η := 1)
  have hh := hcomp (by
    intro z hz h
    rcases mem_corner_perimeter_coord hz with he | he | he | he
    · exact h.2.2.1.ne' he
    · exact hx₀'.2.not_ge (he ▸ h.2.2.2.le)
    · exact h.1.ne' he
    · exact h.2.1.ne he) (by
    intro z _ _ _ _ h
    rcases h with hz | hz | hz | hz
    · rw [(hbottom z hz).1,(hbottom z hz).2,mul_zero,sub_zero]
    · have hεz : ε ≤ z.val 1 := (min_le_left _ _).trans_eq hz.symm
      exact sub_nonneg.mpr ((habove z hεz).trans (mul_le_mul_of_nonneg_right hB₁
        (hTpos z (hε.trans_le hεz)).le))
    · rw [hseam z hz]
      have hT₀ : 0 ≤ T z := by
        rcases (carpet_mem_unit z 1).1.eq_or_lt with he | he
        · rw [(hbottom z he.symm).2]
        · exact (hTpos z he).le
      exact sub_nonneg.mpr (le_mul_of_one_le_left hT₀ hB)
    · rcases (carpet_mem_unit z 1).1.eq_or_lt with he | he
      · rw [(hbottom z he.symm).1,(hbottom z he.symm).2,mul_zero,sub_zero]
      by_cases h : z.val 1 ≤ (w 0).length
      · exact sub_nonneg.mpr ((hline z hz he h).trans (mul_le_mul_of_nonneg_right hB₀ (hTpos z he).le))
      · exact sub_nonneg.mpr ((habove z ((min_le_right _ _).trans (le_of_not_ge h))).trans
          (mul_le_mul_of_nonneg_right hB₁ (hTpos z he).le)))
  exact sub_nonneg.mp (hh x (carpet_mem_unit x 1).1 (carpet_mem_unit x 1).2 (carpet_mem_unit x 0).1 hx)

end AttainmentCarpet
