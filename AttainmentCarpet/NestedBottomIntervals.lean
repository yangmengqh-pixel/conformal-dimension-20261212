module

public import AttainmentCarpet.TriadicBottomSquares
public import AttainmentCarpet.FiniteLinearCrosscut
public import AttainmentCarpet.ModelLinkLimits

/-!
# Nested bottom intervals and their crosscut segments

Each interval is a third of its predecessor. The segment joining the
two elevated midpoints stays in a fixed interior rectangle in the
coordinates of the parent square.
-/

public section

open Set Filter Function
open scoped Topology

namespace AttainmentCarpet

namespace BottomAddress

@[expose] def append (w v : BottomAddress) : BottomAddress :=
  ⟨w.depth+v.depth,⟨3^v.depth*w.index.val+v.index.val,by
    have hv := v.index.isLt
    have hw := Nat.mul_le_mul_left (3^v.depth) w.index.isLt
    change 3^v.depth*(w.index.val+1) ≤ 3^v.depth*3^w.depth at hw
    rw [pow_add,mul_comm (3^w.depth),Nat.mul_add,Nat.mul_one] at *
    omega⟩⟩

theorem append_length (w v : BottomAddress) : (w.append v).length = w.length*v.length := by
  simp only [length,append,pow_add,mul_inv]

theorem append_left (w v : BottomAddress) : (w.append v).left = w.left+w.length*v.left := by
  rw [left,append_length,left,left]
  change ((3^v.depth*w.index.val+v.index.val : ℕ) : ℝ)*(w.length*v.length) = _
  push_cast
  have hh : (3:ℝ)^v.depth*v.length = 1 := mul_inv_cancel₀ (by positivity)
  rw [add_mul]
  have h : (3:ℝ)^v.depth*w.index.val*(w.length*v.length) =
      (3:ℝ)^v.depth*v.length*(w.index.val*w.length) := by ring
  rw [h,hh,one_mul]
  ring

theorem append_embed (w v : BottomAddress) (x : ℝ × ℝ) :
    (w.append v).embed x = w.embed (v.embed x) := by
  simp only [embed,append_length,append_left]
  apply Prod.ext <;> dsimp only <;> ring

theorem vertex_append (w v : BottomAddress) :
    (w.append v).vertex = subcellVertex w.vertex v.vertex := by
  apply gridPosition_injective _
  apply Prod.ext
  · exact (gridIndex_subcellVertex w.vertex v.vertex 0).symm
  · have h := gridIndex_subcellVertex w.vertex v.vertex 1
    rw [w.vertex_index.2,v.vertex_index.2,mul_zero,add_zero] at h
    exact h.symm

theorem corner_left (k : ℕ) : (corner k).left = 0 := by simp [corner,left]

theorem corner_embed (k : ℕ) (x : ℝ × ℝ) :
    (corner k).embed x = (((3:ℝ)^k)⁻¹*x.1,((3:ℝ)^k)⁻¹*x.2) := by
  rw [embed,corner_left,zero_add]
  rfl

@[expose] noncomputable def centerX (w : BottomAddress) : ℝ := w.left+w.length/2
@[expose] noncomputable def centerY (w : BottomAddress) : ℝ := w.length/2

theorem centerY_child (w : BottomAddress) (i : Fin 3) : (w.child i).centerY = w.length/6 := by
  rw [centerY,child_length]
  ring

theorem exists_nested {P : BottomAddress → Prop} (w₀ : BottomAddress) (h₀ : P w₀)
    (h : ∀ w, P w → ∃ i : Fin 3, P (w.child i)) :
    ∃ (w : ℕ → BottomAddress), w 0 = w₀ ∧ (∀ j, P (w j)) ∧ ∀ j, ∃ i, w (j+1) = (w j).child i := by
  classical
  let next (w : {w : BottomAddress // P w}) : {w : BottomAddress // P w} :=
    ⟨w.val.child (h w.val w.property).choose,(h w.val w.property).choose_spec⟩
  let ws (j : ℕ) := (next^[j]) ⟨w₀,h₀⟩
  refine ⟨fun j ↦ (ws j).val,rfl,fun j ↦ (ws j).property,?_⟩
  intro j
  refine ⟨(h (ws j).val (ws j).property).choose,?_⟩
  simp only [ws,Function.iterate_succ_apply',next]

theorem nested_length (w : ℕ → BottomAddress) (hw : ∀ j, ∃ i, w (j+1) = (w j).child i)
    (j : ℕ) : (w j).length = (w 0).length*((3:ℝ)^j)⁻¹ := by
  induction j with
  | zero => simp
  | succ j ih =>
    obtain ⟨i,hi⟩ := hw j
    rw [hi,child_length,ih,pow_succ,mul_inv,div_eq_mul_inv,mul_assoc]

theorem nested_length_tendsto_zero (w : ℕ → BottomAddress)
    (hw : ∀ j, ∃ i, w (j+1) = (w j).child i) :
    Tendsto (fun j ↦ (w j).length) atTop (𝓝 0) := by
  simpa only [← nested_length w hw,mul_zero] using tendsto_grid_mesh_zero.const_mul (w 0).length

theorem nested_interval_mono (w : ℕ → BottomAddress)
    (hw : ∀ j, ∃ i, w (j+1) = (w j).child i) :
    Antitone (fun j ↦ (w j).interval) := by
  apply antitone_nat_of_succ_le
  intro j
  obtain ⟨i,hi⟩ := hw j
  rw [hi]
  exact (w j).child_interval_subset i

theorem exists_mem_all_nested_intervals (w : ℕ → BottomAddress)
    (hw : ∀ j, ∃ i, w (j+1) = (w j).child i) :
    ∃ x : ℝ, ∀ j, x ∈ (w j).interval := by
  have hw' := nested_interval_mono w hw
  have hC (j : ℕ) : IsCompact ((w j).interval) := isCompact_Icc
  have hN (j : ℕ) : ((w j).interval).Nonempty :=
    ⟨(w j).left,⟨le_rfl,(w j).left_lt_right.le⟩⟩
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed (fun j ↦ (w j).interval)
    (fun i j ↦ ⟨max i j,hw' (le_max_left _ _),hw' (le_max_right _ _)⟩) hN hC (fun i ↦ (hC i).isClosed)
  exact ⟨x,mem_iInter.mp hx⟩

theorem exists_nested_length_band (w : ℕ → BottomAddress)
    (hw : ∀ j, ∃ i, w (j+1) = (w j).child i) {y : ℝ}
    (hy : 0 < y) (hy₀ : y ≤ (w 0).length) :
    ∃ j, (w j).length/3 < y ∧ y ≤ (w j).length := by
  have h : ∃ j, (w j).length < y := ((nested_length_tendsto_zero w hw).eventually_lt_const hy).exists
  let N := Nat.find h
  have hN : (w N).length < y := Nat.find_spec h
  have hN₀ : 0 < N := by
    by_contra! h
    have he : N = 0 := Nat.eq_zero_of_le_zero h
    rw [he] at hN
    exact hN.not_ge hy₀
  let j := N-1
  have hj : j+1 = N := Nat.sub_add_cancel hN₀
  have hprev : y ≤ (w j).length := by
    apply le_of_not_gt
    exact Nat.find_min h (show j < N by omega)
  obtain ⟨i,hi⟩ := hw j
  rw [← hj,hi,child_length] at hN
  exact ⟨j,hN,hprev⟩

theorem segment_in_parent_rectangle (w : BottomAddress) (i : Fin 3) {y : ℝ}
    (hy : y ∈ Icc (w.child i).centerY w.centerY) :
    let x := (w.child i).centerX+(w.centerX-(w.child i).centerX)*
      ((y-(w.child i).centerY)/(w.centerY-(w.child i).centerY))
    ∃ z ∈ Icc (1/6:ℝ) (5/6) ×ˢ Icc (1/6:ℝ) (1/2), w.embed z = (x,y) := by
  intro x
  let L := w.length
  have hL : 0 < L := w.length_pos
  have hy₀ : L/6 ≤ y := (centerY_child w i).symm ▸ hy.1
  have hy₁ : y ≤ L/2 := hy.2
  have hden : 0 < w.centerY-(w.child i).centerY := by
    rw [centerY_child]
    change 0 < L/2-L/6
    linarith only [hL]
  let t := (y-(w.child i).centerY)/(w.centerY-(w.child i).centerY)
  have ht₁ : t ≤ 1 := by
    apply (div_le_iff₀ hden).mpr
    simpa only [one_mul] using sub_le_sub_right hy.2 (w.child i).centerY
  have ht : t ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr hy.1) hden.le,ht₁⟩
  let X := ((i.val : ℝ)/3+1/6)
  have hX₀ : (1/6:ℝ) ≤ X := le_add_of_nonneg_left (div_nonneg (Nat.cast_nonneg _) (by norm_num))
  have hi : (i.val : ℝ) ≤ 2 := by exact_mod_cast (show i.val ≤ 2 by have := i.isLt; omega)
  have hX₁ : X ≤ (5/6:ℝ) := by dsimp [X]; linarith only [hi]
  have hxchild : (w.child i).centerX = w.left+L*X := by
    rw [centerX,child_left,child_length]
    dsimp [L,X]
    ring
  let u := (1-t)*X+t/2
  have hu : u ∈ Icc (1/6:ℝ) (5/6) := by
    have h₀ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hX₀)
    have h₁ := mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr hX₁)
    exact ⟨by dsimp [u]; nlinarith only [h₀,ht.1],by dsimp [u]; nlinarith only [h₁,ht.1]⟩
  refine ⟨(u,y/L),⟨hu,?_⟩,?_⟩
  · exact ⟨(le_div_iff₀ hL).mpr (by linarith only [hy₀]),(div_le_iff₀ hL).mpr (by linarith only [hy₁])⟩
  · apply Prod.ext
    · change w.left+L*u = (w.child i).centerX+(w.centerX-(w.child i).centerX)*t
      rw [hxchild]
      change _ = w.left+L*X+((w.left+L/2)-(w.left+L*X))*t
      dsimp [u]
      ring
    · change L*(y/L) = y
      exact mul_div_cancel₀ _ hL.ne'

end BottomAddress

end AttainmentCarpet
