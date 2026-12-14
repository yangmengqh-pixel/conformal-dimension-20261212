module

public import AttainmentCarpet.ModelBoundaryCoordinates
public import AttainmentCarpet.BottomIncrements
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# Triadic bottom addresses and their filled squares

A bottom address uses the increasing horizontal index. The geometry
of its three children agrees with the three increments of a bottom trace.
-/

public section

open Set Filter Function
open scoped Topology

namespace AttainmentCarpet

structure BottomAddress where
  depth : ℕ
  index : Fin (3^depth)

namespace BottomAddress

@[expose] noncomputable def length (w : BottomAddress) : ℝ := ((3:ℝ)^w.depth)⁻¹
@[expose] noncomputable def left (w : BottomAddress) : ℝ := w.index.val*w.length
@[expose] noncomputable def right (w : BottomAddress) : ℝ := w.left+w.length
@[expose] noncomputable def interval (w : BottomAddress) : Set ℝ := Icc w.left w.right
@[expose] noncomputable def square (w : BottomAddress) : Set (ℝ × ℝ) :=
  w.interval ×ˢ Icc 0 w.length
@[expose] noncomputable def embed (w : BottomAddress) (x : ℝ × ℝ) : ℝ × ℝ :=
  (w.left+w.length*x.1,w.length*x.2)

theorem length_pos (w : BottomAddress) : 0 < w.length := by dsimp [length]; positivity
theorem left_nonneg (w : BottomAddress) : 0 ≤ w.left := by dsimp [left,length]; positivity
theorem left_lt_right (w : BottomAddress) : w.left < w.right :=
  lt_add_of_pos_right _ w.length_pos

theorem right_le_one (w : BottomAddress) : w.right ≤ 1 := by
  have h : (w.index.val : ℝ)+1 ≤ (3:ℝ)^w.depth := by exact_mod_cast w.index.isLt
  have hd : (0:ℝ) < 3^w.depth := by positivity
  change (w.index.val : ℝ)*((3:ℝ)^w.depth)⁻¹+((3:ℝ)^w.depth)⁻¹ ≤ 1
  rw [show (w.index.val : ℝ)*((3:ℝ)^w.depth)⁻¹+((3:ℝ)^w.depth)⁻¹ =
      ((w.index.val : ℝ)+1)/((3:ℝ)^w.depth) by rw [div_eq_mul_inv,add_mul,one_mul],
    div_le_iff₀ hd,one_mul]
  exact h

@[expose] def child (w : BottomAddress) (i : Fin 3) : BottomAddress :=
  ⟨w.depth+1,⟨3*w.index.val+i.val,by
    rw [pow_succ]
    have := w.index.isLt
    have := i.isLt
    omega⟩⟩

@[expose] def corner (n : ℕ) : BottomAddress := ⟨n,⟨0,grid_width_pos n⟩⟩

theorem child_length (w : BottomAddress) (i : Fin 3) : (w.child i).length = w.length/3 := by
  change ((3:ℝ)^(w.depth+1))⁻¹ = _ 
  rw [pow_succ,mul_inv,div_eq_mul_inv]
  rfl

theorem child_left (w : BottomAddress) (i : Fin 3) :
    (w.child i).left = w.left+(i.val : ℝ)*(w.length/3) := by
  rw [left,child_length,left]
  change ((3*w.index.val+i.val : ℕ) : ℝ)*(w.length/3) = _
  push_cast
  ring

theorem child_right (w : BottomAddress) (i : Fin 3) :
    (w.child i).right = w.left+((i.val : ℝ)+1)*(w.length/3) := by
  rw [right,child_left,child_length]
  ring

theorem child_interval_subset (w : BottomAddress) (i : Fin 3) :
    (w.child i).interval ⊆ w.interval := by
  have hi : (i.val : ℝ)+1 ≤ 3 := by exact_mod_cast i.isLt
  have hi₀ : (0:ℝ) ≤ i.val := Nat.cast_nonneg _
  have hk := w.length_pos
  apply Icc_subset_Icc
  · rw [child_left]
    exact le_add_of_nonneg_right (mul_nonneg hi₀ (by positivity))
  · rw [child_right]
    change _ ≤ w.left+w.length
    have h := mul_le_mul_of_nonneg_right hi (by positivity : 0 ≤ w.length/3)
    linarith only [h]

theorem child_square_subset (w : BottomAddress) (i : Fin 3) :
    (w.child i).square ⊆ w.square :=
  prod_mono (w.child_interval_subset i) (Icc_subset_Icc le_rfl (by rw [child_length]; linarith only [w.length_pos]))

@[expose] def vertex (w : BottomAddress) : Vertex w.depth := SquareSide.bottom.portVertex _ w.index

theorem vertex_index (w : BottomAddress) : gridIndex w.vertex 0 = w.index.val ∧ gridIndex w.vertex 1 = 0 :=
  ⟨rfl,rfl⟩

theorem embed_coordinates (w : BottomAddress) (x : Carpet) :
    w.embed (x.val 0,x.val 1) =
      ((gridMapOnCarpet w.vertex x).val 0,(gridMapOnCarpet w.vertex x).val 1) := by
  apply Prod.ext
  · change w.left+w.length*x.val 0 = gridMap w.vertex x.val 0
    rw [gridMap_apply,w.vertex_index.1]
    simp only [left,length,div_eq_mul_inv]
    ring
  · change w.length*x.val 1 = gridMap w.vertex x.val 1
    rw [gridMap_apply,w.vertex_index.2,Nat.cast_zero,add_zero,div_eq_mul_inv]
    exact mul_comm _ _

@[expose] noncomputable def increment (w : BottomAddress) (u : ℝ → ℝ) (ι : ℝ) : ℝ :=
  ι*(u w.right-u w.left)

theorem increment_thirds (w : BottomAddress) (u : ℝ → ℝ) (ι : ℝ) :
    w.increment u ι = (w.child 0).increment u ι+(w.child 1).increment u ι+(w.child 2).increment u ι := by
  have h0 : (w.child 0).left = w.left := by rw [child_left]; simp
  have h1 : (w.child 0).right = (w.child 1).left := by rw [child_right,child_left]; norm_num
  have h2 : (w.child 1).right = (w.child 2).left := by rw [child_right,child_left]; norm_num
  have h3 : (w.child 2).right = w.right := by rw [child_right,right]; norm_num; ring
  simp only [increment,h0,h1,h2,h3]
  ring

theorem exists_child_retaining_increment (w : BottomAddress) (u v : ℝ → ℝ) (ι δ : ℝ)
    (h : δ*w.increment v ι ≤ w.increment u ι) :
    ∃ i : Fin 3, δ*(w.child i).increment v ι ≤ (w.child i).increment u ι := by
  rw [increment_thirds w u ι,increment_thirds w v ι] at h
  rcases le_three_of_sum_le δ _ _ _ _ _ _ h with h | h | h
  · exact ⟨0,h⟩
  · exact ⟨1,h⟩
  · exact ⟨2,h⟩

theorem exists_child_retaining_ratio (w : BottomAddress) (u v : ℝ → ℝ) (ι C : ℝ)
    (h : w.increment u ι ≤ C*w.increment v ι) :
    ∃ i : Fin 3, (w.child i).increment u ι ≤ C*(w.child i).increment v ι := by
  rw [increment_thirds w u ι,increment_thirds w v ι] at h
  by_contra! hbad
  rw [mul_add,mul_add] at h
  linarith only [h,hbad 0,hbad 1,hbad 2]

end BottomAddress

end AttainmentCarpet
