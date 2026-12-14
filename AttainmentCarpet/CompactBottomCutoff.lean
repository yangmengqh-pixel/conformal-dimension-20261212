module

public import AttainmentCarpet.BottomTracePairing
public import AttainmentCarpet.ModelLinkLimits
import Mathlib.Topology.Order.Compact

/-!
# A uniform cutoff on a compact bottom collar

The compact set stays away from the top and the vertical walls. It
may include bottom points. A fixed outer block size gives bounded
energy and bottom variation at all sufficiently fine depths.
-/

public section

open Set Filter
open scoped BigOperators

namespace AttainmentCarpet

theorem exists_uniform_bottom_face_cutoff_on_compact (E : Set Carpet) (hE : IsCompact E)
    (hO : ∀ x ∈ E, x.val 0 ∈ Ioo (0:ℝ) 1 ∧ x.val 1 < 1)
    {p κ : ℝ} (hp : 1 < p) (hκ : 0 < κ)
    (hcap : ∀ m > 0, κ ≤ oppositeColumnCapacity m p) :
    ∃ (V : Set Carpet) (C : ℝ), IsOpen V ∧ E ⊆ V ∧
      ∀ᶠ n in atTop, ∃ χ : GridFace n → ℝ,
        (∀ f, χ f ∈ Icc 0 1) ∧
        (∀ z : GridCorner n, z.val.1 = 0 ∨ z.val.1 = 3^n ∨ z.val.2 = 3^n → χ (Quot.mk _ z) = 0) ∧
        (∀ a : Vertex n, (gridCellInCarpet a ∩ V).Nonempty →
          ∀ f, CellTouchesFace a f → χ f = 1) ∧
        (∑ e ∈ edges n, |χ (leftFace e)-χ (rightFace e)|^(p/(p-1))) ≤ C ∧
        (∑ i ∈ Finset.range (3^n), |faceCornerArray χ (i+1) 0-faceCornerArray χ i 0|) ≤ 2 := by
  let g (j : Fin 2) (x : Carpet) := x.val j
  have hg (j : Fin 2) : Continuous (g j) := (PiLp.continuous_apply 2 _ j).comp continuous_subtypeVal
  let gap (x : Carpet) := min (g 0 x) (min (1-g 0 x) (1-g 1 x))
  have hgap : Continuous gap := (hg 0).min ((continuous_const.sub (hg 0)).min (continuous_const.sub (hg 1)))
  have hgp (x : Carpet) (hx : x ∈ E) : 0 < gap x := by
    have h := hO x hx
    exact lt_min h.1.1 (lt_min (sub_pos.mpr h.1.2) (sub_pos.mpr h.2))
  obtain ⟨δ,hδ,hδE⟩ : ∃ δ > 0, ∀ x ∈ E, δ < gap x := by
    rcases E.eq_empty_or_nonempty with rfl | hn
    · exact ⟨1,zero_lt_one,by simp⟩
    obtain ⟨x,hx,hmin⟩ := hE.exists_isMinOn hn hgap.continuousOn
    exact ⟨gap x/2,half_pos (hgp x hx),fun y hy ↦ (half_lt_self (hgp x hx)).trans_le (hmin hy)⟩
  let V : Set Carpet := {x | δ < gap x}
  have hV : IsOpen V := isOpen_lt continuous_const hgap
  obtain ⟨k,hk,hmesh⟩ : ∃ k : ℕ, 0 < k ∧ 2*((3:ℝ)^k)⁻¹ < δ := by
    have h := ((tendsto_grid_mesh_zero.const_mul (2:ℝ)).eventually_lt_const
      (show 2*0 < δ by simpa only [mul_zero] using hδ)).and (eventually_gt_atTop 0)
    obtain ⟨k,hk,hmesh⟩ := h.exists
    exact ⟨k,hmesh,hk⟩
  let q := p/(p-1)
  let C := ((3*(3^k-1)+1 : ℕ) : ℝ)*((2:ℝ)^(q-1)*κ^(1-q)+1)
  refine ⟨V,C,hV,hδE,?_⟩
  filter_upwards [eventually_gt_atTop k] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn.le
  have hm : 0 < m := by omega
  obtain ⟨χ,f,hχ,hb,ht,hplateau,hvar,hcost⟩ := exists_bottom_face_cutoff_on_grid hk hm hp hκ (hcap m hm)
  refine ⟨χ,hχ,hb,?_,hcost,?_⟩
  · rintro a ⟨x,hxa,hxV⟩ _ ⟨z,hz,rfl⟩
    have hgapx : δ < gap x := hxV
    have hx₀ : δ < x.val 0 := (lt_min_iff.mp hgapx).1
    have hupper (j : Fin 2) : x.val j < 1-δ := by
      have h := lt_min_iff.mp (lt_min_iff.mp hgapx).2
      fin_cases j
      · change x.val (0 : Fin 2) < 1-δ
        have h₀ : δ < 1-x.val 0 := h.1
        linarith only [h₀]
      · change x.val (1 : Fin 2) < 1-δ
        have h₁ : δ < 1-x.val 1 := h.2
        linarith only [h₁]
    have hscale : 2*(3:ℝ)^m < (3:ℝ)^(k+m)*δ := by
      have h := (div_lt_iff₀ (show (0:ℝ) < 3^k by positivity)).mp
        (by simpa only [div_eq_mul_inv] using hmesh)
      rw [pow_add,mul_right_comm]
      exact mul_lt_mul_of_pos_right (by simpa only [mul_comm δ] using h) (by positivity)
    have hpower : (3:ℝ)^(k+m) = (3:ℝ)^m + 3^m*((3^k-1 : ℕ):ℝ) := by
      rw [Nat.cast_sub (grid_width_pos k),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,pow_add]
      ring
    have hpos : (0:ℝ) < 3^(k+m) := by positivity
    have hd : (1:ℝ) ≤ 3^m := by exact_mod_cast grid_width_pos m
    have hQ := mem_gridSquare_iff.mp (gridCell_subset_gridSquare a hxa)
    have hl : 3^m ≤ z.val.1 := by
      have hL := mul_lt_mul_of_pos_left hx₀ hpos
      have hZ : (gridIndex a 0 : ℝ) ≤ z.val.1 := by exact_mod_cast hz.1
      have : (3:ℝ)^m ≤ z.val.1 := by linarith only [hscale,hL,(hQ 0).2,hZ,hd]
      exact_mod_cast this
    have hu (j : Fin 2) (u : ℕ) (hu : u ≤ gridIndex a j+1) : u ≤ 3^m*(3^k-1) := by
      have hR := mul_lt_mul_of_pos_left (hupper j) hpos
      rw [mul_sub,mul_one] at hR
      have hZ : (u:ℝ) ≤ gridIndex a j+1 := by exact_mod_cast hu
      have : (u:ℝ) ≤ (3:ℝ)^m*((3^k-1 : ℕ):ℝ) := by linarith only [hscale,hR,(hQ j).1,hZ,hd,hpower]
      exact_mod_cast this
    exact hplateau z ⟨hl,hu 0 _ hz.2.1⟩ (hu 1 _ hz.2.2.2)
  · have hf (i : ℕ) (hi : i ≤ 3^(k+m)) : faceCornerArray χ i 0 = f i :=
      (faceCornerArray_at χ hi (Nat.zero_le _)).trans (ht _ rfl)
    refine (le_of_eq ?_).trans hvar
    apply Finset.sum_congr rfl
    intro i hi
    have h := Finset.mem_range.mp hi
    rw [hf _ h,hf _ h.le]

end AttainmentCarpet
