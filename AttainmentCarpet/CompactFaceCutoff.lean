module

public import AttainmentCarpet.InteriorFaceCutoff
public import AttainmentCarpet.ModelLinkLimits
import Mathlib.Topology.Order.Compact

/-!
# A uniform face cutoff on a compact interior region

The mesh of the outer block cycle is fixed by the distance of the compact
set from the model boundary. The remaining graph depth can tend to infinity.
-/

public section

open Set Filter
open scoped BigOperators

namespace AttainmentCarpet

theorem exists_uniform_interior_face_cutoff_on_compact (E : Set Carpet) (hE : IsCompact E)
    (hO : E ⊆ gridCellInterior (cornerVertex 0)) {p κ : ℝ} (hp : 1 < p) (hκ : 0 < κ)
    (hcap : ∀ m > 0, κ ≤ oppositeColumnCapacity m p) :
    ∃ (V : Set Carpet) (C : ℝ), IsOpen V ∧ E ⊆ V ∧
      ∀ᶠ n in atTop, ∃ χ : GridFace n → ℝ,
        (∀ f, χ f ∈ Icc 0 1) ∧ (∀ f ∈ boundaryFaces n, χ f = 0) ∧
        (∀ a : Vertex n, (gridCellInCarpet a ∩ V).Nonempty →
          ∀ f, CellTouchesFace a f → χ f = 1) ∧
        (∑ e ∈ edges n, |χ (leftFace e)-χ (rightFace e)|^(p/(p-1))) ≤ C := by
  let g (j : Fin 2) (x : Carpet) := x.val j
  have hg (j : Fin 2) : Continuous (g j) :=
    (PiLp.continuous_apply 2 _ j).comp continuous_subtypeVal
  have hunit (x : Carpet) (hx : x ∈ E) (j : Fin 2) : g j x ∈ Ioo (0:ℝ) 1 := by
    have h := hO hx j
    have h₀ : gridIndex (cornerVertex 0) j = 0 := by fin_cases j <;> rfl
    simpa only [h₀,Nat.cast_zero,pow_zero,one_mul,zero_add,g,mem_Ioo] using h
  let gap (x : Carpet) := min (min (g 0 x) (g 1 x)) (min (1-g 0 x) (1-g 1 x))
  have hgap : Continuous gap :=
    ((hg 0).min (hg 1)).min ((continuous_const.sub (hg 0)).min (continuous_const.sub (hg 1)))
  have hgp (x : Carpet) (hx : x ∈ E) : 0 < gap x := by
    exact lt_min (lt_min (hunit x hx 0).1 (hunit x hx 1).1)
      (lt_min (sub_pos.mpr (hunit x hx 0).2) (sub_pos.mpr (hunit x hx 1).2))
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
  let C := (4*(3^k-1) : ℕ)*((2:ℝ)^(q-1)*κ^(1-q)+1)
  refine ⟨V,C,hV,hδE,?_⟩
  filter_upwards [eventually_gt_atTop k] with n hn
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn.le
  have hm : 0 < m := by omega
  obtain ⟨χ,hχ,hw,hplateau,hcost⟩ := exists_interior_face_cutoff_on_grid hk hm hp hκ (hcap m hm)
  refine ⟨χ,hχ,hw,?_,hcost⟩
  rintro a ⟨x,hxa,hxV⟩ _ ⟨z,hz,rfl⟩
  have hs (j : Fin 2) : δ < x.val j ∧ x.val j < 1-δ := by
    have hx : δ < gap x := hxV
    have h₀ := lt_min_iff.mp hx
    fin_cases j
    · exact ⟨(lt_min_iff.mp h₀.1).1,by
        change x.val (0 : Fin 2) < 1-δ
        have h : δ < 1-x.val 0 := (lt_min_iff.mp h₀.2).1
        linarith only [h]⟩
    · exact ⟨(lt_min_iff.mp h₀.1).2,by
        change x.val (1 : Fin 2) < 1-δ
        have h : δ < 1-x.val 1 := (lt_min_iff.mp h₀.2).2
        linarith only [h]⟩
  have hscale : 2*(3:ℝ)^m < (3:ℝ)^(k+m)*δ := by
    have h := (div_lt_iff₀ (show (0:ℝ) < 3^k by positivity)).mp
      (by simpa only [div_eq_mul_inv] using hmesh)
    rw [pow_add,mul_right_comm]
    exact mul_lt_mul_of_pos_right (by simpa only [mul_comm δ] using h) (by positivity)
  have hpower : (3:ℝ)^(k+m) = (3:ℝ)^m + 3^m * ((3^k-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (grid_width_pos k),Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,pow_add]
    ring
  have hcore (j : Fin 2) (u : ℕ) (hu : gridIndex a j ≤ u ∧ u ≤ gridIndex a j+1) :
      u ∈ Icc (3^m) (3^m*(3^k-1)) := by
    have hq := mem_gridSquare_iff.mp (gridCell_subset_gridSquare a hxa) j
    have hpos : (0:ℝ) < 3^(k+m) := by positivity
    have hL := mul_lt_mul_of_pos_left (hs j).1 hpos
    have hR := mul_lt_mul_of_pos_left (hs j).2 hpos
    have hu₀ : (gridIndex a j : ℝ) ≤ u := by exact_mod_cast hu.1
    have hu₁ : (u : ℝ) ≤ gridIndex a j+1 := by exact_mod_cast hu.2
    have hd : (1:ℝ) ≤ 3^m := by exact_mod_cast grid_width_pos m
    have hZ₀ : (3:ℝ)^m ≤ u := by linarith only [hscale,hL,hq.2,hu₀,hd]
    have hZ₁ : (u : ℝ) ≤ (3:ℝ)^m*((3^k-1 : ℕ) : ℝ) := by
      rw [mul_sub, mul_one] at hR
      linarith only [hscale,hR,hq.1,hu₁,hd,hpower]
    exact ⟨by exact_mod_cast hZ₀,by exact_mod_cast hZ₁⟩
  exact hplateau z (hcore 0 _ ⟨hz.1,hz.2.1⟩) (hcore 1 _ ⟨hz.2.2.1,hz.2.2.2⟩)

end AttainmentCarpet
