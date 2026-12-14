module

public import AttainmentCarpet.FaceBoundaryGreen
public import AttainmentCarpet.BottomFaceCutoff

/-!
# Variation controls the bottom boundary pairing

The constant part of the limiting bottom voltage cancels. The remaining
pairing is bounded by the maximum residual times the full variation,
including the jumps at the two bottom corners.
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet

theorem bottom_sum_by_parts_bound (N : ℕ) (g f : ℕ → ℝ)
    (hf₀ : f 0 = 0) (hfN : f N = 0)
    {v ε : ℝ} (hg : ∀ i < N, |g i-v| ≤ ε) :
    |∑ i ∈ Finset.range N, (g (i+1)-g i)*f (i+1)| ≤
      ε * ∑ i ∈ Finset.range N, |f (i+1)-f i| := by
  have he (m : ℕ) :
      (∑ i ∈ Finset.range m, (g (i+1)-g i)*f (i+1)) +
        (∑ i ∈ Finset.range m, (g i-v)*(f (i+1)-f i)) =
          (g m-v)*f m-(g 0-v)*f 0 := by
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Finset.sum_range_succ]
      linarith only [ih,show
        (g (m+1)-g m)*f (m+1)+(g m-v)*(f (m+1)-f m) =
          (g (m+1)-v)*f (m+1)-(g m-v)*f m by ring]
  have h := he N
  rw [hf₀,hfN,mul_zero,mul_zero,sub_zero,add_eq_zero_iff_eq_neg] at h
  rw [h,abs_neg,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply Finset.sum_le_sum
  intro i hi
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hg i (Finset.mem_range.mp hi)) (abs_nonneg _)

theorem bottom_square_trace_variation_le (N : ℕ) (f : ℕ → ℝ)
    (hf : ∀ i ≤ N, f i ∈ Icc 0 1) :
    (∑ i ∈ Finset.range N, |f (i+1)^2-f i^2|) ≤
      2 * ∑ i ∈ Finset.range N, |f (i+1)-f i| := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have h := Finset.mem_range.mp hi
  have hn := add_nonneg (hf _ h).1 (hf _ h.le).1
  have hb : f (i+1)+f i ≤ 2 := by linarith only [(hf _ h).2,(hf _ h.le).2]
  rw [sq_sub_sq,abs_mul,abs_of_nonneg hn,mul_comm (2:ℝ)]
  simpa only [mul_comm (f (i+1)+f i)] using mul_le_mul_of_nonneg_left hb (abs_nonneg (f (i+1)-f i))

private theorem bottom_edge_mem {n i : ℕ} (hi : i+1 < 3^n) :
    let e := (SquareSide.bottom.portVertex n ⟨i,hi.le⟩,
      SquareSide.bottom.portVertex n ⟨i+1,hi⟩)
    e ∈ (edges n).filter (fun e ↦ e.2.val.2.val = 0) := by
  apply Finset.mem_filter.mpr
  exact ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl ⟨rfl,rfl⟩⟩,rfl⟩

theorem grid_bottom_pairing_le_trace_variation {n : ℕ}
    (g : Vertex n → ℝ) (T : GridFace n → ℝ)
    {v ε : ℝ}
    (hg : ∀ i : Fin (3^n), |g (SquareSide.bottom.portVertex n i)-v| ≤ ε)
    (hf₀ : faceCornerArray T 0 0 = 0) (hfN : faceCornerArray T (3^n) 0 = 0) :
    |∑ e ∈ (edges n).filter (fun e ↦ e.2.val.2.val = 0),
        (g e.2-g e.1)*T (rightFace e)| ≤
      ε * ∑ i ∈ Finset.range (3^n), |faceCornerArray T (i+1) 0-faceCornerArray T i 0| := by
  classical
  let N := 3^n
  let V (i : ℕ) := if hi : i < N then g (SquareSide.bottom.portVertex n ⟨i,hi⟩) else v
  let f (i : ℕ) := faceCornerArray T i 0
  have hV (i : ℕ) (hi : i < N) : |V i-v| ≤ ε := by
    dsimp only [V]
    rw [dite_eq_left hi]
    exact hg _
  let H (e : Vertex n × Vertex n) := (g e.2-g e.1)*T (rightFace e)
  let P (i : ℕ) := (V (i+1)-V i)*f (i+1)
  have he :
      (∑ e ∈ (edges n).filter (fun e ↦ e.2.val.2.val = 0), H e) =
        ∑ i ∈ Finset.range (N-1), P i := by
    symm
    refine Finset.sum_bij (fun i hi ↦
      let h : i+1 < N := by have hi' := Finset.mem_range.mp hi; omega
      (SquareSide.bottom.portVertex n ⟨i,h.le⟩,SquareSide.bottom.portVertex n ⟨i+1,h⟩))
      (fun i hi ↦ bottom_edge_mem (by have hi' := Finset.mem_range.mp hi; omega)) ?_ ?_ ?_
    · intro i _ j _ h
      exact congrArg (fun e : Vertex n × Vertex n ↦ e.1.val.1.val) h
    · intro e he
      obtain ⟨hem,hrow⟩ := Finset.mem_filter.mp he
      have hN := e.2.val.1.isLt
      have hab := (Finset.mem_filter.mp hem).2
      rcases hab with ⟨hx,hy⟩ | ⟨hy,hx⟩
      · have ht : e.1.val.2.val = 0 := (congrArg Fin.val hy.symm).trans hrow
        have h₀ : e.1.val.1.val < N-1 := by omega
        refine ⟨_,Finset.mem_range.mpr h₀,Prod.ext ?_ ?_⟩
        · exact Subtype.ext (Prod.ext rfl (Fin.ext ht.symm))
        · exact Subtype.ext (Prod.ext (Fin.ext hx.symm) (Fin.ext hrow.symm))
      · omega
    · intro i hi
      have hi' : i+1 < N := by have hh := Finset.mem_range.mp hi; omega
      let e := (SquareSide.bottom.portVertex n ⟨i,hi'.le⟩,
        SquareSide.bottom.portVertex n ⟨i+1,hi'⟩)
      change P i = H e
      have hr : f (i+1) = T (rightFace e) := faceCornerArray_of_le T (rightCorner e)
      simp only [P,V,H,dite_eq_left hi',dite_eq_left (show i < N by omega),hr,e]
  have hN : 0 < N := grid_width_pos n
  have hlast : N-1+1 = N := Nat.sub_add_cancel hN
  have hfN' : f N = 0 := hfN
  have he' : (∑ i ∈ Finset.range N, P i) = ∑ i ∈ Finset.range (N-1), P i := by
    nth_rw 1 [← hlast]
    rw [Finset.sum_range_succ]
    simp only [P,hlast,hfN',mul_zero,add_zero]
  change |∑ e ∈ _, H e| ≤ ε * ∑ i ∈ Finset.range N, |f (i+1)-f i|
  rw [he,← he']
  exact bottom_sum_by_parts_bound N V f hf₀ hfN hV

theorem grid_bottom_reciprocal_pairing_le {n : ℕ}
    (g : Vertex n → ℝ) (χ H : GridFace n → ℝ)
    {v ε d : ℝ} (hε : 0 ≤ ε) (hd : 0 < d)
    (hg : ∀ i : Fin (3^n), |g (SquareSide.bottom.portVertex n i)-v| ≤ ε)
    (hH : ∀ e ∈ (edges n).filter (fun e ↦ e.2.val.2.val = 0), H (rightFace e) = d)
    (hχ : ∀ f, χ f ∈ Icc 0 1)
    (hf₀ : faceCornerArray χ 0 0 = 0) (hfN : faceCornerArray χ (3^n) 0 = 0)
    (hvar : (∑ i ∈ Finset.range (3^n), |faceCornerArray χ (i+1) 0-faceCornerArray χ i 0|) ≤ 2) :
    |∑ e ∈ (edges n).filter (fun e ↦ e.2.val.2.val = 0),
        (g e.2-g e.1)*((χ (rightFace e))^2/H (rightFace e))| ≤ 4*ε/d := by
  let f (i : ℕ) := faceCornerArray χ i 0
  let T (a : GridFace n) := (χ a)^2
  have htrace (i : ℕ) (hi : i ≤ 3^n) : faceCornerArray T i 0 = (f i)^2 := by
    rw [faceCornerArray_at T hi (Nat.zero_le _)]
    dsimp only [T,f]
    rw [faceCornerArray_at χ hi (Nat.zero_le _)]
  have hF (i : ℕ) (hi : i ≤ 3^n) : f i ∈ Icc 0 1 := by
    dsimp only [f]
    rw [faceCornerArray_at χ hi (Nat.zero_le _)]
    exact hχ _
  have h₀ : faceCornerArray T 0 0 = 0 := by
    rw [htrace _ (Nat.zero_le _)]
    change (faceCornerArray χ 0 0)^2 = 0
    simp only [hf₀,zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hN : faceCornerArray T (3^n) 0 = 0 := by
    rw [htrace _ le_rfl]
    change (faceCornerArray χ (3^n) 0)^2 = 0
    simp only [hfN,zero_pow (by decide : (2:ℕ) ≠ 0)]
  have hpair := grid_bottom_pairing_le_trace_variation g T hg h₀ hN
  have hVT : (∑ i ∈ Finset.range (3^n), |faceCornerArray T (i+1) 0-faceCornerArray T i 0|) ≤ 4 := by
    calc
      _ = ∑ i ∈ Finset.range (3^n), |(f (i+1))^2-(f i)^2| :=
        Finset.sum_congr rfl fun i hi ↦ by
          have h := Finset.mem_range.mp hi
          rw [htrace _ h,htrace _ h.le]
      _ ≤ 2 * ∑ i ∈ Finset.range (3^n), |f (i+1)-f i| := bottom_square_trace_variation_le _ f hF
      _ ≤ _ := (mul_le_mul_of_nonneg_left hvar zero_le_two).trans_eq (by norm_num)
  have he :
      (∑ e ∈ (edges n).filter (fun e ↦ e.2.val.2.val = 0),
        (g e.2-g e.1)*((χ (rightFace e))^2/H (rightFace e))) =
        (∑ e ∈ (edges n).filter (fun e ↦ e.2.val.2.val = 0), (g e.2-g e.1)*T (rightFace e))/d := by
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun e he ↦ by rw [hH e he,mul_div_assoc]
  rw [he,abs_div,abs_of_pos hd]
  apply div_le_div_of_nonneg_right _ hd.le
  exact (hpair.trans (mul_le_mul_of_nonneg_left hVT hε)).trans_eq (mul_comm _ _)

end AttainmentCarpet
