module

public import AttainmentCarpet.CrosscutComparison

/-!
# A finite descending linear crosscut

Clamp each linear interpolant outside its height interval. The
clamped increments telescope on each segment and give a continuous
function on the real line.
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet

namespace FiniteLinearCrosscut

@[expose] noncomputable def piece (x y : ℕ → ℝ) (i : ℕ) (u : ℝ) : ℝ :=
  (x i-x (i+1))*min 1 (max 0 ((u-y (i+1))/(y i-y (i+1))))

@[expose] noncomputable def graph (x y : ℕ → ℝ) (N : ℕ) (u : ℝ) : ℝ :=
  x N+∑ i ∈ Finset.range N, piece x y i u

theorem piece_continuous (x y : ℕ → ℝ) (i : ℕ) : Continuous (piece x y i) :=
  continuous_const.mul (continuous_const.min (continuous_const.max
    ((continuous_id.sub continuous_const).div_const _)))

theorem graph_continuous (x y : ℕ → ℝ) (N : ℕ) : Continuous (graph x y N) :=
  continuous_const.add (continuous_finsetSum _ (fun i _ ↦ piece_continuous x y i))

theorem piece_zero_of_le (x y : ℕ → ℝ) {i : ℕ} (hi : y (i+1) < y i) {u : ℝ}
    (hu : u ≤ y (i+1)) : piece x y i u = 0 := by
  have hrs := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hu) (sub_nonneg.mpr hi.le)
  simp only [piece,max_eq_left hrs,min_eq_right zero_le_one,mul_zero]

theorem piece_full_of_le (x y : ℕ → ℝ) {i : ℕ} (hi : y (i+1) < y i) {u : ℝ}
    (hu : y i ≤ u) : piece x y i u = x i-x (i+1) := by
  have hrs : 1 ≤ (u-y (i+1))/(y i-y (i+1)) := by
    rw [le_div_iff₀ (sub_pos.mpr hi),one_mul]
    exact sub_le_sub_right hu _
  simp only [piece,max_eq_right (zero_le_one.trans hrs),min_eq_left hrs,mul_one]

theorem graph_eq_of_le_last (x y : ℕ → ℝ) (hy : StrictAnti y) {N : ℕ} {u : ℝ}
    (hu : u ≤ y N) : graph x y N u = x N := by
  rw [graph,Finset.sum_eq_zero (fun i hi ↦ piece_zero_of_le x y (hy (Nat.lt_succ_self _))
    (hu.trans (hy.antitone (Finset.mem_range.mp hi)))),add_zero]

theorem graph_eq_of_first_le (x y : ℕ → ℝ) (hy : StrictAnti y) {N : ℕ} {u : ℝ}
    (hu : y 0 ≤ u) : graph x y N u = x 0 := by
  induction N with
  | zero => simp [graph]
  | succ N ih =>
    rw [graph,Finset.sum_range_succ,piece_full_of_le x y (hy (Nat.lt_succ_self _))
      ((hy.antitone (Nat.zero_le _)).trans hu)]
    have hh : x N+∑ i ∈ Finset.range N, piece x y i u = x 0 := ih
    linarith only [hh]

theorem graph_eq_piece (x y : ℕ → ℝ) (hy : StrictAnti y) {N i : ℕ} (hi : i < N)
    {u : ℝ} (hu : u ∈ Icc (y (i+1)) (y i)) :
    graph x y N u =
      x (i+1)+(x i-x (i+1))*((u-y (i+1))/(y i-y (i+1))) := by
  induction N with
  | zero => omega
  | succ N ih =>
    by_cases h : i = N
    · subst i
      have hh := graph_eq_of_le_last x y hy hu.2
      have hz : (∑ k ∈ Finset.range N, piece x y k u) = 0 := by
        change x N+_ = x N at hh
        linarith only [hh]
      have hden := sub_pos.mpr (hy (Nat.lt_succ_self N))
      have h₀ := div_nonneg (sub_nonneg.mpr hu.1) hden.le
      have h₁ : (u-y (N+1))/(y N-y (N+1)) ≤ 1 :=
        (div_le_iff₀ hden).mpr (by simpa only [one_mul] using sub_le_sub_right hu.2 (y (N+1)))
      rw [graph,Finset.sum_range_succ,hz,zero_add,piece,max_eq_right h₀,min_eq_right h₁]
    · have hlt : i < N := by omega
      have hbot : y N ≤ u := (hy.antitone (Nat.succ_le_of_lt hlt)).trans hu.1
      rw [graph,Finset.sum_range_succ,piece_full_of_le x y (hy (Nat.lt_succ_self _)) hbot]
      have hh := ih hlt
      change x N+_ = _ at hh
      linarith only [hh]

end FiniteLinearCrosscut

end AttainmentCarpet
