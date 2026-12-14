module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A stream for a finite rectangular grid

This is the discrete integration step in Section 2. Positive horizontal
current gives positive upward stream increments. Positive vertical current
gives negative rightward stream increments.
-/

public section

open scoped BigOperators

namespace AttainmentCarpet

private theorem sum_range_sub_succ (f : ℕ → ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, (f (i + 1) - f i)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

/-- Integrating the rotated current on a rectangular grid gives a potential
when the incoming and outgoing currents balance at each cell center. -/
theorem exists_stream_of_rectangular_balance
    (width height : ℕ) (jx jy : ℕ → ℕ → ℝ)
    (hdiv : ∀ i < width, ∀ j < height,
      jx (i + 1) j - jx i j + (jy i (j + 1) - jy i j) = 0) :
    ∃ S : ℕ → ℕ → ℝ, S 0 0 = 0 ∧
      (∀ i < width, ∀ j ≤ height, S (i + 1) j - S i j = -jy i j) ∧
      (∀ i ≤ width, ∀ j < height, S i (j + 1) - S i j = jx i j) := by
  let S (i j : ℕ) := (∑ k ∈ Finset.range j, jx 0 k) - ∑ k ∈ Finset.range i, jy k j
  refine ⟨S, by simp [S], ?_, ?_⟩
  · intro i _ j _
    simp only [S, Finset.sum_range_succ]
    ring
  · intro i hi j hj
    have hstep (k : ℕ) (hk : k ∈ Finset.range i) :
        jy k j - jy k (j + 1) = jx (k + 1) j - jx k j := by
      exact (by linarith only [hdiv k ((Finset.mem_range.mp hk).trans_le hi) j hj])
    have hsum : (∑ k ∈ Finset.range i, jy k j) - ∑ k ∈ Finset.range i, jy k (j + 1) =
        jx i j - jx 0 j := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.sum_congr rfl hstep).trans (sum_range_sub_succ (fun k ↦ jx k j) i)
    simp only [S, Finset.sum_range_succ]
    linarith only [hsum]

/-- Integrate a closed rectangular current with zero stream on all four sides. -/
theorem exists_stream_of_rectangular_closed_balance
    (width height : ℕ) (jx jy : ℕ → ℕ → ℝ)
    (hdiv : ∀ i < width, ∀ j < height,
      jx (i + 1) j - jx i j + (jy i (j + 1) - jy i j) = 0)
    (hjx : ∀ i, i = 0 ∨ i = width → ∀ j, jx i j = 0)
    (hjy : ∀ i j, j = 0 ∨ j = height → jy i j = 0) :
    ∃ S : ℕ → ℕ → ℝ,
      (∀ i ≤ width, S i 0 = 0 ∧ S i height = 0) ∧
      (∀ j ≤ height, S 0 j = 0 ∧ S width j = 0) ∧
      (∀ i < width, ∀ j ≤ height, S (i + 1) j - S i j = -jy i j) ∧
      (∀ i ≤ width, ∀ j < height, S i (j + 1) - S i j = jx i j) := by
  obtain ⟨S, h₀, hx, hy⟩ := exists_stream_of_rectangular_balance width height jx jy hdiv
  have hb (i : ℕ) (hi : i ≤ width) : S i 0 = 0 := by
    induction i with
    | zero => exact h₀
    | succ i ih =>
      have h := hx i hi 0 (Nat.zero_le _)
      rw [hjy i 0 (Or.inl rfl), neg_zero, sub_eq_zero] at h
      exact h.trans (ih (Nat.le_of_succ_le hi))
  have hs (i : ℕ) (hi : i = 0 ∨ i = width) (j : ℕ) (hj : j ≤ height) : S i j = 0 := by
    have hi' : i ≤ width := by omega
    induction j with
    | zero => exact hb i hi'
    | succ j ih =>
      have h := hy i hi' j hj
      rw [hjx i hi j, sub_eq_zero] at h
      exact h.trans (ih (Nat.le_of_succ_le hj))
  have ht (i : ℕ) (hi : i ≤ width) : S i height = 0 := by
    induction i with
    | zero => exact hs 0 (Or.inl rfl) _ le_rfl
    | succ i ih =>
      have h := hx i hi height le_rfl
      rw [hjy i height (Or.inr rfl), neg_zero, sub_eq_zero] at h
      exact h.trans (ih (Nat.le_of_succ_le hi))
  exact ⟨S, fun i hi ↦ ⟨hb i hi, ht i hi⟩, fun j hj ↦ ⟨hs 0 (Or.inl rfl) j hj, hs _ (Or.inr rfl) j hj⟩,
    hx, hy⟩

/-- When imbalance is confined to the two electrode columns, the flux at
each column cell can all be sent across that column's exterior side.
The bottom and top edges have no exterior flux, including at the corners. -/
theorem exists_stream_of_balance_off_electrodes
    {width height : ℕ} (hw : 1 < width) (jx jy : ℕ → ℕ → ℝ)
    (hjy₀ : ∀ i, jy i 0 = 0) (hjy₁ : ∀ i, jy i height = 0)
    (hdiv : ∀ i, 0 < i → i + 1 < width → ∀ j < height,
      jx (i + 1) j - jx i j + (jy i (j + 1) - jy i j) = 0) :
    ∃ S : ℕ → ℕ → ℝ,
      (∀ i ≤ width, S i 0 = 0) ∧
      (∀ i ≤ width, S i height = S 0 height) ∧
      (∀ i < width, ∀ j ≤ height, S (i + 1) j - S i j = -jy i j) ∧
      (∀ i, 0 < i → i < width → ∀ j < height, S i (j + 1) - S i j = jx i j) ∧
      (∀ j < height, S 0 (j + 1) - S 0 j =
        jx 1 j + (jy 0 (j + 1) - jy 0 j)) ∧
      (∀ j < height, S width (j + 1) - S width j =
        jx (width - 1) j - (jy (width - 1) (j + 1) - jy (width - 1) j)) := by
  let X (i j : ℕ) := if i = 0 then jx 1 j + (jy 0 (j + 1) - jy 0 j)
    else if i = width then jx (width - 1) j - (jy (width - 1) (j + 1) - jy (width - 1) j)
    else jx i j
  have hdiv' (i : ℕ) (hi : i < width) (j : ℕ) (hj : j < height) :
      X (i + 1) j - X i j + (jy i (j + 1) - jy i j) = 0 := by
    by_cases h₀ : i = 0
    · subst i
      simp only [X, Nat.zero_add, one_ne_zero, ite_false, ite_true, ite_eq_right hw.ne]
      ring
    by_cases h₁ : i + 1 = width
    · have hlast : width - 1 = i := by omega
      simp only [X, ite_eq_right h₀, h₁, ite_eq_right (by omega : width ≠ 0), ite_true,
        ite_eq_right hi.ne, hlast]
      ring
    · simp only [X, ite_eq_right h₀, Nat.add_one_ne_zero, ite_false, ite_eq_right hi.ne,
        ite_eq_right h₁]
      exact hdiv i (Nat.pos_of_ne_zero h₀) (lt_of_le_of_ne (by omega) h₁) j hj
  obtain ⟨S, hS₀, hSx, hSy⟩ := exists_stream_of_rectangular_balance width height X jy hdiv'
  have hrow (j : ℕ) (hj : j ≤ height) (hzero : ∀ i, jy i j = 0) :
      ∀ i ≤ width, S i j = S 0 j := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih =>
      intro hi
      have h := hSx i (Nat.lt_of_succ_le hi) j hj
      rw [hzero, neg_zero, sub_eq_zero] at h
      exact h.trans (ih (Nat.le_of_succ_le hi))
  refine ⟨S, fun i hi ↦ (hrow 0 (Nat.zero_le _) hjy₀ i hi).trans hS₀,
    hrow height le_rfl hjy₁, hSx, ?_, ?_, ?_⟩
  · intro i hpos hi j hj
    simpa only [X, ite_eq_right hpos.ne', ite_eq_right hi.ne] using hSy i hi.le j hj
  · intro j hj
    simpa only [X, ite_true] using hSy 0 (Nat.zero_le _) j hj
  · intro j hj
    simpa only [X, ite_eq_right (by omega : width ≠ 0), ite_true] using hSy width le_rfl j hj

end AttainmentCarpet
