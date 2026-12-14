module

public import AttainmentCarpet.FiniteFaces

/-!
# Scalar transformations of streams

Composing a grid stream with a scalar function preserves equality across
missing edges. Its rotated differences on the retained edges then satisfy
the same grid equations. This applies in particular to step functions at
arbitrary stream levels.
-/

public section

open scoped BigOperators

namespace AttainmentCarpet

/-- A corner array gives a grid stream when it is constant on the bottom
and top and agrees across each missing primal edge. -/
theorem IsGridStream.of_missing_steps {n : ℕ} {T : ℕ → ℕ → ℝ}
    (hbot : ∀ i ≤ 3 ^ n, T i 0 = T 0 0)
    (htop : ∀ i ≤ 3 ^ n, T i (3 ^ n) = T 0 (3 ^ n))
    (hx : ∀ i < 3 ^ n, ∀ j ≤ 3 ^ n,
      (¬ ∃ e ∈ edges n, CrossesRightward e i j) → T (i + 1) j = T i j)
    (hy : ∀ i, 0 < i → i < 3 ^ n → ∀ j < 3 ^ n,
      (¬ ∃ e ∈ edges n, CrossesUpward e i j) → T i (j + 1) = T i j) :
    IsGridStream (rotatedCurrent (n := n) T) T := by
  classical
  refine ⟨hbot, htop, ?_, ?_⟩
  · intro i hi j hj
    by_cases h : ∃ e ∈ edges n, CrossesRightward e i j
    · obtain ⟨e, he, hc⟩ := h
      rw [verticalCurrent_of_crosses _ he hc, rotatedCurrent_of_crossesRightward T hc, neg_sub]
    · have hzero : verticalCurrent (rotatedCurrent (n := n) T) i j = 0 := by
        unfold verticalCurrent
        exact Finset.sum_eq_zero fun e he ↦ ite_eq_right (fun hc ↦ h ⟨e, he, hc⟩)
      rw [hzero, neg_zero, sub_eq_zero]
      exact hx i hi j hj h
  · intro i hi him j hj
    by_cases h : ∃ e ∈ edges n, CrossesUpward e i j
    · obtain ⟨e, he, hc⟩ := h
      rw [horizontalCurrent_of_crosses _ he hc, rotatedCurrent_of_crossesUpward T hc]
    · have hzero : horizontalCurrent (rotatedCurrent (n := n) T) i j = 0 := by
        unfold horizontalCurrent
        exact Finset.sum_eq_zero fun e he ↦ ite_eq_right (fun hc ↦ h ⟨e, he, hc⟩)
      rw [hzero, sub_eq_zero]
      exact hy i hi him j hj h

theorem IsGridStream.comp {n : ℕ} {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S) (f : ℝ → ℝ) :
    let T (i j : ℕ) := f (S i j)
    IsGridStream (rotatedCurrent (n := n) T) T := by
  classical
  apply IsGridStream.of_missing_steps
    (fun i hi ↦ congrArg f (hS.bottom i hi)) (fun i hi ↦ congrArg f (hS.top i hi))
  · intro i hi j hj h
    have hzero : verticalCurrent J i j = 0 := by
      unfold verticalCurrent
      exact Finset.sum_eq_zero fun e he ↦ ite_eq_right (fun hc ↦ h ⟨e, he, hc⟩)
    have hEq := hS.rightStep i hi j hj
    rw [hzero, neg_zero, sub_eq_zero] at hEq
    exact congrArg f hEq
  · intro i hi him j hj h
    have hzero : horizontalCurrent J i j = 0 := by
      unfold horizontalCurrent
      exact Finset.sum_eq_zero fun e he ↦ ite_eq_right (fun hc ↦ h ⟨e, he, hc⟩)
    have hEq := hS.upStep i hi him j hj
    rw [hzero, sub_eq_zero] at hEq
    exact congrArg f hEq

/-- A rectangular stream has zero current charge at each interior vertex. -/
theorem IsGridStream.charge_eq_zero {n : ℕ} {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S) (a : Vertex n)
    (hleft : a.val.1.val ≠ 0) (hright : a.val.1.val + 1 ≠ 3 ^ n) :
    vertexCharge J a = 0 := by
  rw [vertexCharge_eq_neg_grid_divergence]
  have hi := a.val.1.isLt
  have hj := a.val.2.isLt
  have hu₀ := hS.upStep a.val.1.val (by omega) hi _ hj
  have hu₁ := hS.upStep (a.val.1.val + 1) (by omega) (by omega) _ hj
  have hr₀ := hS.rightStep a.val.1.val hi _ hj.le
  have hr₁ := hS.rightStep a.val.1.val hi _ hj
  linarith only [hu₀, hu₁, hr₀, hr₁]

/-- The Green pairing with a function taking electrode values zero and one
equals the stream height, even for nonlinear transformations of the stream. -/
theorem IsGridStream.pairing_eq_height {n : ℕ} (hn : 0 < n) {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S) {g : Vertex n → ℝ}
    (hg : HasElectrodeValues g) :
    (∑ e ∈ edges n, J e * (g e.2 - g e.1)) = S 0 (3 ^ n) - S 0 0 := by
  classical
  let D : FaceGraph (Vertex n × Vertex n) (Vertex n) := ⟨edges n, Prod.snd, Prod.fst⟩
  change (∑ e ∈ D.edges, J e * D.increment g e) = _
  rw [D.sum_increment_mul_eq_sum_faceSum, ← hS.sum_right_charge_eq_height hn]
  apply Finset.sum_congr rfl
  intro a _
  change vertexCharge J a * g a = if a.val.1.val + 1 = 3 ^ n then vertexCharge J a else 0
  by_cases hr : a.val.1.val + 1 = 3 ^ n
  · rw [ite_eq_left hr, hg.2 a hr, mul_one]
  rw [ite_eq_right hr]
  by_cases hl : a.val.1.val = 0
  · rw [hg.1 a hl, mul_zero]
  · rw [hS.charge_eq_zero a hl hr, zero_mul]

end AttainmentCarpet
