module

public import AttainmentCarpet.FiniteFaces
import Mathlib.Tactic.Linarith

/-!
# A stream with zero exterior value for a closed current

Conservation at every vertex, including electrode vertices, permits
integration with zero stream on all four sides. The horizontal current
across a column gives its stream increment.
-/

public section

open scoped BigOperators

namespace AttainmentCarpet

theorem horizontalCurrent_eq_zero_of_outerSide {n : ℕ} (J : Vertex n × Vertex n → ℝ)
    {i : ℕ} (hi : i = 0 ∨ i = 3 ^ n) (j : ℕ) : horizontalCurrent J i j = 0 := by
  unfold horizontalCurrent CrossesUpward
  apply Finset.sum_eq_zero
  intro e _
  have hlt := e.2.val.1.isLt
  exact ite_eq_right (by omega)

theorem grid_divergence_eq_zero_of_conservative {n : ℕ} (J : Vertex n × Vertex n → ℝ)
    (hcharge : ∀ a, vertexCharge J a = 0) (i j : ℕ) :
    horizontalCurrent J (i + 1) j - horizontalCurrent J i j +
      (verticalCurrent J i (j + 1) - verticalCurrent J i j) = 0 := by
  by_cases he : ∃ a : Vertex n, gridPosition a = (i, j)
  · obtain ⟨a, ha⟩ := he
    change (a.val.1.val, a.val.2.val) = (i, j) at ha
    have h := vertexCharge_eq_neg_grid_divergence J a
    rw [hcharge a, eq_comm, neg_eq_zero] at h
    have hx : a.val.1.val = i := congrArg Prod.fst ha
    have hy : a.val.2.val = j := congrArg Prod.snd ha
    rw [hx, hy] at h
    exact h
  · rw [grid_divergence_eq_edge_sum]
    exact Finset.sum_eq_zero fun e _ ↦ by
      rw [ite_eq_right (fun h ↦ he ⟨e.1, h⟩), ite_eq_right (fun h ↦ he ⟨e.2, h⟩), sub_self]

theorem exists_stream_of_conservative_current {n : ℕ} (J : Vertex n × Vertex n → ℝ)
    (hcharge : ∀ a, vertexCharge J a = 0) :
    ∃ S : ℕ → ℕ → ℝ, IsGridStream J S ∧
      (∀ i ≤ 3 ^ n, S i 0 = 0 ∧ S i (3 ^ n) = 0) ∧
      (∀ j ≤ 3 ^ n, S 0 j = 0 ∧ S (3 ^ n) j = 0) ∧
      ∀ i ≤ 3 ^ n, ∀ j < 3 ^ n, S i (j + 1) - S i j = horizontalCurrent J i j := by
  have hver (i j : ℕ) (hj : j = 0 ∨ j = 3 ^ n) : verticalCurrent J i j = 0 := by
    unfold verticalCurrent CrossesRightward
    apply Finset.sum_eq_zero
    intro e _
    have hlt := e.2.val.2.isLt
    exact ite_eq_right (by omega)
  obtain ⟨S, hrows, hsides, hx, hy⟩ := exists_stream_of_rectangular_closed_balance
    (3 ^ n) (3 ^ n) (horizontalCurrent J) (verticalCurrent J)
    (fun i _ j _ ↦ grid_divergence_eq_zero_of_conservative J hcharge i j)
    (fun _ hi j ↦ horizontalCurrent_eq_zero_of_outerSide J hi j) hver
  refine ⟨S, ⟨?_, ?_, hx, fun i _ hi j hj ↦ hy i hi.le j hj⟩, hrows, hsides, hy⟩
  · exact fun i hi ↦ (hrows i hi).1.trans (hrows 0 (Nat.zero_le _)).1.symm
  · exact fun i hi ↦ (hrows i hi).2.trans (hrows 0 (Nat.zero_le _)).2.symm

theorem IsGridStream.upStep_of_constant_outerSides {n : ℕ} {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S)
    (hleft : ∀ j ≤ 3 ^ n, S 0 j = S 0 0)
    (hright : ∀ j ≤ 3 ^ n, S (3 ^ n) j = S (3 ^ n) 0)
    (i : ℕ) (hi : i ≤ 3 ^ n) (j : ℕ) (hj : j < 3 ^ n) :
    S i (j + 1) - S i j = horizontalCurrent J i j := by
  by_cases h₀ : i = 0
  · subst i
    rw [hleft _ hj, hleft _ hj.le, sub_self, horizontalCurrent_eq_zero_of_outerSide J (Or.inl rfl)]
  by_cases h₁ : i = 3 ^ n
  · subst i
    rw [hright _ hj, hright _ hj.le, sub_self, horizontalCurrent_eq_zero_of_outerSide J (Or.inr rfl)]
  exact hS.upStep i (Nat.pos_of_ne_zero h₀) (lt_of_le_of_ne hi h₁) j hj

theorem IsGridStream.charge_eq_zero_of_constant_outerSides {n : ℕ} {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S)
    (hleft : ∀ j ≤ 3 ^ n, S 0 j = S 0 0)
    (hright : ∀ j ≤ 3 ^ n, S (3 ^ n) j = S (3 ^ n) 0)
    (a : Vertex n) : vertexCharge J a = 0 := by
  rw [vertexCharge_eq_neg_grid_divergence]
  have hi := a.val.1.isLt
  have hj := a.val.2.isLt
  have hu₀ := hS.upStep_of_constant_outerSides hleft hright _ hi.le _ hj
  have hu₁ := hS.upStep_of_constant_outerSides hleft hright _ hi _ hj
  have hr₀ := hS.rightStep _ hi _ hj.le
  have hr₁ := hS.rightStep _ hi _ hj
  linarith only [hu₀, hu₁, hr₀, hr₁]

end AttainmentCarpet
