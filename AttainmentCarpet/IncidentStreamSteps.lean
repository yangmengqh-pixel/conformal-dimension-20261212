module

public import AttainmentCarpet.StreamOscillation

/-!
# Connect all incident stream values of a connected set of vertices

Going around a fine cell crosses a neighboring retained edge or a unit
segment on which the corner array has equal endpoint values. Adjacent
cells share a corner, so this construction works along a side path.
-/

public section

open Relation
open scoped BigOperators

namespace AttainmentCarpet

private instance {n : ℕ} (S : ℕ → ℕ → ℝ) (φ : Vertex n → ℝ) :
    Std.Symm (StreamStepInCore S φ) where
  symm _ _ h := by
    obtain ⟨e, he, h₁, h₂, hI⟩ := h
    rw [min_comm, max_comm] at hI
    exact ⟨e, he, h₁, h₂, hI⟩

private theorem streamSteps_up {n : ℕ} {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S) {φ : Vertex n → ℝ} {i j : ℕ}
    (hi : 0 < i) (hi' : i < 3 ^ n) (hj : j < 3 ^ n)
    (hφ : ∀ e ∈ edges n, CrossesUpward e i j → φ e.1 = 1 ∧ φ e.2 = 1) :
    ReflTransGen (StreamStepInCore S φ) (S i j) (S i (j + 1)) := by
  by_cases hk : ∃ e ∈ edges n, CrossesUpward e i j
  · obtain ⟨e, he, hc⟩ := hk
    obtain ⟨h₁, h₂⟩ := hφ e he hc
    obtain ⟨ha, hb, hc, hd⟩ := hc
    refine .single ⟨e, he, h₁, h₂, ?_⟩
    simp only [streamInterval, rightCorner, leftCorner, ha, hb, hc, hd]
  · have hJ : horizontalCurrent J i j = 0 := Finset.sum_eq_zero
      fun e he ↦ ite_eq_right (fun hc ↦ hk ⟨e, he, hc⟩)
    have h := hS.upStep i hi hi' j hj
    rw [hJ, sub_eq_zero] at h
    rw [h]

private theorem streamSteps_right {n : ℕ} {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S) {φ : Vertex n → ℝ} {i j : ℕ}
    (hi : i < 3 ^ n) (hj : j ≤ 3 ^ n)
    (hφ : ∀ e ∈ edges n, CrossesRightward e i j → φ e.1 = 1 ∧ φ e.2 = 1) :
    ReflTransGen (StreamStepInCore S φ) (S i j) (S (i + 1) j) := by
  by_cases hk : ∃ e ∈ edges n, CrossesRightward e i j
  · obtain ⟨e, he, hc⟩ := hk
    obtain ⟨h₁, h₂⟩ := hφ e he hc
    obtain ⟨ha, hb, hc, hd⟩ := hc
    refine .single ⟨e, he, h₁, h₂, ?_⟩
    simp only [streamInterval, rightCorner, leftCorner, ha, hb, hc, hd, min_comm, max_comm]
  · have hJ : verticalCurrent J i j = 0 := Finset.sum_eq_zero
      fun e he ↦ ite_eq_right (fun hc ↦ hk ⟨e, he, hc⟩)
    have h := hS.rightStep i hi j hj
    rw [hJ, neg_zero, sub_eq_zero] at h
    rw [h]

theorem streamSteps_around_vertex {n : ℕ} {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S) {φ : Vertex n → ℝ} (a : Vertex n)
    (hφ : φ a = 1) (hnear : ∀ b, (sideGraph n).Adj a b → φ b = 1)
    (hleft : 0 < a.val.1.val) (hright : a.val.1.val + 1 < 3 ^ n)
    {i j : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) :
    ReflTransGen (StreamStepInCore S φ) (S a.val.1.val a.val.2.val)
      (S (a.val.1.val + i) (a.val.2.val + j)) := by
  let x := a.val.1.val
  let y := a.val.2.val
  have hlo : ReflTransGen (StreamStepInCore S φ) (S x y) (S (x + 1) y) := by
    apply streamSteps_right hS a.val.1.isLt a.val.2.isLt.le
    intro e he hc
    have h₂ : e.2 = a := gridPosition_injective n (Prod.ext hc.2.2.2 hc.2.2.1)
    subst a
    exact ⟨hnear e.1 (Or.inr (Finset.mem_filter.mp he).2), hφ⟩
  have hwest : ReflTransGen (StreamStepInCore S φ) (S x y) (S x (y + 1)) := by
    apply streamSteps_up hS hleft a.val.1.isLt a.val.2.isLt
    intro e he hc
    have h₂ : e.2 = a := gridPosition_injective n (Prod.ext hc.2.2.1 hc.2.2.2)
    subst a
    exact ⟨hnear e.1 (Or.inr (Finset.mem_filter.mp he).2), hφ⟩
  have heast : ReflTransGen (StreamStepInCore S φ) (S (x + 1) y) (S (x + 1) (y + 1)) := by
    apply streamSteps_up hS (Nat.succ_pos _) hright a.val.2.isLt
    intro e he hc
    have h₁ : e.1 = a := gridPosition_injective n
      (Prod.ext (Nat.add_right_cancel hc.1) hc.2.1)
    subst a
    exact ⟨hφ, hnear e.2 (Or.inl (Finset.mem_filter.mp he).2)⟩
  have hi' : i = 0 ∨ i = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
  · exact .refl
  · exact hwest
  · exact hlo
  · exact hlo.trans heast

theorem streamSteps_of_connected_vertices {n : ℕ} {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S) {φ : Vertex n → ℝ} {P : Vertex n → Prop}
    (hφ : ∀ a, P a → φ a = 1)
    (hnear : ∀ a, P a → ∀ b, (sideGraph n).Adj a b → φ b = 1)
    (hφ₀ : ∀ a : Vertex n, a.val.1.val = 0 → φ a = 0)
    (hφ₁ : ∀ a : Vertex n, a.val.1.val + 1 = 3 ^ n → φ a = 0)
    {a b : Vertex n} (ha : P a) (hb : P b)
    (hab : ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ P u ∧ P v) a b)
    {i j u v : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) (hu : u ≤ 1) (hv : v ≤ 1) :
    ReflTransGen (StreamStepInCore S φ) (S (a.val.1.val + i) (a.val.2.val + j))
      (S (b.val.1.val + u) (b.val.2.val + v)) := by
  let F (a : Vertex n) := S a.val.1.val a.val.2.val
  have hcorner (a : Vertex n) (ha : P a) (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1) :
      ReflTransGen (StreamStepInCore S φ) (F a) (S (a.val.1.val + i) (a.val.2.val + j)) := by
    apply streamSteps_around_vertex hS a (hφ a ha) (hnear a ha) _ _ hi hj
    · apply Nat.pos_of_ne_zero
      exact fun he ↦ one_ne_zero ((hφ a ha).symm.trans (hφ₀ a he))
    · apply lt_of_le_of_ne a.val.1.isLt
      exact fun he ↦ one_ne_zero ((hφ a ha).symm.trans (hφ₁ a he))
  have hs {c d : Vertex n} (hc : P c) (hd : P d) (he : IsSideEdge c d) :
      ReflTransGen (StreamStepInCore S φ) (F c) (F d) := by
    rcases he with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · have h := hcorner c hc 1 0 (by decide) (by decide)
      rw [← hx, ← hy, Nat.add_zero] at h
      exact h
    · have h := hcorner c hc 0 1 (by decide) (by decide)
      rw [← hx, ← hy, Nat.add_zero] at h
      exact h
  have hbase : ReflTransGen (StreamStepInCore S φ) (F a) (F b) := by
    clear hb
    induction hab with
    | refl => exact .refl
    | tail _ hstep ih =>
      refine ih.trans ?_
      rcases hstep.1 with h | h
      · exact hs hstep.2.1 hstep.2.2 h
      · exact symm (hs hstep.2.2 hstep.2.1 h)
  exact (symm (hcorner a ha i j hi hj)).trans (hbase.trans (hcorner b hb u v hu hv))

end AttainmentCarpet
