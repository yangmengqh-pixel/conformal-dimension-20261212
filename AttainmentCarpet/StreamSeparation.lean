module

public import AttainmentCarpet.CirculationStream
public import AttainmentCarpet.VertexModulus
import Mathlib.Logic.Relation

/-!
# A nonzero change of auxiliary stream forces an intersection

If a vertex is incident to no current, its four corner values coincide.
Consecutive vertices share corners. Thus a path between distinct
stream values must meet a vertex carrying current.
-/

public section

open Relation

namespace AttainmentCarpet

/-- Every original edge incident to this vertex has zero current. -/
@[expose] def OffCurrent {n : ℕ} (J : Vertex n × Vertex n → ℝ) (a : Vertex n) : Prop :=
  ∀ e ∈ edges n, e.1 = a ∨ e.2 = a → J e = 0

theorem corner_eq_of_offCurrent {n : ℕ} {J : Vertex n × Vertex n → ℝ} {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream J S)
    (hy : ∀ i ≤ 3 ^ n, ∀ j < 3 ^ n, S i (j + 1) - S i j = horizontalCurrent J i j)
    {a : Vertex n} (ha : OffCurrent J a) {i j : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) :
    S (a.val.1.val + i) (a.val.2.val + j) = S a.val.1.val a.val.2.val := by
  let x := a.val.1.val
  let y := a.val.2.val
  have hlo : S (x + 1) y = S x y := by
    have hzero : verticalCurrent J x y = 0 := by
      classical
      apply Finset.sum_eq_zero
      intro e he
      split_ifs with hc
      · exact ha e he (Or.inr (gridPosition_injective n (Prod.ext hc.2.2.2 hc.2.2.1)))
      · rfl
    have he := hS.rightStep x a.val.1.isLt y a.val.2.isLt.le
    rwa [hzero, neg_zero, sub_eq_zero] at he
  have hwest : S x (y + 1) = S x y := by
    have hzero : horizontalCurrent J x y = 0 := by
      classical
      apply Finset.sum_eq_zero
      intro e he
      split_ifs with hc
      · exact ha e he (Or.inr (gridPosition_injective n (Prod.ext hc.2.2.1 hc.2.2.2)))
      · rfl
    have he := hy x a.val.1.isLt.le y a.val.2.isLt
    rwa [hzero, sub_eq_zero] at he
  have heast : S (x + 1) (y + 1) = S (x + 1) y := by
    have hzero : horizontalCurrent J (x + 1) y = 0 := by
      classical
      apply Finset.sum_eq_zero
      intro e he
      split_ifs with hc
      · exact ha e he (Or.inl (gridPosition_injective n
          (Prod.ext (Nat.add_right_cancel hc.1) hc.2.1)))
      · rfl
    have he := hy (x + 1) a.val.1.isLt y a.val.2.isLt
    rwa [hzero, sub_eq_zero] at he
  have hi' : i = 0 ∨ i = 1 := by omega
  have hj' : j = 0 ∨ j = 1 := by omega
  rcases hi' with rfl | rfl <;> rcases hj' with rfl | rfl
  · rfl
  · exact hwest
  · exact hlo
  · exact heast.trans hlo

theorem stream_eq_along_path_offCurrent {n : ℕ} {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S)
    (hy : ∀ i ≤ 3 ^ n, ∀ j < 3 ^ n, S i (j + 1) - S i j = horizontalCurrent J i j)
    {P : Vertex n → Prop} (hP : ∀ a, P a → OffCurrent J a)
    {a b : Vertex n} (hab : ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ P u ∧ P v) a b) :
    S a.val.1.val a.val.2.val = S b.val.1.val b.val.2.val := by
  let F (a : Vertex n) := S a.val.1.val a.val.2.val
  have hstep {a b : Vertex n} (ha : P a) (he : IsSideEdge a b) : F a = F b := by
    rcases he with ⟨hx, hy'⟩ | ⟨hy', hx⟩
    · have h := corner_eq_of_offCurrent hS hy (hP a ha) (i := 1) (j := 0) (by decide) (by decide)
      rw [← hx, ← hy', Nat.add_zero] at h
      simpa only [F, hy'] using h.symm
    · have h := corner_eq_of_offCurrent hS hy (hP a ha) (i := 0) (j := 1) (by decide) (by decide)
      rw [← hx, ← hy', Nat.add_zero] at h
      simpa only [F, hx] using h.symm
  change F a = F b
  induction hab with
  | refl => rfl
  | tail _ h ih =>
    rcases h.1 with hdir | hdir
    · exact ih.trans (hstep h.2.1 hdir)
    · exact ih.trans (hstep h.2.2 hdir).symm

theorem exists_incident_current_of_unequal_stream_on_path {n : ℕ} {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S)
    (hy : ∀ i ≤ 3 ^ n, ∀ j < 3 ^ n, S i (j + 1) - S i j = horizontalCurrent J i j)
    {P : Vertex n → Prop} {a b : Vertex n} (ha : P a) (hb : P b)
    (hab : ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ P u ∧ P v) a b)
    {i j u v : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) (hu : u ≤ 1) (hv : v ≤ 1)
    (hne : S (a.val.1.val + i) (a.val.2.val + j) ≠ S (b.val.1.val + u) (b.val.2.val + v)) :
    ∃ c, P c ∧ ∃ e ∈ edges n, (e.1 = c ∨ e.2 = c) ∧ J e ≠ 0 := by
  by_contra h
  have hP (c : Vertex n) (hc : P c) : OffCurrent J c := fun e he hec ↦ by
    by_contra hne
    exact h ⟨c, hc, e, he, hec, hne⟩
  apply hne
  rw [corner_eq_of_offCurrent hS hy (hP a ha) hi hj, corner_eq_of_offCurrent hS hy (hP b hb) hu hv]
  exact stream_eq_along_path_offCurrent hS hy hP hab

end AttainmentCarpet
