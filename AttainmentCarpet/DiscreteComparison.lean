module

public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Logic.Relation
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite comparison estimates

The face sublevel argument and the two pointwise identities used in the proof
of Proposition 6.1. The hypotheses here describe the finite variational problem.
-/

public section

open scoped BigOperators

namespace AttainmentCarpet

/-- Oriented edge incidences in a finite dual graph. Parallel edges are allowed. -/
structure FaceGraph (E F : Type*) where
  edges : Finset E
  left : E → F
  right : E → F

namespace FaceGraph

variable {E F : Type*} (D : FaceGraph E F)

/-- The left-minus-right increment on an original edge. -/
@[expose] def increment (g : F → ℝ) (e : E) : ℝ := g (D.left e) - g (D.right e)

/-- The coefficient of the face in the signed sum of edge incidences. -/
@[expose] noncomputable def faceSum (j : E → ℝ) (v : F) : ℝ := by
  classical
  exact ∑ e ∈ D.edges,
    ((if D.left e = v then j e else 0) - (if D.right e = v then j e else 0))

/-- Sum by parts for the left-minus-right incidence. In the planar fan the face
sum vanishes on bounded faces by telescoping the primal voltage increments. -/
theorem sum_increment_mul_eq_sum_faceSum [Fintype F] (j : E → ℝ) (ξ : F → ℝ) :
    (∑ e ∈ D.edges, j e * D.increment ξ e) = ∑ v : F, D.faceSum j v * ξ v := by
  classical
  symm
  calc
    (∑ v : F, D.faceSum j v * ξ v) =
        ∑ v : F, ∑ e ∈ D.edges,
          ((if D.left e = v then j e else 0) - (if D.right e = v then j e else 0)) * ξ v := by
      simp only [faceSum, Finset.sum_mul]
    _ = ∑ e ∈ D.edges, ∑ v : F,
          ((if D.left e = v then j e else 0) - (if D.right e = v then j e else 0)) * ξ v :=
      Finset.sum_comm
    _ = ∑ e ∈ D.edges, j e * D.increment ξ e := by
      apply Finset.sum_congr rfl
      intro e _
      simp only [increment, sub_mul, ite_mul, zero_mul, Finset.sum_sub_distrib,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_sub]

/-- Dual adjacency through an original edge, allowing traversal in either direction. -/
@[expose] def Adj (x y : F) : Prop :=
  ∃ e ∈ D.edges,
    (D.left e = x ∧ D.right e = y) ∨ (D.left e = y ∧ D.right e = x)

/-- Along the path all visited faces are in the initial face's weak sublevel. -/
@[expose] def SublevelReachable (g : F → ℝ) (x y : F) : Prop :=
  Relation.ReflTransGen (fun u v ↦ D.Adj u v ∧ g v ≤ g x) x y

/-- A weak sublevel component of a finite dual solution meets the boundary.
The third hypothesis is the interior Green identity for the difference equation. -/
theorem exists_sublevelReachable_boundary_of_reaches
    (B : Set F) (g : F → ℝ) (A : E → ℝ)
    (hconn : ∀ x, ∃ y ∈ B, Relation.ReflTransGen D.Adj x y)
    (hpos : ∀ e ∈ D.edges, g (D.left e) ≠ g (D.right e) → 0 < A e)
    (hgreen : ∀ ξ : F → ℝ, (∀ v ∈ B, ξ v = 0) →
      ∑ e ∈ D.edges, A e * D.increment g e * D.increment ξ e = 0)
    (x : F) : ∃ y ∈ B, D.SublevelReachable g x y := by
  classical
  by_contra hex
  let C : Set F := {y | D.SublevelReachable g x y}
  have hx : x ∈ C := Relation.ReflTransGen.refl
  have hle (y : F) (hy : y ∈ C) : g y ≤ g x := by
    change D.SublevelReachable g x y at hy
    unfold SublevelReachable at hy
    cases hy with
    | refl => exact le_rfl
    | tail _ hstep => exact hstep.2
  have hlt {u v : F} (hu : u ∈ C) (hv : v ∉ C) (huv : D.Adj u v) : g u < g v := by
    apply (hle u hu).trans_lt
    by_contra hn
    exact hv (Relation.ReflTransGen.tail hu ⟨huv, le_of_not_gt hn⟩)
  let ξ : F → ℝ := fun v ↦ if v ∈ C then 1 else 0
  have hzero : ∀ v ∈ B, ξ v = 0 := by
    intro v hv
    exact ite_eq_right (fun hc ↦ hex ⟨v, hv, hc⟩)
  obtain ⟨y, hy, hxy⟩ := hconn x
  have hyC : y ∉ C := fun hc ↦ hex ⟨y, hy, hc⟩
  have frontier : ∃ u v, u ∈ C ∧ v ∉ C ∧ D.Adj u v := by
    by_contra hnone
    have all (v : F) (hpath : Relation.ReflTransGen D.Adj x v) : v ∈ C := by
      induction hpath with
      | refl => exact hx
      | @tail u v _ huv hu =>
        by_contra hv
        exact hnone ⟨u, v, hu, hv, huv⟩
    exact hyC (all y hxy)
  have hcross (e : E) (he : e ∈ D.edges) :
      (D.left e ∈ C ∧ D.right e ∉ C) ∨ (D.right e ∈ C ∧ D.left e ∉ C) →
        A e * D.increment g e * D.increment ξ e < 0 := by
    rintro (⟨hl, hr⟩ | ⟨hr, hl⟩)
    · have h := hlt hl hr ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
      rw [increment, increment]
      simp only [ξ, ite_eq_left hl, ite_eq_right hr, sub_zero, mul_one]
      exact mul_neg_of_pos_of_neg (hpos e he h.ne) (sub_neg.mpr h)
    · have h := hlt hr hl ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
      rw [increment, increment]
      simp only [ξ, ite_eq_left hr, ite_eq_right hl, zero_sub, mul_neg, mul_one]
      exact neg_neg_of_pos (mul_pos (hpos e he h.ne.symm) (sub_pos.mpr h))
  have hnonpos (e : E) (he : e ∈ D.edges) :
      A e * D.increment g e * D.increment ξ e ≤ 0 := by
    by_cases hl : D.left e ∈ C <;> by_cases hr : D.right e ∈ C
    · simp [increment, ξ, hl, hr]
    · exact (hcross e he (Or.inl ⟨hl, hr⟩)).le
    · exact (hcross e he (Or.inr ⟨hr, hl⟩)).le
    · simp [increment, ξ, hl, hr]
  obtain ⟨u, v, hu, hv, e, he, hends⟩ := frontier
  have hnegative := hcross e he (by
    rcases hends with ⟨hl, hr⟩ | ⟨hl, hr⟩
    · exact Or.inl ⟨hl.symm ▸ hu, hr.symm ▸ hv⟩
    · exact Or.inr ⟨hr.symm ▸ hu, hl.symm ▸ hv⟩)
  have htotal : (∑ e ∈ D.edges, A e * D.increment g e * D.increment ξ e) < 0 := by
    simpa only [Finset.sum_const_zero] using Finset.sum_lt_sum hnonpos ⟨e, he, hnegative⟩
  rw [hgreen ξ hzero] at htotal
  exact (lt_irrefl 0) htotal

theorem exists_sublevelReachable_boundary
    (B : Set F) (hB : B.Nonempty) (g : F → ℝ) (A : E → ℝ)
    (hconn : ∀ x y, Relation.ReflTransGen D.Adj x y)
    (hpos : ∀ e ∈ D.edges, g (D.left e) ≠ g (D.right e) → 0 < A e)
    (hgreen : ∀ ξ : F → ℝ, (∀ v ∈ B, ξ v = 0) →
      ∑ e ∈ D.edges, A e * D.increment g e * D.increment ξ e = 0)
    (x : F) : ∃ y ∈ B, D.SublevelReachable g x y := by
  obtain ⟨v,hv⟩ := hB
  exact D.exists_sublevelReachable_boundary_of_reaches B g A
    (fun u ↦ ⟨v,hv,hconn u v⟩) hpos hgreen x

end FaceGraph

/-- Product identity for the finite equality test. -/
theorem equality_test_identity (X Y r s : ℝ) :
    (X - Y) * (r ^ 2 * X - s ^ 2 * Y) =
      (r * X - s * Y) ^ 2 - X * Y * (r - s) ^ 2 := by
  ring

/-- Rational form of the pointwise logarithmic test identity. -/
theorem reciprocal_test_identity {X Y : ℝ} (hX : X ≠ 0) (hY : Y ≠ 0) (r s : ℝ) :
    (X - Y) * (r ^ 2 / X - s ^ 2 / Y) =
      (r - s) ^ 2 - (r * Y - s * X) ^ 2 / (X * Y) := by
  field_simp [hX, hY]
  ring

/-- Summing the logarithmic test identity controls the plateau energy.
The finite Green identity in the manuscript gives the last sum by boundary data. -/
theorem plateau_energy_le {E : Type*} (edges : Finset E) (A X Y r s : E → ℝ)
    (hA : ∀ e ∈ edges, 0 ≤ A e) (hX : ∀ e ∈ edges, 0 < X e)
    (hY : ∀ e ∈ edges, 0 < Y e) :
    (∑ e ∈ edges.filter (fun e ↦ r e = 1 ∧ s e = 1),
        A e * ((X e - Y e) ^ 2 / (X e * Y e))) ≤
      (∑ e ∈ edges, A e * (r e - s e) ^ 2) -
        ∑ e ∈ edges, A e * ((X e - Y e) * ((r e) ^ 2 / X e - (s e) ^ 2 / Y e)) := by
  classical
  let Q : E → ℝ := fun e ↦ A e * ((r e * Y e - s e * X e) ^ 2 / (X e * Y e))
  have hplateau :
      (∑ e ∈ edges.filter (fun e ↦ r e = 1 ∧ s e = 1),
        A e * ((X e - Y e) ^ 2 / (X e * Y e))) =
        ∑ e ∈ edges.filter (fun e ↦ r e = 1 ∧ s e = 1), Q e := by
    apply Finset.sum_congr rfl
    intro e he
    obtain ⟨_, hr, hs⟩ := Finset.mem_filter.mp he
    simp only [Q, hr, hs, one_mul]
    rw [← neg_sub (X e) (Y e), neg_sq]
  rw [hplateau]
  have hsum : (∑ e ∈ edges, Q e) =
      (∑ e ∈ edges, A e * (r e - s e) ^ 2) -
        ∑ e ∈ edges, A e * ((X e - Y e) * ((r e) ^ 2 / X e - (s e) ^ 2 / Y e)) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e he
    rw [reciprocal_test_identity (hX e he).ne' (hY e he).ne', mul_sub]
    dsimp [Q]
    ring
  rw [← hsum]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    (fun e he _ ↦ mul_nonneg (hA e he) (div_nonneg (sq_nonneg _) (mul_pos (hX e he) (hY e he)).le))

end AttainmentCarpet
