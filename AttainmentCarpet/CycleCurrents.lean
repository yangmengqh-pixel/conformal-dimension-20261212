module

public import AttainmentCarpet.CirculationPaths
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Oriented unit currents on simple cycles

Edges in a simple directed cycle can be indexed injectively. Its unit
current has zero charge by telescoping the vertex incidences.
-/

public section

open Function Set
open scoped BigOperators

namespace AttainmentCarpet.FaceGraph

variable {E V : Type*} (D : FaceGraph E V)

/-- The original edges and their signs in an embedded directed cycle. -/
structure CycleOnEdges where
  length : ℕ
  length_pos : 0 < length
  vertex : ℕ → V
  close : vertex length = vertex 0
  distinct : Set.InjOn vertex (Iio length)
  edge : Fin length ↪ E
  edge_mem : ∀ i, edge i ∈ D.edges
  sign : Fin length → ℝ
  orientation : ∀ i, (sign i = 1 ∧ D.right (edge i) = vertex i ∧ D.left (edge i) = vertex (i.val + 1)) ∨
    (sign i = -1 ∧ D.left (edge i) = vertex i ∧ D.right (edge i) = vertex (i.val + 1))

theorem exists_cycleOnEdges_of_simpleCurrentCycle {J : E → ℝ} (C : D.SimpleCurrentCycle J) :
    ∃ A : D.CycleOnEdges, ∀ i, 0 < A.sign i * J (A.edge i) := by
  classical
  choose e he hor using fun i : Fin C.length ↦ C.step i i.isLt
  have hinj : Injective e := by
    intro i j h
    apply Fin.ext
    apply C.distinct i.isLt j.isLt
    rcases hor i with ⟨hi, _, hpos⟩ | ⟨hi, _, hneg⟩ <;>
      rcases hor j with ⟨hj, _, hpos'⟩ | ⟨hj, _, hneg'⟩
    · exact hi.symm.trans ((congrArg D.right h).trans hj)
    · exact False.elim (hpos.not_gt (h ▸ hneg'))
    · exact False.elim (hneg.not_gt (h ▸ hpos'))
    · exact hi.symm.trans ((congrArg D.left h).trans hj)
  let σ (i : Fin C.length) : ℝ := if 0 < J (e i) then 1 else -1
  have hσ (i : Fin C.length) : 0 < σ i * J (e i) := by
    rcases hor i with ⟨_, _, h⟩ | ⟨_, _, h⟩
    · simpa only [σ, ite_eq_left h, one_mul] using h
    · simpa only [σ, ite_eq_right h.not_gt, neg_one_mul] using neg_pos.mpr h
  refine ⟨⟨C.length, C.length_pos, C.vertex, C.close, C.distinct, ⟨e, hinj⟩, he, σ, ?_⟩, hσ⟩
  intro i
  rcases hor i with ⟨h₁, h₂, h⟩ | ⟨h₁, h₂, h⟩
  · exact Or.inl ⟨ite_eq_left h, h₁, h₂⟩
  · exact Or.inr ⟨ite_eq_right h.not_gt, h₁, h₂⟩

namespace CycleOnEdges

variable {D}

/-- A unit of current on each cycle edge in the cycle direction. -/
@[expose] noncomputable def current (A : D.CycleOnEdges) (e : E) : ℝ := by
  classical
  exact if h : ∃ i, A.edge i = e then A.sign h.choose else 0

theorem current_on_edge (A : D.CycleOnEdges) (i : Fin A.length) :
    A.current (A.edge i) = A.sign i := by
  classical
  have h : ∃ j, A.edge j = A.edge i := ⟨i, rfl⟩
  rw [current, dite_eq_left h, A.edge.injective h.choose_spec]

theorem current_eq_zero_of_not_mem_range (A : D.CycleOnEdges) {e : E}
    (h : e ∉ range A.edge) : A.current e = 0 := by
  classical
  exact dite_eq_right h

private theorem sum_fin_sub_succ (f : ℕ → ℝ) (n : ℕ) :
    (∑ i : Fin n, (f (i.val + 1) - f i.val)) = f n - f 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, ih]
    ring

theorem faceSum_current (A : D.CycleOnEdges) (x : V) : D.faceSum A.current x = 0 := by
  classical
  let T := Finset.univ.map A.edge
  have hT : T ⊆ D.edges := fun e he ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
    exact A.edge_mem i
  let χ (i : ℕ) : ℝ := if A.vertex i = x then 1 else 0
  let F (e : E) : ℝ := (if D.left e = x then A.current e else 0) -
    (if D.right e = x then A.current e else 0)
  have hrestrict : (∑ e ∈ D.edges, F e) = ∑ e ∈ T, F e := by
    symm
    apply Finset.sum_subset hT
    intro e _ he
    have h₀ : A.current e = 0 := A.current_eq_zero_of_not_mem_range fun h ↦ by
      obtain ⟨i, rfl⟩ := h
      exact he (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    simp only [F, h₀, ite_self, sub_self]
  calc
    _ = ∑ e ∈ D.edges, F e := rfl
    _ = ∑ e ∈ T, F e := hrestrict
    _ = ∑ i : Fin A.length, F (A.edge i) := Finset.sum_map _ _ _
    _ = ∑ i : Fin A.length, (χ (i.val + 1) - χ i.val) := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [F, A.current_on_edge, χ]
      rcases A.orientation i with ⟨hs, h₀, h₁⟩ | ⟨hs, h₀, h₁⟩ <;>
        rw [hs, h₀, h₁]
      split_ifs <;> norm_num
    _ = 0 := by rw [sum_fin_sub_succ]; simp only [χ, A.close, sub_self]

end CycleOnEdges

theorem faceSum_sub (J K : E → ℝ) (v : V) :
    D.faceSum (fun e ↦ J e - K e) v = D.faceSum J v - D.faceSum K v := by
  classical
  unfold faceSum
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

theorem faceSum_mul_const (J : E → ℝ) (a : ℝ) (v : V) :
    D.faceSum (fun e ↦ a * J e) v = a * D.faceSum J v := by
  classical
  unfold faceSum
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> ring

end AttainmentCarpet.FaceGraph
