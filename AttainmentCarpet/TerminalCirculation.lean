module

public import AttainmentCarpet.CirculationDecomposition
public import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith

/-!
# Turn terminal imbalance into a closed circulation

Add a pole with one incoming and one outgoing family of spokes.
The spoke currents are the original sink and source laws. Equal total
mass makes the enlarged current conservative.
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet.FaceGraph

variable {E V : Type*} (D : FaceGraph E V)

/-- The first family of spokes goes from the pole to a vertex. The second
goes from a vertex to the pole. -/
@[expose] def terminalAugmentedGraph [Fintype V] : FaceGraph (E ⊕ (V ⊕ V)) (Option V) where
  edges := D.edges.disjSum Finset.univ
  left := Sum.elim (Option.some ∘ D.left) (Sum.elim Option.some (fun _ ↦ none))
  right := Sum.elim (Option.some ∘ D.right) (Sum.elim (fun _ ↦ none) Option.some)

/-- Keep the original current and put the two laws on the spoke families. -/
@[expose] def terminalAugmentedCurrent (J : E → ℝ) (μ ν : V → ℝ) : E ⊕ (V ⊕ V) → ℝ :=
  Sum.elim J (Sum.elim μ ν)

theorem faceSum_terminalAugmentedCurrent_some [Fintype V]
    (J : E → ℝ) (μ ν : V → ℝ) (v : V) :
    D.terminalAugmentedGraph.faceSum (terminalAugmentedCurrent J μ ν) (some v) =
      D.faceSum J v + μ v - ν v := by
  classical
  unfold faceSum terminalAugmentedGraph
  rw [Finset.sum_disjSum, Fintype.sum_sum_type]
  simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, terminalAugmentedCurrent,
    Option.some.injEq, show (none : Option V) ≠ some v by simp, ite_false, sub_zero, zero_sub,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_neg_distrib]
  linarith

theorem faceSum_terminalAugmentedCurrent_none [Fintype V]
    (J : E → ℝ) (μ ν : V → ℝ) :
    D.terminalAugmentedGraph.faceSum (terminalAugmentedCurrent J μ ν) none =
      (∑ v, ν v) - ∑ v, μ v := by
  classical
  unfold faceSum terminalAugmentedGraph
  rw [Finset.sum_disjSum, Fintype.sum_sum_type]
  simp only [Function.comp_apply, Sum.elim_inl, Sum.elim_inr, terminalAugmentedCurrent,
    Option.some_ne_none, ite_false, ite_true, sub_zero, zero_sub, sub_self,
    Finset.sum_const_zero, zero_add, Finset.sum_neg_distrib]
  linarith

theorem faceSum_terminalAugmentedCurrent_eq_zero [Fintype V]
    {J : E → ℝ} {μ ν : V → ℝ}
    (hJ : ∀ v, D.faceSum J v = ν v - μ v) (htotal : (∑ v, ν v) = ∑ v, μ v) (v : Option V) :
    D.terminalAugmentedGraph.faceSum (terminalAugmentedCurrent J μ ν) v = 0 := by
  cases v with
  | none => rw [D.faceSum_terminalAugmentedCurrent_none, htotal, sub_self]
  | some v => rw [D.faceSum_terminalAugmentedCurrent_some, hJ v, sub_add_cancel, sub_self]

theorem exists_terminalAugmented_cycleDecomposition [Fintype V]
    {J : E → ℝ} {μ ν : V → ℝ}
    (hJ : ∀ v, D.faceSum J v = ν v - μ v) (htotal : (∑ v, ν v) = ∑ v, μ v) :
    let T := terminalAugmentedCurrent J μ ν
    ∃ L : List (ℝ × D.terminalAugmentedGraph.CycleOnEdges), (∀ w ∈ L, 0 < w.1) ∧
      ∀ e ∈ D.terminalAugmentedGraph.edges,
        (L.map (fun w ↦ w.1 * w.2.current e)).sum = T e ∧
        (L.map (fun w ↦ w.1 * |w.2.current e|)).sum = |T e| :=
  D.terminalAugmentedGraph.exists_positive_cycle_decomposition _ (D.faceSum_terminalAugmentedCurrent_eq_zero hJ htotal)

end AttainmentCarpet.FaceGraph
