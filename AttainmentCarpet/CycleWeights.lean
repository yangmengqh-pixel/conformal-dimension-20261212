module

public import AttainmentCarpet.CycleCurrents
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# A conservative current supported on one simple cycle has constant weight

Each intervening vertex equates the weights of its incoming and outgoing
cycle edges. Following the listed vertices propagates this equality.
-/

public section

open Function Set
open scoped BigOperators

namespace AttainmentCarpet.FaceGraph.CycleOnEdges

variable {E V : Type*} {D : FaceGraph E V}

private theorem faceSum_eq_cycleWeights (A : D.CycleOnEdges) (J : E → ℝ)
    (w : Fin A.length → ℝ)
    (hs : ∀ e ∈ D.edges, e ∉ range A.edge → J e = 0)
    (hw : ∀ i, J (A.edge i) = A.sign i * w i) (x : V) :
    D.faceSum J x = (by
      classical
      exact ∑ i : Fin A.length, ((if A.vertex (i.val + 1) = x then w i else 0) -
        (if A.vertex i = x then w i else 0))) := by
  classical
  let T := Finset.univ.map A.edge
  let F (e : E) := (if D.left e = x then J e else 0) - (if D.right e = x then J e else 0)
  have hT : T ⊆ D.edges := by
    intro e he
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
    exact A.edge_mem i
  have hrestrict : (∑ e ∈ T, F e) = ∑ e ∈ D.edges, F e := by
    apply Finset.sum_subset hT
    intro e he hn
    have h₀ : J e = 0 := hs e he fun h ↦ by
      obtain ⟨i, rfl⟩ := h
      exact hn (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    simp only [F, h₀, ite_self, sub_self]
  calc
    _ = ∑ e ∈ D.edges, F e := rfl
    _ = ∑ e ∈ T, F e := hrestrict.symm
    _ = ∑ i : Fin A.length, F (A.edge i) := Finset.sum_map _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i _
      simp only [F, hw]
      rcases A.orientation i with ⟨hσ, h₀, h₁⟩ | ⟨hσ, h₀, h₁⟩
      · simp only [hσ, h₀, h₁, one_mul]
      · simp only [hσ, h₀, h₁, neg_one_mul]
        split_ifs <;> ring

theorem eq_weight_succ_of_conservative (A : D.CycleOnEdges) (J : E → ℝ)
    (w : Fin A.length → ℝ)
    (hs : ∀ e ∈ D.edges, e ∉ range A.edge → J e = 0)
    (hw : ∀ i, J (A.edge i) = A.sign i * w i) (hc : ∀ x, D.faceSum J x = 0)
    {i : ℕ} (hi : i + 1 < A.length) :
    w ⟨i, (Nat.lt_succ_self _).trans hi⟩ = w ⟨i + 1, hi⟩ := by
  classical
  let a : Fin A.length := ⟨i, (Nat.lt_succ_self _).trans hi⟩
  let b : Fin A.length := ⟨i + 1, hi⟩
  have hin (k : Fin A.length) : A.vertex (k.val + 1) = A.vertex b ↔ k = a := by
    refine ⟨fun h ↦ ?_, fun h ↦ by subst k; rfl⟩
    apply Fin.ext
    by_cases hlt : k.val + 1 < A.length
    · have he := A.distinct hlt hi h
      exact Nat.add_right_cancel he
    · have he : k.val + 1 = A.length := by omega
      rw [he, A.close] at h
      have hzero := A.distinct A.length_pos hi h
      omega
  have hout (k : Fin A.length) : A.vertex k = A.vertex b ↔ k = b :=
    ⟨fun h ↦ Fin.ext (A.distinct k.isLt hi h), fun h ↦ congrArg (fun j : Fin A.length ↦ A.vertex j) h⟩
  have h := hc (A.vertex b)
  rw [A.faceSum_eq_cycleWeights J w hs hw, Finset.sum_sub_distrib] at h
  simp only [hin, hout, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  exact sub_eq_zero.mp h

theorem eq_weights_of_conservative (A : D.CycleOnEdges) (J : E → ℝ)
    (w : Fin A.length → ℝ)
    (hs : ∀ e ∈ D.edges, e ∉ range A.edge → J e = 0)
    (hw : ∀ i, J (A.edge i) = A.sign i * w i) (hc : ∀ x, D.faceSum J x = 0)
    (i j : Fin A.length) : w i = w j := by
  have hzero (i : ℕ) (hi : i < A.length) : w ⟨i, hi⟩ = w ⟨0, A.length_pos⟩ := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have he := A.eq_weight_succ_of_conservative J w hs hw hc hi
      exact he.symm.trans (ih ((Nat.lt_succ_self _).trans hi))
  exact (hzero i i.isLt).trans (hzero j j.isLt).symm

end AttainmentCarpet.FaceGraph.CycleOnEdges
