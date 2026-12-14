module

public import AttainmentCarpet.CarpetCurrent
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Assembly of currents on disjoint edge sets

The vertex charges of a sum add. When the edge supports are disjoint,
the conjugate-power costs add as well.
-/

public section

open Function
open scoped BigOperators

namespace AttainmentCarpet

theorem vertexCharge_sum_currents {n : ℕ} {ι : Type*} (s : Finset ι)
    (J : ι → Vertex n × Vertex n → ℝ) (a : Vertex n) :
    vertexCharge (fun e ↦ ∑ i ∈ s, J i e) a = ∑ i ∈ s, vertexCharge (J i) a := by
  classical
  let term (i : ι) (e : Vertex n × Vertex n) :=
    (if e.2 = a then J i e else 0) - (if e.1 = a then J i e else 0)
  calc
    _ = ∑ e ∈ edges n, ∑ i ∈ s, term i e := by
      unfold vertexCharge FaceGraph.faceSum
      apply Finset.sum_congr rfl
      intro e _
      by_cases h₁ : e.1 = a <;> by_cases h₂ : e.2 = a <;>
        simp [term, h₁, h₂]
    _ = ∑ i ∈ s, ∑ e ∈ edges n, term i e := Finset.sum_comm
    _ = _ := by
      unfold vertexCharge FaceGraph.faceSum
      refine Finset.sum_congr rfl (fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_)
      by_cases h₁ : e.1 = a <;> by_cases h₂ : e.2 = a <;> simp [term, h₁, h₂]

theorem current_cost_sum_of_disjoint_support {n : ℕ} {ι : Type*} (s : Finset ι)
    (J : ι → Vertex n × Vertex n → ℝ) {q : ℝ} (hq : 0 < q)
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∀ e ∈ edges n, J i e = 0 ∨ J j e = 0) :
    (∑ e ∈ edges n, |∑ i ∈ s, J i e| ^ q) = ∑ i ∈ s, ∑ e ∈ edges n, |J i e| ^ q := by
  classical
  rw [← Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e he
  by_cases h : ∃ i ∈ s, J i e ≠ 0
  · obtain ⟨i, hi, hne⟩ := h
    have hz (j : ι) (hj : j ∈ s) (hji : j ≠ i) : J j e = 0 :=
      (hd j hj i hi hji e he).resolve_right hne
    rw [Finset.sum_eq_single_of_mem i hi hz, Finset.sum_eq_single_of_mem i hi]
    intro j hj hji
    rw [hz j hj hji, abs_zero, Real.zero_rpow hq.ne']
  · have hz (j : ι) (hj : j ∈ s) : J j e = 0 :=
      by_contra fun hne ↦ h ⟨j, hj, hne⟩
    rw [Finset.sum_eq_zero hz, abs_zero, Real.zero_rpow hq.ne']
    exact (Finset.sum_eq_zero fun j hj ↦ by rw [hz j hj, abs_zero, Real.zero_rpow hq.ne']).symm

/-- A current on one ordered edge. -/
@[expose] noncomputable def singleEdgeCurrent {n : ℕ} (e : Vertex n × Vertex n) (w : ℝ)
    (f : Vertex n × Vertex n) : ℝ := by
  classical
  exact if f = e then w else 0

theorem vertexCharge_singleEdgeCurrent {n : ℕ} {e : Vertex n × Vertex n}
    (he : e ∈ edges n) (w : ℝ) (a : Vertex n) :
    vertexCharge (singleEdgeCurrent e w) a =
      (if e.2 = a then w else 0) - (if e.1 = a then w else 0) := by
  classical
  unfold vertexCharge FaceGraph.faceSum
  rw [Finset.sum_eq_single_of_mem e he]
  · by_cases h₁ : e.1 = a <;> by_cases h₂ : e.2 = a <;>
      simp [singleEdgeCurrent, h₁, h₂]
  · intro f _ hne
    simp only [singleEdgeCurrent, ite_eq_right hne, ite_self, sub_self]

theorem current_cost_singleEdgeCurrent {n : ℕ} {e : Vertex n × Vertex n}
    (he : e ∈ edges n) (w : ℝ) {q : ℝ} (hq : 0 < q) :
    (∑ f ∈ edges n, |singleEdgeCurrent e w f| ^ q) = |w| ^ q := by
  classical
  rw [Finset.sum_eq_single_of_mem e he]
  · simp only [singleEdgeCurrent, ite_true]
  · intro f _ hne
    simp only [singleEdgeCurrent, ite_eq_right hne, abs_zero, Real.zero_rpow hq.ne']

/-- Assign weights to a finite family of original edges. -/
@[expose] noncomputable def currentOnEdges {n : ℕ} {ι : Type*} (s : Finset ι)
    (e : ι → Vertex n × Vertex n) (w : ι → ℝ) (f : Vertex n × Vertex n) : ℝ :=
  ∑ i ∈ s, singleEdgeCurrent (e i) (w i) f

theorem vertexCharge_currentOnEdges {n : ℕ} {ι : Type*} (s : Finset ι)
    (e : ι → Vertex n × Vertex n) (w : ι → ℝ) (he : ∀ i ∈ s, e i ∈ edges n) (a : Vertex n) :
    vertexCharge (currentOnEdges s e w) a = ∑ i ∈ s,
      ((if (e i).2 = a then w i else 0) - (if (e i).1 = a then w i else 0)) := by
  classical
  unfold currentOnEdges
  rw [vertexCharge_sum_currents]
  exact Finset.sum_congr rfl fun i hi ↦ vertexCharge_singleEdgeCurrent (he i hi) (w i) a

theorem current_cost_currentOnEdges {n : ℕ} {ι : Type*} (s : Finset ι)
    (e : ι → Vertex n × Vertex n) (w : ι → ℝ) (he : ∀ i ∈ s, e i ∈ edges n)
    (hinj : Set.InjOn e ↑s) {q : ℝ} (hq : 0 < q) :
    (∑ f ∈ edges n, |currentOnEdges s e w f| ^ q) = ∑ i ∈ s, |w i| ^ q := by
  classical
  unfold currentOnEdges
  rw [current_cost_sum_of_disjoint_support _ _ hq]
  · exact Finset.sum_congr rfl fun i hi ↦ current_cost_singleEdgeCurrent (he i hi) (w i) hq
  · intro i hi j hj hij f _
    by_cases h : f = e i
    · right
      exact ite_eq_right (fun hs ↦ hij (hinj hi hj (h.symm.trans hs)))
    · exact Or.inl (ite_eq_right h)

theorem current_cost_probability_edges_le_one {n : ℕ} {ι : Type*} (s : Finset ι)
    (e : ι → Vertex n × Vertex n) (w : ι → ℝ) (he : ∀ i ∈ s, e i ∈ edges n)
    (hinj : Set.InjOn e ↑s) (hnon : ∀ i ∈ s, 0 ≤ w i) (htotal : ∑ i ∈ s, w i = 1)
    {q : ℝ} (hq : 1 ≤ q) :
    (∑ f ∈ edges n, |currentOnEdges s e w f| ^ q) ≤ 1 := by
  rw [current_cost_currentOnEdges s e w he hinj (zero_lt_one.trans_le hq), ← htotal]
  apply Finset.sum_le_sum
  intro i hi
  have hw : w i ≤ 1 := htotal ▸ Finset.single_le_sum (fun j hj ↦ hnon j hj) hi
  rw [abs_of_nonneg (hnon i hi)]
  exact Real.rpow_le_self_of_le_one (hnon i hi) hw hq

end AttainmentCarpet
