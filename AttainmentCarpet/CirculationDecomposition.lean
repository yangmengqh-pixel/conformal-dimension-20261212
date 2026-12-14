module

public import AttainmentCarpet.CycleCurrents
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Positive simple-cycle decomposition of a finite circulation

Subtract the smallest absolute edge value along a sign-compatible cycle.
At least one original edge disappears and there is no cancellation in
absolute current. Iterate on the number of active edges.
-/

public section

open Function Set
open scoped BigOperators

namespace AttainmentCarpet.FaceGraph

variable {E V : Type*} (D : FaceGraph E V)

private theorem exists_cycle_subtraction [Finite V] {J : E → ℝ}
    (hcharge : ∀ v, D.faceSum J v = 0) {e : E} (he : e ∈ D.edges) (hn : J e ≠ 0) :
    ∃ (A : D.CycleOnEdges) (δ : ℝ), 0 < δ ∧
      (∀ f, |J f - δ * A.current f| + δ * |A.current f| = |J f|) ∧
      ∃ f ∈ D.edges, J f ≠ 0 ∧ J f - δ * A.current f = 0 := by
  have hcycle : Nonempty (D.SimpleCurrentCycle J) := by
    rcases lt_or_gt_of_ne hn with hj | hj
    · exact D.exists_simpleCurrentCycle hcharge ⟨e, he, Or.inr ⟨rfl, rfl, hj⟩⟩
    · exact D.exists_simpleCurrentCycle hcharge ⟨e, he, Or.inl ⟨rfl, rfl, hj⟩⟩
  obtain ⟨C⟩ := hcycle
  obtain ⟨A, hsign⟩ := D.exists_cycleOnEdges_of_simpleCurrentCycle C
  let w (i : Fin A.length) := |J (A.edge i)|
  obtain ⟨i₀, _, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin A.length)) w
    ⟨⟨0, A.length_pos⟩, Finset.mem_univ _⟩
  let δ := w i₀
  have hne (i : Fin A.length) : J (A.edge i) ≠ 0 := fun h ↦
    (hsign i).ne' (by rw [h, mul_zero])
  have hδ : 0 < δ := abs_pos.mpr (hne i₀)
  have hadd (f : E) : |J f - δ * A.current f| + δ * |A.current f| = |J f| := by
    by_cases hr : f ∈ range A.edge
    · obtain ⟨i, rfl⟩ := hr
      have hδw : δ ≤ |J (A.edge i)| := hmin i (Finset.mem_univ _)
      have hsi := hsign i
      rw [A.current_on_edge]
      rcases A.orientation i with ⟨hs, _, _⟩ | ⟨hs, _, _⟩
      · rw [hs, one_mul] at hsi
        rw [abs_of_pos hsi] at hδw
        simp only [hs, mul_one, abs_one, abs_of_pos hsi]
        rw [abs_of_nonneg (sub_nonneg.mpr hδw)]
        ring
      · rw [hs, neg_one_mul, neg_pos] at hsi
        rw [abs_of_neg hsi] at hδw
        simp only [hs, mul_neg_one, abs_neg, abs_one, mul_one, abs_of_neg hsi]
        rw [abs_of_nonpos (by linarith only [hδw])]
        ring
    · simp only [A.current_eq_zero_of_not_mem_range hr, abs_zero, mul_zero, sub_zero, add_zero]
  refine ⟨A, δ, hδ, hadd, A.edge i₀, A.edge_mem i₀, hne i₀, ?_⟩
  have hh := hadd (A.edge i₀)
  have hunit : |A.current (A.edge i₀)| = 1 := by
    rw [A.current_on_edge]
    rcases A.orientation i₀ with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> simp only [h, abs_neg, abs_one]
  rw [hunit, mul_one] at hh
  change |J (A.edge i₀) - δ * A.current (A.edge i₀)| + δ = δ at hh
  exact abs_eq_zero.mp (add_right_cancel (hh.trans (zero_add δ).symm))

theorem exists_positive_cycle_decomposition [Finite V] (J : E → ℝ)
    (hcharge : ∀ v, D.faceSum J v = 0) :
    ∃ L : List (ℝ × D.CycleOnEdges), (∀ w ∈ L, 0 < w.1) ∧
      ∀ e ∈ D.edges, (L.map (fun w ↦ w.1 * w.2.current e)).sum = J e ∧
        (L.map (fun w ↦ w.1 * |w.2.current e|)).sum = |J e| := by
  classical
  let Active (J : E → ℝ) := D.edges.filter (fun e ↦ J e ≠ 0)
  generalize heq : (Active J).card = N
  induction N using Nat.strong_induction_on generalizing J with
  | ind N ih =>
    by_cases h : (Active J).Nonempty
    · obtain ⟨e, he⟩ := h
      obtain ⟨he, hn⟩ := Finset.mem_filter.mp he
      obtain ⟨A, δ, hδ, hadd, f, hf, hnf, hz⟩ := D.exists_cycle_subtraction hcharge he hn
      let K (e : E) := J e - δ * A.current e
      have hK (v : V) : D.faceSum K v = 0 := by
        dsimp only [K]
        rw [D.faceSum_sub, D.faceSum_mul_const, A.faceSum_current, hcharge v, mul_zero, sub_zero]
      have hcard : (Active K).card < N := by
        rw [← heq]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · intro g hg
          obtain ⟨hg', hkg⟩ := Finset.mem_filter.mp hg
          refine Finset.mem_filter.mpr ⟨hg', fun hJ ↦ ?_⟩
          have h := hadd g
          change |K g| + δ * |A.current g| = |J g| at h
          rw [hJ, abs_zero] at h
          have hpos : 0 < |K g| := abs_pos.mpr hkg
          linarith only [h, hpos, mul_nonneg hδ.le (abs_nonneg (A.current g))]
        · intro hs
          have hmem : f ∈ Active J := Finset.mem_filter.mpr ⟨hf, hnf⟩
          rw [← hs] at hmem
          exact (Finset.mem_filter.mp hmem).2 hz
      obtain ⟨L, hpos, hL⟩ := ih _ hcard K hK rfl
      refine ⟨(δ, A) :: L, ?_, ?_⟩
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hδ
        · exact hpos w hw
      · intro g hg
        obtain ⟨h₁, h₂⟩ := hL g hg
        simp only [List.map_cons, List.sum_cons, h₁, h₂]
        exact ⟨by dsimp only [K]; ring, (add_comm _ _).trans (hadd g)⟩
    · refine ⟨[], by simp, fun e he ↦ ?_⟩
      have hz : J e = 0 := not_ne_iff.mp (fun hn ↦ h ⟨e, Finset.mem_filter.mpr ⟨he, hn⟩⟩)
      simp [hz]

end AttainmentCarpet.FaceGraph
