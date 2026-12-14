module

public import AttainmentCarpet.CarpetCurrent
public import AttainmentCarpet.DiagonalFold
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Cost of the folded current

The pushforward adds signed currents on coincident edges. Each fiber has
at most two entries, so the cost increases by at most `2^(q-1)`.
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet

theorem abs_add_rpow_le {q : ℝ} (hq : 1 ≤ q) (x y : ℝ) :
    |x + y| ^ q ≤ (2 : ℝ) ^ (q - 1) * (|x| ^ q + |y| ^ q) := by
  have h := (convexOn_rpow hq).2 (show |x| ∈ Ici (0 : ℝ) from abs_nonneg x)
    (show |y| ∈ Ici (0 : ℝ) from abs_nonneg y)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  have hmid : ((|x| + |y|) / 2) ^ q ≤ (|x| ^ q + |y| ^ q) / 2 := by
    simpa only [smul_eq_mul, ← mul_add, one_div, mul_comm (2⁻¹ : ℝ), ← div_eq_mul_inv,
      ← add_div] using h
  have hpos : 0 ≤ (2 : ℝ) ^ q := Real.rpow_nonneg zero_le_two _
  have hsum : (|x| + |y|) / 2 * 2 = |x| + |y| := by ring
  calc
    |x + y| ^ q ≤ (|x| + |y|) ^ q := Real.rpow_le_rpow (abs_nonneg _) (abs_add_le ..) (by linarith)
    _ = ((|x| + |y|) / 2) ^ q * (2 : ℝ) ^ q := by
      rw [← Real.mul_rpow (by positivity) zero_le_two, hsum]
    _ ≤ ((|x| ^ q + |y| ^ q) / 2) * (2 : ℝ) ^ q := mul_le_mul_of_nonneg_right hmid hpos
    _ = _ := by rw [Real.rpow_sub_one two_ne_zero]; ring

private theorem rpow_abs_sum_le_of_card_le_two {E : Type*}
    {q : ℝ} (hq : 1 ≤ q) (s : Finset E) (hs : s.card ≤ 2) (J : E → ℝ) :
    |∑ e ∈ s, J e| ^ q ≤ (2 : ℝ) ^ (q - 1) * ∑ e ∈ s, |J e| ^ q := by
  classical
  have hq0 : 0 < q := zero_lt_one.trans_le hq
  by_cases h₀ : s.card = 0
  · rw [Finset.card_eq_zero.mp h₀]
    simp only [Finset.sum_empty, abs_zero, Real.zero_rpow hq0.ne', mul_zero, le_rfl]
  by_cases h₁ : s.card = 1
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h₁
    rw [he, Finset.sum_singleton, Finset.sum_singleton]
    exact le_mul_of_one_le_left (Real.rpow_nonneg (abs_nonneg _) _)
      (Real.one_le_rpow one_le_two (sub_nonneg.mpr hq))
  obtain ⟨e, f, hef, heq⟩ := Finset.card_eq_two.mp (show s.card = 2 by omega)
  rw [heq, Finset.sum_pair hef, Finset.sum_pair hef]
  exact abs_add_rpow_le hq _ _

private def foldEdge {n : ℕ} (e : Vertex n × Vertex n) : Vertex n × Vertex n :=
  (diagonalFold e.1, diagonalFold e.2)

/-- Push a signed current through the diagonal fold, summing over preimages. -/
noncomputable def foldedCurrent {n : ℕ} (J : Vertex n × Vertex n → ℝ)
    (f : Vertex n × Vertex n) : ℝ :=
  ∑ e ∈ (edges n).filter (fun e ↦ foldEdge e = f), J e

/-- Signed folding increases the q-cost by at most `2^(q-1)`. -/
theorem foldedCurrent_cost_le {n : ℕ} {q : ℝ} (hq : 1 ≤ q)
    (J : Vertex n × Vertex n → ℝ) :
    (∑ e ∈ edges n, |foldedCurrent J e| ^ q) ≤
      (2 : ℝ) ^ (q - 1) * ∑ e ∈ edges n, |J e| ^ q := by
  classical
  have hmaps (e : Vertex n × Vertex n) (he : e ∈ edges n) : foldEdge e ∈ edges n :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, isSideEdge_diagonalFold (Finset.mem_filter.mp he).2⟩
  have hcard (f : Vertex n × Vertex n) :
      ((edges n).filter fun e ↦ foldEdge e = f).card ≤ 2 := by
    have hsub : (edges n).filter (fun e ↦ foldEdge e = f) ⊆
        {f, (diagonalReflection f.1, diagonalReflection f.2)} := by
      intro e he
      obtain ⟨hem, hfold⟩ := Finset.mem_filter.mp he
      rcases preimage_diagonalFold_edge (Finset.mem_filter.mp hem).2
          (congrArg Prod.fst hfold) (congrArg Prod.snd hfold) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · rw [Prod.ext h₁ h₂]
        exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr (Prod.ext h₁ h₂))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  unfold foldedCurrent
  calc
    _ ≤ ∑ f ∈ edges n,
          (2 : ℝ) ^ (q - 1) * ∑ e ∈ (edges n).filter (fun e ↦ foldEdge e = f), |J e| ^ q :=
      Finset.sum_le_sum (fun f _ ↦ rpow_abs_sum_le_of_card_le_two hq _ (hcard f) J)
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to hmaps]

/-- Folding the signed current pushes forward its signed vertex charges. -/
theorem vertexCharge_foldedCurrent {n : ℕ} (J : Vertex n × Vertex n → ℝ)
    (b : Vertex n) :
    vertexCharge (foldedCurrent J) b =
      ∑ a ∈ Finset.univ.filter (fun a ↦ diagonalFold a = b), vertexCharge J a := by
  classical
  have hmaps (e : Vertex n × Vertex n) (he : e ∈ edges n) : foldEdge e ∈ edges n :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, isSideEdge_diagonalFold (Finset.mem_filter.mp he).2⟩
  let F (e : Vertex n × Vertex n) := (if diagonalFold e.2 = b then J e else 0) -
    (if diagonalFold e.1 = b then J e else 0)
  have hleft : vertexCharge (foldedCurrent J) b = ∑ e ∈ edges n, F e := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps F]
    unfold vertexCharge FaceGraph.faceSum
    apply Finset.sum_congr rfl
    intro f _
    have hrewrite (e : Vertex n × Vertex n) (he : e ∈ (edges n).filter (foldEdge · = f)) :
        F e = ((if f.2 = b then J e else 0) - (if f.1 = b then J e else 0)) := by
      have h := (Finset.mem_filter.mp he).2
      simp only [F, show diagonalFold e.2 = f.2 from congrArg Prod.snd h,
        show diagonalFold e.1 = f.1 from congrArg Prod.fst h]
    rw [Finset.sum_congr rfl hrewrite]
    by_cases h₁ : f.1 = b <;> by_cases h₂ : f.2 = b <;>
      simp [foldedCurrent, h₁, h₂, Finset.sum_neg_distrib]
  rw [hleft]
  unfold vertexCharge FaceGraph.faceSum
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  have heval (v : Vertex n) :
      (∑ a ∈ Finset.univ.filter (fun a ↦ diagonalFold a = b), if v = a then J e else 0) =
        if diagonalFold v = b then J e else 0 := by
    by_cases hv : diagonalFold v = b
    · have hmem : v ∈ Finset.univ.filter (fun a ↦ diagonalFold a = b) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
      rw [ite_eq_left hv, Finset.sum_eq_single_of_mem v hmem]
      · simp
      · intro a _ hne
        exact ite_eq_right hne.symm
    · rw [ite_eq_right hv]
      apply Finset.sum_eq_zero
      intro a ha
      exact ite_eq_right (fun (h : v = a) ↦ hv (h.symm ▸ (Finset.mem_filter.mp ha).2))
  simp only [F, Finset.sum_sub_distrib]
  rw [← heval e.2, ← heval e.1]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro a _ <;> split <;> simp_all

end AttainmentCarpet
