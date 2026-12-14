module

public import AttainmentCarpet.ClosedRingVoltage
public import AttainmentCarpet.SeamCurrents

/-!
# Exact flux through a rightward interface

A vertical ray on the common side and ending above the interface counts
all the seam edges. The Green identity with the indicator of the target
block makes their total current equal to the incoming port mass.
-/

public section

open Function Set
open scoped BigOperators

namespace AttainmentCarpet

/-- The horizontal edge crosses the upward ray below its endpoint. -/
@[expose] def CrossesLowerRay {n : ℕ} (e : Vertex n × Vertex n) (i j : ℕ) : Prop :=
  CrossesUpward e i e.1.val.2.val ∧ e.1.val.2.val < j

theorem lowerRayFlux_eq_sum_edges {n : ℕ} (J : Vertex n × Vertex n → ℝ) (i j : ℕ) :
    lowerRayFlux J i j = (by
      classical
      exact ∑ e ∈ edges n, if CrossesLowerRay e i j then J e else 0) := by
  classical
  unfold lowerRayFlux horizontalCurrent
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : CrossesLowerRay e i j
  · rw [ite_eq_left h, Finset.sum_eq_single_of_mem e.1.val.2.val (Finset.mem_range.mpr h.2)]
    · exact ite_eq_left h.1
    · intro y _ hne
      exact ite_eq_right (fun hs ↦ hne hs.2.1.symm)
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro y hy
    apply ite_eq_right
    intro hs
    have hc : CrossesUpward e i y := hs
    refine h ⟨?_, hc.2.1.trans_lt (Finset.mem_range.mp hy)⟩
    rw [hc.2.1]
    exact hc

theorem lowerRayFlux_sum {n : ℕ} {ι : Type*} (s : Finset ι)
    (J : ι → Vertex n × Vertex n → ℝ) (i j : ℕ) :
    lowerRayFlux (fun e ↦ ∑ z ∈ s, J z e) i j = ∑ z ∈ s, lowerRayFlux (J z) i j := by
  classical
  simp_rw [lowerRayFlux_eq_sum_edges]
  rw [← Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : CrossesLowerRay e i j <;> simp [h]

theorem lowerRayFlux_eq_zero_of_no_crossing {n : ℕ} (J : Vertex n × Vertex n → ℝ)
    (i j : ℕ) (h : ∀ e ∈ edges n, CrossesLowerRay e i j → J e = 0) :
    lowerRayFlux J i j = 0 := by
  classical
  rw [lowerRayFlux_eq_sum_edges]
  exact Finset.sum_eq_zero fun e he ↦ by
    by_cases hc : CrossesLowerRay e i j <;> simp [hc, h e he]

/-- A fine edge on a coarse vertical ray can only come from the facing
horizontal coarse blocks in a row below the endpoint. -/
theorem coarse_indices_of_crossesLowerRay {k m : ℕ} {a b : Vertex k} {i j : ℕ}
    {e : Vertex (k + m) × Vertex (k + m)}
    (ha : e.1 ∈ range (subcellVertex (m := m) a)) (hb : e.2 ∈ range (subcellVertex (m := m) b))
    (he : CrossesLowerRay e (3 ^ m * i) j) :
    gridIndex a 0 + 1 = i ∧ gridIndex b 0 = i ∧ gridIndex a 1 = gridIndex b 1 ∧
      3 ^ m * gridIndex a 1 < j := by
  rcases e with ⟨u, v⟩
  obtain ⟨c, rfl⟩ := ha
  obtain ⟨d, rfl⟩ := hb
  obtain ⟨⟨hx₁, _, hx₂, hy⟩, hj⟩ := he
  change gridIndex (subcellVertex a c) 0 + 1 = 3 ^ m * i at hx₁
  change gridIndex (subcellVertex b d) 0 = 3 ^ m * i at hx₂
  change gridIndex (subcellVertex b d) 1 = gridIndex (subcellVertex a c) 1 at hy
  change gridIndex (subcellVertex a c) 1 < j at hj
  let w := 3 ^ m
  have hw : 0 < w := grid_width_pos m
  have hi : 0 < i := by
    by_contra! h
    have h₀ : i = 0 := by omega
    rw [h₀, mul_zero] at hx₁
    omega
  obtain ⟨ℓ, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  have hdiv₀ : (w * (ℓ + 1) - 1) / w = ℓ := by
    have hEq : w * (ℓ + 1) - 1 = w * ℓ + (w - 1) := by rw [Nat.mul_succ]; omega
    rw [hEq, Nat.mul_add_div hw, Nat.div_eq_of_lt (by omega : w - 1 < w), add_zero]
  have h₁ := gridIndex_subcellVertex_div a c 0
  have h₂ := gridIndex_subcellVertex_div b d 0
  change gridIndex (subcellVertex a c) 0 / w = gridIndex a 0 at h₁
  change gridIndex (subcellVertex b d) 0 / w = gridIndex b 0 at h₂
  change gridIndex (subcellVertex a c) 0 + 1 = w * (ℓ + 1) at hx₁
  have hu : gridIndex (subcellVertex a c) 0 = w * (ℓ + 1) - 1 := by omega
  rw [hu, hdiv₀] at h₁
  change gridIndex (subcellVertex b d) 0 = w * (ℓ + 1) at hx₂
  rw [hx₂, Nat.mul_div_cancel_left _ hw] at h₂
  have hyv := congrArg (fun t ↦ t / 3 ^ m) hy
  rw [gridIndex_subcellVertex_div, gridIndex_subcellVertex_div] at hyv
  rw [gridIndex_subcellVertex] at hj
  exact ⟨by omega, h₂.symm, hyv.symm, (Nat.le_add_right _ _).trans_lt hj⟩

theorem sum_subcellWeight {k m : ℕ} (a : Vertex k) (μ : Vertex m → ℝ) :
    (∑ z : Vertex (k + m), subcellWeight a μ z) = ∑ b : Vertex m, μ b := by
  classical
  unfold subcellWeight
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ ↦ by
    rw [Finset.sum_eq_single_of_mem (subcellVertex a b) (Finset.mem_univ _)]
    · simp
    · intro z _ hne
      exact ite_eq_right hne.symm

private theorem crossesLowerRay_of_east_seam {k m : ℕ} {a b : Vertex k}
    (hx : b.val.1.val = a.val.1.val + 1) {j : ℕ}
    (hj : 3 ^ m * (a.val.2.val + 1) ≤ j) {e : Vertex (k + m) × Vertex (k + m)}
    (he : e ∈ edges (k + m))
    (ha : e.1 ∈ range (subcellVertex (m := m) a))
    (hb : e.2 ∈ range (subcellVertex (m := m) b)) :
    CrossesLowerRay e (3 ^ m * b.val.1.val) j := by
  have hl := (mem_range_subcellVertex_iff a e.1).mp ha 0
  have hr := (mem_range_subcellVertex_iff b e.2).mp hb 0
  have hy := (mem_range_subcellVertex_iff a e.1).mp ha 1
  have hi : 3 ^ m * b.val.1.val = 3 ^ m * a.val.1.val + 3 ^ m := by rw [hx, Nat.mul_succ]
  change 3 ^ m * a.val.1.val ≤ e.1.val.1.val ∧ e.1.val.1.val < 3 ^ m * a.val.1.val + 3 ^ m at hl
  change 3 ^ m * b.val.1.val ≤ e.2.val.1.val ∧ e.2.val.1.val < 3 ^ m * b.val.1.val + 3 ^ m at hr
  change 3 ^ m * a.val.2.val ≤ e.1.val.2.val ∧ e.1.val.2.val < 3 ^ m * a.val.2.val + 3 ^ m at hy
  rw [Nat.mul_succ] at hj
  rcases (Finset.mem_filter.mp he).2 with ⟨hstep, ht⟩ | ⟨_, ht⟩
  · exact ⟨⟨by omega, rfl, by omega, congrArg Fin.val ht⟩, by omega⟩
  · have hh := congrArg Fin.val ht
    omega

private theorem east_seam_cannot_reverse {k m : ℕ} {a b : Vertex k}
    (hx : b.val.1.val = a.val.1.val + 1)
    {e : Vertex (k + m) × Vertex (k + m)} (he : e ∈ edges (k + m))
    (ha : e.2 ∈ range (subcellVertex (m := m) a))
    (hb : e.1 ∈ range (subcellVertex (m := m) b)) : False := by
  have hl := (mem_range_subcellVertex_iff b e.1).mp hb 0
  have hr := (mem_range_subcellVertex_iff a e.2).mp ha 0
  have hi : 3 ^ m * b.val.1.val = 3 ^ m * a.val.1.val + 3 ^ m := by rw [hx, Nat.mul_succ]
  change 3 ^ m * b.val.1.val ≤ e.1.val.1.val ∧ e.1.val.1.val < 3 ^ m * b.val.1.val + 3 ^ m at hl
  change 3 ^ m * a.val.1.val ≤ e.2.val.1.val ∧ e.2.val.1.val < 3 ^ m * a.val.1.val + 3 ^ m at hr
  rcases (Finset.mem_filter.mp he).2 with ⟨hstep, _⟩ | ⟨_, ht⟩
  · omega
  · have hh := congrArg Fin.val ht
    omega

theorem lowerRayFlux_east_seam_eq_one {k m : ℕ} {a b : Vertex k}
    (hx : b.val.1.val = a.val.1.val + 1) {j : ℕ} (hj : 3 ^ m * (a.val.2.val + 1) ≤ j)
    (J : Vertex (k + m) × Vertex (k + m) → ℝ)
    (hs : SupportedBetween (m := m) a b J) (μ ν : Vertex m → ℝ)
    (hc : ∀ z, vertexCharge J z = subcellWeight b ν z - subcellWeight a μ z)
    (hν : ∑ z : Vertex m, ν z = 1) :
    lowerRayFlux J (3 ^ m * b.val.1.val) j = 1 := by
  classical
  let ψ (z : Vertex (k + m)) : ℝ := if z ∈ range (subcellVertex (m := m) b) then 1 else 0
  have hab : a ≠ b := fun he ↦ by subst b; omega
  have hdis := Set.disjoint_left.mp (subcellVertex_ranges_disjoint (m := m) hab)
  have hsum : (∑ z : Vertex (k + m), vertexCharge J z * ψ z) = 1 := calc
    _ = ∑ z : Vertex (k + m), subcellWeight b ν z := by
      apply Finset.sum_congr rfl
      intro z _
      rw [hc z]
      by_cases hz : z ∈ range (subcellVertex (m := m) b)
      · simp only [ψ, hz, ite_true, mul_one]
        rw [subcellWeight_of_not_mem_range a μ (fun h ↦ hdis h hz), sub_zero]
      · simp only [ψ, hz, ite_false, mul_zero, subcellWeight_of_not_mem_range b ν hz]
    _ = 1 := (sum_subcellWeight b ν).trans hν
  rw [lowerRayFlux_eq_sum_edges]
  calc
    _ = ∑ e ∈ edges (k + m), J e * (ψ e.2 - ψ e.1) := by
      apply Finset.sum_congr rfl
      intro e he
      by_cases h : J e = 0
      · simp [h]
      · rcases hs e h with ⟨ha, hb⟩ | ⟨hb, ha⟩
        · rw [ite_eq_left (crossesLowerRay_of_east_seam hx hj he ha hb)]
          simp only [ψ, hb, ite_true, ite_eq_right (fun h ↦ hdis ha h), sub_zero, mul_one]
        · exact (east_seam_cannot_reverse hx he ha hb).elim
    _ = ∑ z : Vertex (k + m), vertexCharge J z * ψ z :=
      (primalFaceGraph (k + m)).sum_increment_mul_eq_sum_faceSum J ψ
    _ = 1 := hsum

end AttainmentCarpet
