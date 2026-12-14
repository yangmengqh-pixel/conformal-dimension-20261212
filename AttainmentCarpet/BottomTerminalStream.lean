module

public import AttainmentCarpet.CirculationStream
public import AttainmentCarpet.SidePorts

/-!
# A face potential for a current with bottom terminals

Integration starts at the top. On the other two nonbottom sides the
horizontal current is zero. The change of the bottom trace across a
bottom vertex equals its incoming charge.
-/

public section

open scoped BigOperators

namespace AttainmentCarpet

theorem exists_stream_of_bottom_terminal_current {n : ℕ} (J : Vertex n × Vertex n → ℝ)
    (hcharge : ∀ a : Vertex n, 0 < a.val.2.val → vertexCharge J a = 0) :
    ∃ (S : ℕ → ℕ → ℝ) (s : GridFace n → ℝ),
      (∀ z : GridCorner n, s (Quot.mk _ z) = S z.val.1 z.val.2) ∧
      (∀ i ≤ 3^n, S i (3^n) = 0) ∧
      (∀ j, S 0 j = 0 ∧ S (3^n) j = 0) ∧
      (∀ i < 3^n, ∀ j ∈ Set.Ioc 0 (3^n),
        S (i+1) j - S i j = -verticalCurrent J i j) ∧
      (∀ i j, S i (j+1) - S i j = horizontalCurrent J i j) ∧
      (∀ i : Fin (3^n), S (i.val+1) 0 - S i.val 0 =
        vertexCharge J (SquareSide.bottom.portVertex n i)) ∧
      ∀ e ∈ edges n, s (leftFace e) - s (rightFace e) = J e := by
  let N := 3^n
  let S (i j : ℕ) :=
    (∑ b ∈ Finset.range j, horizontalCurrent J i b) -
      ∑ b ∈ Finset.range N, horizontalCurrent J i b
  have htop (i : ℕ) : S i N = 0 := sub_self _
  have hsides (j : ℕ) : S 0 j = 0 ∧ S N j = 0 := by
    constructor <;> simp only [S,horizontalCurrent_eq_zero_of_outerSide J (i := 0) (Or.inl rfl),
      horizontalCurrent_eq_zero_of_outerSide J (i := N) (Or.inr rfl),Finset.sum_const_zero,sub_zero]
  have hup (i j : ℕ) : S i (j+1)-S i j = horizontalCurrent J i j := by
    simp only [S,Finset.sum_range_succ]
    ring
  have hdiv (i j : ℕ) (hj : 0 < j) : horizontalCurrent J (i+1) j - horizontalCurrent J i j +
      (verticalCurrent J i (j+1) - verticalCurrent J i j) = 0 := by
    by_cases he : ∃ a : Vertex n, gridPosition a = (i,j)
    · obtain ⟨a,ha⟩ := he
      have hx : a.val.1.val = i := congrArg Prod.fst ha
      have hy : a.val.2.val = j := congrArg Prod.snd ha
      have h := vertexCharge_eq_neg_grid_divergence J a
      rw [hcharge a (hy.symm ▸ hj),hx,hy,eq_comm,neg_eq_zero] at h
      exact h
    · rw [grid_divergence_eq_edge_sum]
      exact Finset.sum_eq_zero fun e _ ↦ by
        rw [ite_eq_right (fun h ↦ he ⟨e.1,h⟩),ite_eq_right (fun h ↦ he ⟨e.2,h⟩),sub_self]
  have hzero (i j : ℕ) (hj : j = 0 ∨ j = N) : verticalCurrent J i j = 0 := by
    unfold verticalCurrent CrossesRightward
    apply Finset.sum_eq_zero
    intro e _
    have hlt : e.2.val.2.val < N := e.2.val.2.isLt
    exact ite_eq_right (by omega)
  have hright (i j : ℕ) (hj : 0 < j) (hJ : j ≤ N) : S (i+1) j-S i j = -verticalCurrent J i j := by
    refine Nat.decreasingInduction' (motive := fun v ↦ S (i+1) v-S i v = -verticalCurrent J i v)
      (fun v _ hv ih ↦ ?_) hJ ?_
    · linarith only [hup i v,hup (i+1) v,ih,hdiv i v (hj.trans_le hv)]
    · rw [htop,htop,hzero i N (Or.inr rfl),neg_zero,sub_zero]
  have hbot (i : Fin N) : S (i.val+1) 0-S i.val 0 = vertexCharge J (SquareSide.bottom.portVertex n i) := by
    rw [vertexCharge_eq_neg_grid_divergence]
    change S (i.val+1) 0-S i.val 0 = -(horizontalCurrent J (i.val+1) 0 - horizontalCurrent J i.val 0 +
      (verticalCurrent J i.val 1 - verticalCurrent J i.val 0))
    rw [hzero i.val 0 (Or.inl rfl),sub_zero]
    linarith only [hup i.val 0,hup (i.val+1) 0,hright i.val 1 zero_lt_one (grid_width_pos n)]
  let s : GridFace n → ℝ := Quot.lift (fun z : GridCorner n ↦ S z.val.1 z.val.2) (by
    intro z w hzw
    rcases hzw with ⟨_,_,hw,hmiss⟩ | ⟨hpos,_,hw,hmiss⟩
    · have hJ : horizontalCurrent J z.val.1 z.val.2 = 0 :=
        Finset.sum_eq_zero fun e he ↦ ite_eq_right (fun hc ↦ hmiss ⟨e,he,hc⟩)
      have h := hup z.val.1 z.val.2
      rw [hJ,sub_eq_zero] at h
      simpa only [hw] using h.symm
    · have hJ : verticalCurrent J z.val.1 z.val.2 = 0 :=
        Finset.sum_eq_zero fun e he ↦ ite_eq_right (fun hc ↦ hmiss ⟨e,he,hc⟩)
      have h := hright z.val.1 z.val.2 hpos z.property.2
      rw [hJ,neg_zero,sub_eq_zero] at h
      simpa only [hw] using h.symm)
  refine ⟨S,s,fun _ ↦ rfl,fun i _ ↦ htop i,hsides,fun i _ j hj ↦ hright i j hj.1 hj.2,hup,hbot,?_⟩
  intro e he
  change rotatedCurrent S e = J e
  rcases (Finset.mem_filter.mp he).2 with ⟨hx,hy⟩ | ⟨hy,hx⟩
  · have hc : CrossesUpward e e.2.val.1.val e.1.val.2.val :=
      ⟨hx.symm,rfl,rfl,congrArg Fin.val hy⟩
    rw [rotatedCurrent_of_crossesUpward S hc,hup,horizontalCurrent_of_crosses J he hc]
  · have hc : CrossesRightward e e.1.val.1.val e.2.val.2.val :=
      ⟨hy.symm,rfl,rfl,congrArg Fin.val hx⟩
    have hpos : 0 < e.2.val.2.val := by have hh := hy.symm; omega
    rw [rotatedCurrent_of_crossesRightward S hc,← neg_sub,
      hright _ _ hpos e.2.val.2.isLt.le,verticalCurrent_of_crosses J he hc,neg_neg]

end AttainmentCarpet
