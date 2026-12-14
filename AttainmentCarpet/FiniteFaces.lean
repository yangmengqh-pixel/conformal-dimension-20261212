module

public import AttainmentCarpet.StreamBoundary

/-!
# Faces from the missing-edge relation

We identify grid corners across an interior dual segment when the primal
edge crossing it is missing. This equivalence is structural and is
independent of the voltage and of any vanishing currents on actual edges.
-/

public section

open scoped BigOperators

namespace AttainmentCarpet

/-- Grid corners, including the boundary of the square. -/
abbrev GridCorner (n : ℕ) := {z : ℕ × ℕ // z.1 ≤ 3 ^ n ∧ z.2 ≤ 3 ^ n}

/-- Absence of an original edge permits a dual face identification. The
condition on the fixed coordinate keeps all boundary wedges separate. -/
@[expose] def MissingPrimalEdge {n : ℕ} (a b : GridCorner n) : Prop :=
  (0 < a.val.1 ∧ a.val.1 < 3 ^ n ∧ b.val = (a.val.1, a.val.2 + 1) ∧
    ¬ ∃ e ∈ edges n, CrossesUpward e a.val.1 a.val.2) ∨
  (0 < a.val.2 ∧ a.val.2 < 3 ^ n ∧ b.val = (a.val.1 + 1, a.val.2) ∧
    ¬ ∃ e ∈ edges n, CrossesRightward e a.val.1 a.val.2)

/-- Quotient of the rectangular dual grid by structural missing edges. -/
abbrev GridFace (n : ℕ) := Quot (MissingPrimalEdge (n := n))

/-- The point on the left of the oriented segment between the two centers. -/
@[expose] def leftCorner {n : ℕ} (e : Vertex n × Vertex n) : GridCorner n :=
  ⟨(e.2.val.1.val, e.1.val.2.val + 1), e.2.val.1.isLt.le, e.1.val.2.isLt⟩

/-- The point on the right of the oriented segment between the two centers. -/
@[expose] def rightCorner {n : ℕ} (e : Vertex n × Vertex n) : GridCorner n :=
  ⟨(e.1.val.1.val + 1, e.2.val.2.val), e.1.val.1.isLt, e.2.val.2.isLt.le⟩

/-- Left face of an original edge. -/
@[expose] def leftFace {n : ℕ} (e : Vertex n × Vertex n) : GridFace n :=
  Quot.mk _ (leftCorner e)

/-- Right face of an original edge. -/
@[expose] def rightFace {n : ℕ} (e : Vertex n × Vertex n) : GridFace n :=
  Quot.mk _ (rightCorner e)

theorem horizontalCurrent_of_crosses {n : ℕ} (J : Vertex n × Vertex n → ℝ)
    {e : Vertex n × Vertex n} (he : e ∈ edges n) {i j : ℕ}
    (hc : CrossesUpward e i j) : horizontalCurrent J i j = J e := by
  unfold horizontalCurrent
  rw [Finset.sum_eq_single_of_mem e he]
  · exact ite_eq_left hc
  · intro f _ hne
    apply ite_eq_right
    intro hf
    have hF : CrossesUpward f i j := hf
    rcases hc with ⟨ha, hb, hc, hd⟩
    rcases hF with ⟨ha', hb', hc', hd'⟩
    apply hne
    apply Prod.ext
    · apply gridPosition_injective n
      exact Prod.ext (by dsimp only [gridPosition]; omega) (hb'.trans hb.symm)
    · apply gridPosition_injective n
      exact Prod.ext (hc'.trans hc.symm) (hd'.trans hd.symm)

theorem verticalCurrent_of_crosses {n : ℕ} (J : Vertex n × Vertex n → ℝ)
    {e : Vertex n × Vertex n} (he : e ∈ edges n) {i j : ℕ}
    (hc : CrossesRightward e i j) : verticalCurrent J i j = J e := by
  unfold verticalCurrent
  rw [Finset.sum_eq_single_of_mem e he]
  · exact ite_eq_left hc
  · intro f _ hne
    apply ite_eq_right
    intro hf
    have hF : CrossesRightward f i j := hf
    rcases hc with ⟨ha, hb, hc, hd⟩
    rcases hF with ⟨ha', hb', hc', hd'⟩
    apply hne
    apply Prod.ext
    · apply gridPosition_injective n
      exact Prod.ext (hb'.trans hb.symm) (by dsimp only [gridPosition]; omega)
    · apply gridPosition_injective n
      exact Prod.ext (hd'.trans hd.symm) (hc'.trans hc.symm)

/-- Rotated difference of a grid-corner array, using the original edge orientation. -/
@[expose] noncomputable def rotatedCurrent {n : ℕ} (S : ℕ → ℕ → ℝ)
    (e : Vertex n × Vertex n) : ℝ :=
  S (leftCorner e).val.1 (leftCorner e).val.2 -
    S (rightCorner e).val.1 (rightCorner e).val.2

theorem rotatedCurrent_of_crossesUpward {n : ℕ} (S : ℕ → ℕ → ℝ)
    {e : Vertex n × Vertex n} {i j : ℕ} (h : CrossesUpward e i j) :
    rotatedCurrent S e = S i (j + 1) - S i j := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  simp only [rotatedCurrent, leftCorner, rightCorner, h₁, h₂, h₃, h₄]

theorem rotatedCurrent_of_crossesRightward {n : ℕ} (S : ℕ → ℕ → ℝ)
    {e : Vertex n × Vertex n} {i j : ℕ} (h : CrossesRightward e i j) :
    rotatedCurrent S e = S i j - S (i + 1) j := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  simp only [rotatedCurrent, leftCorner, rightCorner, h₁, h₂, h₃, h₄]

theorem IsGridStream.rotatedCurrent_eq {n : ℕ} {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S) {e : Vertex n × Vertex n} (he : e ∈ edges n) :
    rotatedCurrent S e = J e := by
  rcases (Finset.mem_filter.mp he).2 with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · have hc : CrossesUpward e e.2.val.1.val e.1.val.2.val :=
      ⟨hx.symm, rfl, rfl, congrArg Fin.val hy⟩
    rw [rotatedCurrent_of_crossesUpward S hc,
      hS.upStep _ (by omega) e.2.val.1.isLt _ e.1.val.2.isLt,
      horizontalCurrent_of_crosses J he hc]
  · have hc : CrossesRightward e e.1.val.1.val e.2.val.2.val :=
      ⟨hy.symm, rfl, rfl, congrArg Fin.val hx⟩
    rw [rotatedCurrent_of_crossesRightward S hc, ← neg_sub,
      hS.rightStep _ e.1.val.1.isLt _ e.2.val.2.isLt.le,
      verticalCurrent_of_crosses J he hc, neg_neg]

/-- A grid stream descends to the quotient by missing primal edges. -/
@[expose] noncomputable def IsGridStream.faceValues {n : ℕ} {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S) : GridFace n → ℝ := by
  classical
  refine Quot.lift (fun a : GridCorner n ↦ S a.val.1 a.val.2) ?_
  intro a b hab
  rcases hab with ⟨hi, him, hb, hmiss⟩ | ⟨hj, hjm, hb, hmiss⟩
  · have hJ : horizontalCurrent J a.val.1 a.val.2 = 0 := by
      unfold horizontalCurrent
      exact Finset.sum_eq_zero fun e he ↦ ite_eq_right (fun hc ↦ hmiss ⟨e, he, hc⟩)
    have hlt : a.val.2 < 3 ^ n := by
      have h := b.property.2
      rw [hb] at h
      exact h
    have hd := hS.upStep _ hi him _ hlt
    rw [hJ, sub_eq_zero] at hd
    simpa only [hb] using hd.symm
  · have hJ : verticalCurrent J a.val.1 a.val.2 = 0 := by
      unfold verticalCurrent
      exact Finset.sum_eq_zero fun e he ↦ ite_eq_right (fun hc ↦ hmiss ⟨e, he, hc⟩)
    have hlt : a.val.1 < 3 ^ n := by
      have h := b.property.1
      rw [hb] at h
      exact h
    have hd := hS.rightStep _ hlt _ hjm.le
    rw [hJ, neg_zero, sub_eq_zero] at hd
    simpa only [hb] using hd.symm

@[simp] theorem IsGridStream.faceValues_mk {n : ℕ} {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S) (a : GridCorner n) :
    hS.faceValues (Quot.mk _ a) = S a.val.1 a.val.2 := rfl

/-- A voltage minimizer admits a stream on the missing-edge quotient with
the exact conjugate-current equation on every retained edge. -/
theorem exists_face_stream {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g) :
    ∃ s : GridFace n → ℝ, ∀ e ∈ edges n,
      s (leftFace e) - s (rightFace e) = signedPower p (h e.2 - h e.1) := by
  let J : Vertex n × Vertex n → ℝ := fun e ↦ signedPower p (h e.2 - h e.1)
  obtain ⟨S, hbot, htop, hx, hy⟩ := exists_voltage_stream hn hp hh hmin
  have hS : IsGridStream J S :=
    ⟨fun i hi ↦ (hbot i hi).trans (hbot 0 (Nat.zero_le _)).symm, htop, hx, hy⟩
  refine ⟨hS.faceValues, fun e he ↦ ?_⟩
  rw [leftFace, rightFace, IsGridStream.faceValues_mk, IsGridStream.faceValues_mk]
  exact hS.rotatedCurrent_eq he

end AttainmentCarpet
