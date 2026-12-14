module

public import AttainmentCarpet.SubcellStream

/-!
# Inherited face values on a restricted network

A missing interior segment of the model joins the same original face
after rescaling the cell into the whole network. The model quotient
therefore maps into the whole face quotient, including its boundary
wedges.
-/

public section

open Set

namespace AttainmentCarpet

theorem subcellEdgeEmbedding_crossesUpward_iff {k m : ℕ} (a : Vertex k)
    (e : Vertex m × Vertex m) (i j : ℕ) :
    CrossesUpward ((subcellEdgeEmbedding a) e)
      (3 ^ m * gridIndex a 0 + i) (3 ^ m * gridIndex a 1 + j) ↔ CrossesUpward e i j := by
  change (gridIndex (subcellVertex a e.1) 0 + 1 = 3 ^ m * gridIndex a 0 + i ∧
    gridIndex (subcellVertex a e.1) 1 = 3 ^ m * gridIndex a 1 + j ∧
    gridIndex (subcellVertex a e.2) 0 = 3 ^ m * gridIndex a 0 + i ∧
    gridIndex (subcellVertex a e.2) 1 = 3 ^ m * gridIndex a 1 + j) ↔ CrossesUpward e i j
  simp only [gridIndex_subcellVertex]
  simp only [CrossesUpward,gridIndex,Matrix.cons_val_zero,Matrix.cons_val_one]
  omega

theorem subcellEdgeEmbedding_crossesRightward_iff {k m : ℕ} (a : Vertex k)
    (e : Vertex m × Vertex m) (i j : ℕ) :
    CrossesRightward ((subcellEdgeEmbedding a) e)
      (3 ^ m * gridIndex a 0 + i) (3 ^ m * gridIndex a 1 + j) ↔ CrossesRightward e i j := by
  change (gridIndex (subcellVertex a e.1) 1 + 1 = 3 ^ m * gridIndex a 1 + j ∧
    gridIndex (subcellVertex a e.1) 0 = 3 ^ m * gridIndex a 0 + i ∧
    gridIndex (subcellVertex a e.2) 1 = 3 ^ m * gridIndex a 1 + j ∧
    gridIndex (subcellVertex a e.2) 0 = 3 ^ m * gridIndex a 0 + i) ↔ CrossesRightward e i j
  simp only [gridIndex_subcellVertex]
  simp only [CrossesRightward,gridIndex,Matrix.cons_val_zero,Matrix.cons_val_one]
  omega

theorem exists_subcell_edge_crossing_upward_iff {k m : ℕ} (a : Vertex k) {i j : ℕ}
    (hi : 0 < i) (hI : i < 3 ^ m) (hj : j < 3 ^ m) :
    (∃ e ∈ edges (k+m), CrossesUpward e
      (3 ^ m * gridIndex a 0 + i) (3 ^ m * gridIndex a 1 + j)) ↔
      ∃ e ∈ edges m, CrossesUpward e i j := by
  constructor
  · rintro ⟨⟨b,c⟩,he,hcross⟩
    change b.val.1.val + 1 = 3 ^ m * gridIndex a 0 + i ∧
      b.val.2.val = 3 ^ m * gridIndex a 1 + j ∧
      c.val.1.val = 3 ^ m * gridIndex a 0 + i ∧ c.val.2.val = 3 ^ m * gridIndex a 1 + j at hcross
    have hb : b ∈ range (subcellVertex (m := m) a) := by
      apply (mem_range_subcellVertex_iff a b).mpr
      intro l
      fin_cases l
      · change 3 ^ m * gridIndex a 0 ≤ b.val.1.val ∧ b.val.1.val < 3 ^ m * gridIndex a 0 + 3 ^ m
        omega
      · change 3 ^ m * gridIndex a 1 ≤ b.val.2.val ∧ b.val.2.val < 3 ^ m * gridIndex a 1 + 3 ^ m
        omega
    have hc : c ∈ range (subcellVertex (m := m) a) := by
      apply (mem_range_subcellVertex_iff a c).mpr
      intro l
      fin_cases l
      · change 3 ^ m * gridIndex a 0 ≤ c.val.1.val ∧ c.val.1.val < 3 ^ m * gridIndex a 0 + 3 ^ m
        omega
      · change 3 ^ m * gridIndex a 1 ≤ c.val.2.val ∧ c.val.2.val < 3 ^ m * gridIndex a 1 + 3 ^ m
        omega
    obtain ⟨b,rfl⟩ := hb
    obtain ⟨c,rfl⟩ := hc
    exact ⟨(b,c),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(isSideEdge_subcellVertex_iff a b c).mp
      (Finset.mem_filter.mp he).2⟩,(subcellEdgeEmbedding_crossesUpward_iff a (b,c) i j).mp hcross⟩
  · rintro ⟨e,he,hc⟩
    exact ⟨subcellEdgeEmbedding a e,subcellEdgeEmbedding_mem_edges a he,
      (subcellEdgeEmbedding_crossesUpward_iff a e i j).mpr hc⟩

theorem exists_subcell_edge_crossing_rightward_iff {k m : ℕ} (a : Vertex k) {i j : ℕ}
    (hi : i < 3 ^ m) (hj : 0 < j) (hJ : j < 3 ^ m) :
    (∃ e ∈ edges (k+m), CrossesRightward e
      (3 ^ m * gridIndex a 0 + i) (3 ^ m * gridIndex a 1 + j)) ↔
      ∃ e ∈ edges m, CrossesRightward e i j := by
  constructor
  · rintro ⟨⟨b,c⟩,he,hcross⟩
    change b.val.2.val + 1 = 3 ^ m * gridIndex a 1 + j ∧
      b.val.1.val = 3 ^ m * gridIndex a 0 + i ∧
      c.val.2.val = 3 ^ m * gridIndex a 1 + j ∧ c.val.1.val = 3 ^ m * gridIndex a 0 + i at hcross
    have hb : b ∈ range (subcellVertex (m := m) a) := by
      apply (mem_range_subcellVertex_iff a b).mpr
      intro l
      fin_cases l
      · change 3 ^ m * gridIndex a 0 ≤ b.val.1.val ∧ b.val.1.val < 3 ^ m * gridIndex a 0 + 3 ^ m
        omega
      · change 3 ^ m * gridIndex a 1 ≤ b.val.2.val ∧ b.val.2.val < 3 ^ m * gridIndex a 1 + 3 ^ m
        omega
    have hc : c ∈ range (subcellVertex (m := m) a) := by
      apply (mem_range_subcellVertex_iff a c).mpr
      intro l
      fin_cases l
      · change 3 ^ m * gridIndex a 0 ≤ c.val.1.val ∧ c.val.1.val < 3 ^ m * gridIndex a 0 + 3 ^ m
        omega
      · change 3 ^ m * gridIndex a 1 ≤ c.val.2.val ∧ c.val.2.val < 3 ^ m * gridIndex a 1 + 3 ^ m
        omega
    obtain ⟨b,rfl⟩ := hb
    obtain ⟨c,rfl⟩ := hc
    exact ⟨(b,c),Finset.mem_filter.mpr ⟨Finset.mem_univ _,(isSideEdge_subcellVertex_iff a b c).mp
      (Finset.mem_filter.mp he).2⟩,(subcellEdgeEmbedding_crossesRightward_iff a (b,c) i j).mp hcross⟩
  · rintro ⟨e,he,hc⟩
    exact ⟨subcellEdgeEmbedding a e,subcellEdgeEmbedding_mem_edges a he,
      (subcellEdgeEmbedding_crossesRightward_iff a e i j).mpr hc⟩

theorem missingPrimalEdge_subcellCorner {k m : ℕ} (a : Vertex k) {u v : GridCorner m}
    (h : MissingPrimalEdge u v) : MissingPrimalEdge (subcellCorner a u) (subcellCorner a v) := by
  have hI (l : Fin 2) : 3 ^ m * gridIndex a l + 3 ^ m ≤ 3 ^ (k+m) := by
    have ha : gridIndex a l + 1 ≤ 3 ^ k := by
      fin_cases l
      · exact a.val.1.isLt
      · exact a.val.2.isLt
    calc
      _ = 3 ^ m * (gridIndex a l + 1) := by rw [Nat.mul_add,Nat.mul_one]
      _ ≤ 3 ^ m * 3 ^ k := Nat.mul_le_mul_left _ ha
      _ = _ := by rw [← pow_add,Nat.add_comm]
  rcases h with ⟨h₁,h₂,hv,hmiss⟩ | ⟨h₁,h₂,hv,hmiss⟩
  · have hj : u.val.2 < 3 ^ m := by
      have hh := v.property.2
      rw [hv] at hh
      exact hh
    refine Or.inl ⟨?_,?_,?_,?_⟩
    · change 0 < 3 ^ m * gridIndex a 0 + u.val.1
      omega
    · change 3 ^ m * gridIndex a 0 + u.val.1 < 3 ^ (k+m)
      exact (Nat.add_lt_add_left h₂ _).trans_le (hI 0)
    · change (3 ^ m * gridIndex a 0 + v.val.1,3 ^ m * gridIndex a 1 + v.val.2) =
        (3 ^ m * gridIndex a 0 + u.val.1,3 ^ m * gridIndex a 1 + u.val.2 + 1)
      rw [hv,Nat.add_assoc]
    · exact fun he ↦ hmiss ((exists_subcell_edge_crossing_upward_iff a h₁ h₂ hj).mp he)
  · have hi : u.val.1 < 3 ^ m := by
      have hh := v.property.1
      rw [hv] at hh
      exact hh
    refine Or.inr ⟨?_,?_,?_,?_⟩
    · change 0 < 3 ^ m * gridIndex a 1 + u.val.2
      omega
    · change 3 ^ m * gridIndex a 1 + u.val.2 < 3 ^ (k+m)
      exact (Nat.add_lt_add_left h₂ _).trans_le (hI 1)
    · change (3 ^ m * gridIndex a 0 + v.val.1,3 ^ m * gridIndex a 1 + v.val.2) =
        (3 ^ m * gridIndex a 0 + u.val.1 + 1,3 ^ m * gridIndex a 1 + u.val.2)
      rw [hv,Nat.add_assoc]
    · exact fun he ↦ hmiss ((exists_subcell_edge_crossing_rightward_iff a hi h₁ h₂).mp he)

/-- Send the model face class to its original ambient face. -/
@[expose] def subcellFace {k m : ℕ} (a : Vertex k) : GridFace m → GridFace (k+m) :=
  Quot.lift (fun u ↦ Quot.mk _ (subcellCorner a u))
    (fun _ _ h ↦ Quot.sound (missingPrimalEdge_subcellCorner a h))

theorem subcellFace_leftFace {k m : ℕ} (a : Vertex k) (e : ↥(edges m)) :
    subcellFace a (leftFace e.val) = leftFace (subcellEdge a e).val := by
  change Quot.mk _ (subcellCorner a (leftCorner e.val)) = Quot.mk _ (leftCorner (subcellEdge a e).val)
  rw [subcellCorner_leftCorner]

theorem subcellFace_rightFace {k m : ℕ} (a : Vertex k) (e : ↥(edges m)) :
    subcellFace a (rightFace e.val) = rightFace (subcellEdge a e).val := by
  change Quot.mk _ (subcellCorner a (rightCorner e.val)) = Quot.mk _ (rightCorner (subcellEdge a e).val)
  rw [subcellCorner_rightCorner]

theorem faceIncrement_rescale_subcell {k m : ℕ} (a : Vertex k) (p : ℝ)
    {t : ℝ} (ht : 0 < t) (h₀ S₀ : ℝ) (H : Vertex (k+m) → ℝ) (S : ℕ → ℕ → ℝ)
    (hS : IsGridStream (fun e ↦ signedPower p (H e.2 - H e.1)) S) (e : ↥(edges m)) :
    let V (v : Vertex m) := (H (subcellVertex a v) - h₀) / t
    let W (f : GridFace m) := (hS.faceValues (subcellFace a f) - S₀) / t ^ (p-1)
    W (leftFace e.val) - W (rightFace e.val) = signedPower p (V e.val.2 - V e.val.1) := by
  dsimp only
  rw [subcellFace_leftFace,subcellFace_rightFace,← sub_div]
  have h := hS.rotatedCurrent_eq (subcellEdge a e).property
  have h₁ : H (subcellVertex a e.val.2) - h₀ - (H (subcellVertex a e.val.1)-h₀) =
      H (subcellEdge a e).val.2 - H (subcellEdge a e).val.1 := by
    change H (subcellVertex a e.val.2) - h₀ - (H (subcellVertex a e.val.1) - h₀) =
      H (subcellVertex a e.val.2) - H (subcellVertex a e.val.1)
    ring
  change _ = signedPower p ((H (subcellVertex a e.val.2)-h₀)/t - (H (subcellVertex a e.val.1)-h₀)/t)
  rw [← sub_div,h₁,signedPower_div_pos p _ ht,← h]
  congr 1
  unfold rotatedCurrent
  simp only [leftFace,rightFace,IsGridStream.faceValues_mk]
  ring

end AttainmentCarpet
