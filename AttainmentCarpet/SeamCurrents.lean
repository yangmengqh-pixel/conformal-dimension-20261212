module

public import AttainmentCarpet.SidePorts
public import AttainmentCarpet.SubcellCurrent

/-!
# Transfer of a port law across an interface

The connector uses only fine edges with one endpoint in each specified
block. Its incoming and outgoing charges are the two matching port laws.
-/

public section

open Function Set
open scoped BigOperators

namespace AttainmentCarpet

/-- Carry weights on the model vertices into the original fine network. -/
@[expose] noncomputable def subcellWeight {k m : ℕ} (a : Vertex k) (μ : Vertex m → ℝ)
    (z : Vertex (k + m)) : ℝ :=
  ∑ b : Vertex m, if subcellVertex a b = z then μ b else 0

theorem subcellWeight_at_subcellVertex {k m : ℕ} (a : Vertex k) (μ : Vertex m → ℝ)
    (b : Vertex m) : subcellWeight a μ (subcellVertex a b) = μ b := by
  classical
  unfold subcellWeight
  rw [Finset.sum_eq_single_of_mem b (Finset.mem_univ _)]
  · simp
  · intro c _ hcb
    exact ite_eq_right fun h ↦ hcb (injective_subcellVertex a h)

theorem subcellWeight_of_not_mem_range {k m : ℕ} (a : Vertex k) (μ : Vertex m → ℝ)
    {z : Vertex (k + m)} (hz : z ∉ range (subcellVertex (m := m) a)) :
    subcellWeight a μ z = 0 := by
  exact Finset.sum_eq_zero fun b _ ↦ ite_eq_right fun h ↦ hz ⟨b, h⟩

theorem subcellWeight_sub {k m : ℕ} (a : Vertex k) (μ ν : Vertex m → ℝ)
    (z : Vertex (k + m)) :
    subcellWeight a (fun b ↦ μ b - ν b) z = subcellWeight a μ z - subcellWeight a ν z := by
  classical
  unfold subcellWeight
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro b _
  by_cases h : subcellVertex a b = z <;> simp [h]

theorem vertexCharge_subcellCurrent_eq_subcellWeight {k m : ℕ} (a : Vertex k)
    (J : Vertex m × Vertex m → ℝ) (z : Vertex (k + m)) :
    vertexCharge (subcellCurrent a J) z = subcellWeight a (vertexCharge J) z := by
  by_cases hz : z ∈ range (subcellVertex (m := m) a)
  · obtain ⟨b, rfl⟩ := hz
    rw [vertexCharge_subcellCurrent, subcellWeight_at_subcellVertex]
  · rw [vertexCharge_subcellCurrent_of_not_mem_range a J hz, subcellWeight_of_not_mem_range a _ hz]

theorem subcellWeight_eq_sum_portVertex {k m : ℕ} (a : Vertex k) (s : SquareSide)
    (μ : Vertex m → ℝ) (hμ : ∀ b, ¬ s.Contains b → μ b = 0) (z : Vertex (k + m)) :
    subcellWeight a μ z =
      ∑ i : Fin (3 ^ m), if subcellVertex a (s.portVertex m i) = z then μ (s.portVertex m i) else 0 := by
  classical
  exact (s.sum_portVertex_of_supported
    (fun b ↦ if subcellVertex a b = z then μ b else 0)
    (fun b hb ↦ by rw [hμ b hb, ite_self])).symm

/-- Directions in `edges` order, choosing the appropriate ports at each end. -/
@[expose] def seamEdge {k m : ℕ} (a b : Vertex k) (s t : SquareSide) (i : Fin (3 ^ m)) :
    Vertex (k + m) × Vertex (k + m) :=
  (subcellVertex a (s.portVertex m i), subcellVertex b (t.portVertex m i))

theorem exists_seamCurrent {k m : ℕ} (a b : Vertex k) (s t : SquareSide)
    (μ ν : Vertex m → ℝ)
    (hμ : IsPortProbability s.Contains μ) (hν : IsPortProbability t.Contains ν)
    (hmatch : ∀ i, μ (s.portVertex m i) = ν (t.portVertex m i))
    (hedge : ∀ i : Fin (3 ^ m), IsSideEdge (seamEdge a b s t i).1 (seamEdge a b s t i).2)
    {q : ℝ} (hq : 1 ≤ q) :
    ∃ J : Vertex (k + m) × Vertex (k + m) → ℝ,
      (∀ z, vertexCharge J z = subcellWeight b ν z - subcellWeight a μ z) ∧
      (∑ e ∈ edges (k + m), |J e| ^ q) ≤ 1 ∧
      ∀ e, J e ≠ 0 → ∃ i : Fin (3 ^ m), seamEdge a b s t i = e := by
  classical
  let w (i : Fin (3 ^ m)) := μ (s.portVertex m i)
  have he (i : Fin (3 ^ m)) (_ : i ∈ Finset.univ) : seamEdge a b s t i ∈ edges (k + m) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hedge i⟩
  refine ⟨currentOnEdges Finset.univ (seamEdge a b s t) w, ?_, ?_, ?_⟩
  · intro z
    rw [vertexCharge_currentOnEdges _ _ _ he, Finset.sum_sub_distrib,
      subcellWeight_eq_sum_portVertex b t ν hν.support,
      subcellWeight_eq_sum_portVertex a s μ hμ.support]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    change (if subcellVertex b (t.portVertex m i) = z then μ (s.portVertex m i) else 0) =
      (if subcellVertex b (t.portVertex m i) = z then ν (t.portVertex m i) else 0)
    rw [hmatch i]
  · have hinj : Injective (seamEdge (m := m) a b s t) := by
      intro i j h
      exact s.injective_portVertex m (injective_subcellVertex a (congrArg Prod.fst h))
    apply current_cost_probability_edges_le_one _ _ _ he hinj.injOn
      (fun i _ ↦ hμ.nonneg (s.portVertex m i)) _ hq
    exact (s.sum_portVertex_of_supported μ hμ.support).trans hμ.total
  · intro e h
    by_contra! hne
    apply h
    unfold currentOnEdges
    exact Finset.sum_eq_zero fun i _ ↦ ite_eq_right (Ne.symm (hne i))

/-- The two facing ports of an oriented interface between retained blocks. -/
inductive JoinedPorts {k : ℕ} : Vertex k → SquareSide → Vertex k → SquareSide → Prop
  | east {a b : Vertex k} (hx : b.val.1.val = a.val.1.val + 1) (hy : b.val.2 = a.val.2) :
      JoinedPorts a .right b .left
  | north {a b : Vertex k} (hy : b.val.2.val = a.val.2.val + 1) (hx : b.val.1 = a.val.1) :
      JoinedPorts a .top b .bottom
  | west {a b : Vertex k} (hx : a.val.1.val = b.val.1.val + 1) (hy : a.val.2 = b.val.2) :
      JoinedPorts a .left b .right
  | south {a b : Vertex k} (hy : a.val.2.val = b.val.2.val + 1) (hx : a.val.1 = b.val.1) :
      JoinedPorts a .bottom b .top

theorem JoinedPorts.ne {k : ℕ} {a b : Vertex k} {s t : SquareSide}
    (h : JoinedPorts a s b t) : a ≠ b := by
  intro he
  subst b
  cases h <;> omega

/-- Every nonzero edge joins the two specified blocks, in either orientation. -/
@[expose] def SupportedBetween {k m : ℕ} (a b : Vertex k)
    (J : Vertex (k + m) × Vertex (k + m) → ℝ) : Prop :=
  ∀ e, J e ≠ 0 →
    (e.1 ∈ range (subcellVertex (m := m) a) ∧ e.2 ∈ range (subcellVertex (m := m) b)) ∨
    (e.1 ∈ range (subcellVertex (m := m) b) ∧ e.2 ∈ range (subcellVertex (m := m) a))

private theorem supportedBetween_subcellCurrent {k m : ℕ} (a : Vertex k)
    (J : Vertex m × Vertex m → ℝ) : SupportedBetween (m := m) a a (subcellCurrent a J) := by
  intro e he
  obtain ⟨f, hf⟩ := mem_range_subcellEdgeEmbedding_of_subcellCurrent_ne_zero a J he
  exact Or.inl ⟨⟨f.1, congrArg Prod.fst hf⟩, ⟨f.2, congrArg Prod.snd hf⟩⟩

theorem SupportedBetween.disjoint {k m : ℕ} {a b c d : Vertex k}
    {J K : Vertex (k + m) × Vertex (k + m) → ℝ}
    (hJ : SupportedBetween (m := m) a b J) (hK : SupportedBetween (m := m) c d K)
    (hne : (a, b) ≠ (c, d)) (hrev : (a, b) ≠ (d, c)) (e : Vertex (k + m) × Vertex (k + m)) :
    J e = 0 ∨ K e = 0 := by
  by_contra! h
  have hblock {x : Vertex (k + m)} {u v : Vertex k}
      (hx : x ∈ range (subcellVertex (m := m) u)) (hy : x ∈ range (subcellVertex (m := m) v)) :
      u = v := by
    by_contra hn
    exact Set.disjoint_left.mp (subcellVertex_ranges_disjoint (m := m) hn) hx hy
  rcases hJ e h.1 with h₁ | h₁ <;> rcases hK e h.2 with h₂ | h₂
  · exact hne (Prod.ext (hblock h₁.1 h₂.1) (hblock h₁.2 h₂.2))
  · exact hrev (Prod.ext (hblock h₁.1 h₂.1) (hblock h₁.2 h₂.2))
  · exact hrev (Prod.ext (hblock h₁.2 h₂.2) (hblock h₁.1 h₂.1))
  · exact hne (Prod.ext (hblock h₁.2 h₂.2) (hblock h₁.1 h₂.1))

theorem HasSideFlow.exists_subcellCurrent {k m : ℕ} (a : Vertex k)
    {W : SquareSide → Vertex m → ℝ} {q C : ℝ} (hq : 0 < q)
    {s t : SquareSide} (h : HasSideFlow W q C s t) :
    ∃ J : Vertex (k + m) × Vertex (k + m) → ℝ,
      (∀ z, vertexCharge J z = subcellWeight a (W t) z - subcellWeight a (W s) z) ∧
      (∑ e ∈ edges (k + m), |J e| ^ q) ≤ C ∧ SupportedBetween (m := m) a a J := by
  obtain ⟨J, hcharge, hcost⟩ := h
  refine ⟨subcellCurrent a J, fun z ↦ ?_, ?_, supportedBetween_subcellCurrent a J⟩
  · rw [vertexCharge_subcellCurrent_eq_subcellWeight, funext hcharge, subcellWeight_sub]
  · rwa [current_cost_subcellCurrent a J hq]

theorem JoinedPorts.exists_current {k m : ℕ} {a b : Vertex k} {s t : SquareSide}
    (h : JoinedPorts a s b t) (W : SquareSide → Vertex m → ℝ)
    (hW : ∀ s, IsPortProbability s.Contains (W s))
    (hM : ∀ s z, W s.mirror (horizontalMirror z) = W s z)
    (hD : ∀ s z, W s.diagonal (diagonalReflection z) = W s z) {q : ℝ} (hq : 1 ≤ q) :
    ∃ J : Vertex (k + m) × Vertex (k + m) → ℝ,
      (∀ z, vertexCharge J z = subcellWeight b (W t) z - subcellWeight a (W s) z) ∧
      (∑ e ∈ edges (k + m), |J e| ^ q) ≤ 1 ∧ SupportedBetween (m := m) a b J := by
  have hforward {c d : Vertex k} {u v : SquareSide}
      (hmatch : ∀ i, W u (u.portVertex m i) = W v (v.portVertex m i))
      (hedge : ∀ i : Fin (3 ^ m), IsSideEdge (seamEdge c d u v i).1 (seamEdge c d u v i).2) :
      ∃ J : Vertex (k + m) × Vertex (k + m) → ℝ,
        (∀ z, vertexCharge J z = subcellWeight d (W v) z - subcellWeight c (W u) z) ∧
        (∑ e ∈ edges (k + m), |J e| ^ q) ≤ 1 ∧
        ∀ e, J e ≠ 0 → e.1 ∈ range (subcellVertex (m := m) c) ∧
          e.2 ∈ range (subcellVertex (m := m) d) := by
    obtain ⟨J, hcharge, hcost, hs⟩ :=
      exists_seamCurrent c d u v (W u) (W v) (hW u) (hW v) hmatch hedge hq
    refine ⟨J, hcharge, hcost, fun e hn ↦ ?_⟩
    obtain ⟨i, rfl⟩ := hs e hn
    exact ⟨⟨u.portVertex m i, rfl⟩, ⟨v.portVertex m i, rfl⟩⟩
  have hright {c d : Vertex k} (hx : d.val.1.val = c.val.1.val + 1) (hy : d.val.2 = c.val.2) :=
    hforward (matching_right_left_laws W hM) (right_left_subcells_share_edge hx hy)
  have htop {c d : Vertex k} (hy : d.val.2.val = c.val.2.val + 1) (hx : d.val.1 = c.val.1) :=
    hforward (matching_top_bottom_laws W hM hD) (top_bottom_subcells_share_edge hy hx)
  have hneg (J : Vertex (k + m) × Vertex (k + m) → ℝ) (z : Vertex (k + m)) :
      vertexCharge (fun e ↦ -J e) z = -vertexCharge J z := FaceGraph.faceSum_neg _ _ _
  cases h with
  | east hx hy =>
    obtain ⟨J, hc, hq', hs⟩ := hright hx hy
    exact ⟨J, hc, hq', fun e he ↦ Or.inl (hs e he)⟩
  | north hy hx =>
    obtain ⟨J, hc, hq', hs⟩ := htop hy hx
    exact ⟨J, hc, hq', fun e he ↦ Or.inl (hs e he)⟩
  | west hx hy =>
    obtain ⟨J, hc, hq', hs⟩ := hright hx hy
    refine ⟨fun e ↦ -J e, fun z ↦ by rw [hneg, hc, neg_sub], ?_,
      fun e he ↦ Or.inr (hs e fun hn ↦ he (by simp [hn]))⟩
    simpa only [abs_neg] using hq'
  | south hy hx =>
    obtain ⟨J, hc, hq', hs⟩ := htop hy hx
    refine ⟨fun e ↦ -J e, fun z ↦ by rw [hneg, hc, neg_sub], ?_,
      fun e he ↦ Or.inr (hs e fun hn ↦ he (by simp [hn]))⟩
    simpa only [abs_neg] using hq'

end AttainmentCarpet
