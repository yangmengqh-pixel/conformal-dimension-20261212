module

public import AttainmentCarpet.FiniteCurrentAssembly
public import AttainmentCarpet.SubcellEmbedding

/-!
# Insert a local current into the fine network
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet

/-- Extend the current by zero outside the internal edges of the cell. -/
@[expose] noncomputable def subcellCurrent {k m : ℕ} (a : Vertex k)
    (J : Vertex m × Vertex m → ℝ) : Vertex (k + m) × Vertex (k + m) → ℝ :=
  currentOnEdges (edges m) (subcellEdgeEmbedding a) J

theorem vertexCharge_subcellCurrent {k m : ℕ} (a : Vertex k) (J : Vertex m × Vertex m → ℝ)
    (b : Vertex m) : vertexCharge (subcellCurrent a J) (subcellVertex a b) = vertexCharge J b := by
  classical
  rw [subcellCurrent, vertexCharge_currentOnEdges _ _ _ (fun _ h ↦ subcellEdgeEmbedding_mem_edges a h)]
  unfold vertexCharge FaceGraph.faceSum
  apply Finset.sum_congr rfl
  intro e _
  have h (c : Vertex m) : subcellVertex a c = subcellVertex a b ↔ c = b :=
    (injective_subcellVertex a).eq_iff
  simp only [show ((subcellEdgeEmbedding a) e).1 = subcellVertex a e.1 from rfl,
    show ((subcellEdgeEmbedding a) e).2 = subcellVertex a e.2 from rfl]
  by_cases h₁ : e.1 = b <;> by_cases h₂ : e.2 = b <;> simp [h, h₁, h₂]

theorem vertexCharge_subcellCurrent_of_not_mem_range {k m : ℕ} (a : Vertex k)
    (J : Vertex m × Vertex m → ℝ) {b : Vertex (k + m)}
    (hb : b ∉ range (subcellVertex (m := m) a)) : vertexCharge (subcellCurrent a J) b = 0 := by
  classical
  rw [subcellCurrent, vertexCharge_currentOnEdges _ _ _ (fun _ h ↦ subcellEdgeEmbedding_mem_edges a h)]
  apply Finset.sum_eq_zero
  intro e _
  have h (c : Vertex m) : subcellVertex a c ≠ b := fun he ↦ hb ⟨c, he⟩
  change ((if subcellVertex a e.2 = b then J e else 0) -
    (if subcellVertex a e.1 = b then J e else 0)) = 0
  simp only [ite_eq_right (h e.2), ite_eq_right (h e.1), sub_zero]

theorem current_cost_subcellCurrent {k m : ℕ} (a : Vertex k) (J : Vertex m × Vertex m → ℝ)
    {q : ℝ} (hq : 0 < q) :
    (∑ e ∈ edges (k + m), |subcellCurrent a J e| ^ q) = ∑ e ∈ edges m, |J e| ^ q :=
  current_cost_currentOnEdges (edges m) (subcellEdgeEmbedding a) J
    (fun _ h ↦ subcellEdgeEmbedding_mem_edges a h) (subcellEdgeEmbedding a).injective.injOn hq

theorem mem_range_subcellEdgeEmbedding_of_subcellCurrent_ne_zero {k m : ℕ} (a : Vertex k)
    (J : Vertex m × Vertex m → ℝ) {e : Vertex (k + m) × Vertex (k + m)}
    (he : subcellCurrent a J e ≠ 0) : e ∈ range (subcellEdgeEmbedding (m := m) a) := by
  classical
  by_contra hn
  apply he
  unfold subcellCurrent currentOnEdges
  exact Finset.sum_eq_zero fun f _ ↦ ite_eq_right fun h ↦ hn ⟨f, h.symm⟩

theorem subcellCurrents_disjoint_support {k m : ℕ} {a b : Vertex k} (hab : a ≠ b)
    (J K : Vertex m × Vertex m → ℝ) (e : Vertex (k + m) × Vertex (k + m)) :
    subcellCurrent a J e = 0 ∨ subcellCurrent b K e = 0 := by
  by_contra! h
  obtain ⟨u, hu⟩ := mem_range_subcellEdgeEmbedding_of_subcellCurrent_ne_zero a J h.1
  obtain ⟨v, hv⟩ := mem_range_subcellEdgeEmbedding_of_subcellCurrent_ne_zero b K h.2
  exact Set.disjoint_left.mp (subcellVertex_ranges_disjoint (m := m) hab)
    ⟨u.1, congrArg Prod.fst hu⟩ ⟨v.1, congrArg Prod.fst hv⟩

end AttainmentCarpet
