module

public import AttainmentCarpet.NormalizedWindows

/-!
# Changing the parenthesization of nested grid depths

Nested restrictions have the same indices and midpoints regardless of
where the fine address is split.
-/

public section

open Function Set MeasureTheory
open scoped ENNReal

namespace AttainmentCarpet

/-- Identify two grids whose depths have been proved equal. -/
@[expose] def vertexDepthEquiv {n m : ℕ} (h : n = m) : Vertex n ≃ Vertex m :=
  Equiv.cast (congrArg Vertex h)

/-- The same depth identification on ordered pairs of vertices. -/
@[expose] def edgeDepthEmbedding {n m : ℕ} (h : n = m) :
    (Vertex n × Vertex n) ↪ (Vertex m × Vertex m) :=
  ((vertexDepthEquiv h).prodCongr (vertexDepthEquiv h)).toEmbedding

theorem gridIndex_vertexDepthEquiv {n m : ℕ} (h : n = m) (a : Vertex n) (j : Fin 2) :
    gridIndex (vertexDepthEquiv h a) j = gridIndex a j := by
  subst m
  rfl

theorem mem_edges_edgeDepthEmbedding {n m : ℕ} (h : n = m) (e : Vertex n × Vertex n) :
    edgeDepthEmbedding h e ∈ edges m ↔ e ∈ edges n := by
  subst m
  rfl

theorem edgeMidpoint_edgeDepthEmbedding {n m : ℕ} (h : n = m) (e : ↥(edges n)) :
    edgeMidpointInCarpet ⟨edgeDepthEmbedding h e.val, (mem_edges_edgeDepthEmbedding h _).mpr e.property⟩ =
      edgeMidpointInCarpet e := by
  subst m
  rfl

theorem edgeEnergyOn_map_edgeDepthEmbedding {n m : ℕ} (h : n = m) (p : ℝ)
    (H : Vertex m → ℝ) (t : Finset (Vertex n × Vertex n)) :
    edgeEnergyOn p H (t.map (edgeDepthEmbedding h)) =
      edgeEnergyOn p (H ∘ vertexDepthEquiv h) t := by
  subst m
  unfold edgeEnergyOn
  rw [Finset.sum_map]
  rfl

theorem vertexDepthEquiv_subcellVertex_assoc {k n m : ℕ} (A : Vertex k) (a : Vertex n) (b : Vertex m) :
    vertexDepthEquiv (Nat.add_assoc k n m) (subcellVertex (subcellVertex A a) b) =
      subcellVertex A (subcellVertex a b) := by
  apply gridPosition_injective _
  apply Prod.ext
  · change gridIndex (vertexDepthEquiv _ (subcellVertex (subcellVertex A a) b)) 0 =
      gridIndex (subcellVertex A (subcellVertex a b)) 0
    rw [gridIndex_vertexDepthEquiv, gridIndex_subcellVertex, gridIndex_subcellVertex,
      gridIndex_subcellVertex, gridIndex_subcellVertex, pow_add]
    ring
  · change gridIndex (vertexDepthEquiv _ (subcellVertex (subcellVertex A a) b)) 1 =
      gridIndex (subcellVertex A (subcellVertex a b)) 1
    rw [gridIndex_vertexDepthEquiv, gridIndex_subcellVertex, gridIndex_subcellVertex,
      gridIndex_subcellVertex, gridIndex_subcellVertex, pow_add]
    ring

theorem touchingNeighborhood_of_gridIndicesClose {n : ℕ} {a b : Vertex n}
    (h : ∀ j, gridIndex a j ≤ gridIndex b j + 1 ∧ gridIndex b j ≤ gridIndex a j + 1) :
    TouchingNeighborhood a b := by
  by_cases hab : a = b
  · exact Or.inl hab.symm
  · have hm := (gridSquare_inter_nonempty_iff a b).mpr h
    rw [← gridCell_inter_eq_gridSquare_inter hab] at hm
    exact Or.inr ⟨hab, hm⟩

theorem TouchingNeighborhood.subcellVertex {k n : ℕ} (A : Vertex k) {a b : Vertex n}
    (hab : TouchingNeighborhood a b) :
    TouchingNeighborhood (subcellVertex A a) (subcellVertex A b) := by
  apply touchingNeighborhood_of_gridIndicesClose
  intro j
  have h := gridIndices_close_of_touchingNeighborhood hab j
  rw [gridIndex_subcellVertex, gridIndex_subcellVertex]
  omega

theorem buffer_subcellVertex_of_model_buffer {k n : ℕ} (A : Vertex k) (a : Vertex n)
    (ha : ∀ j, 25 ≤ gridIndex a j ∧ gridIndex a j + 25 < 3 ^ n) :
    ∀ j, 25 ≤ gridIndex (subcellVertex A a) j ∧ gridIndex (subcellVertex A a) j + 25 < 3 ^ (k + n) := by
  intro j
  have hA : gridIndex A j + 1 ≤ 3 ^ k := by
    fin_cases j
    · exact A.val.1.isLt
    · exact A.val.2.isLt
  have hbound := Nat.mul_le_mul_left (3 ^ n) hA
  rw [Nat.mul_succ] at hbound
  rw [gridIndex_subcellVertex, pow_add, mul_comm (3 ^ k)]
  exact ⟨(ha j).1.trans (Nat.le_add_left _ _),
    (by have h := (ha j).2; omega : 3 ^ n * gridIndex A j + gridIndex a j + 25 <
      3 ^ n * gridIndex A j + 3 ^ n).trans_le hbound⟩

end AttainmentCarpet
