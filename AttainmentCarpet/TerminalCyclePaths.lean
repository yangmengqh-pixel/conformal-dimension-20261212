module

public import AttainmentCarpet.TerminalCycles
import Mathlib.Tactic.Linarith

/-!
# Read the original path of a cycle through the auxiliary pole

Start the cycle at the pole. Simplicity keeps all the intervening
vertices away from the pole, so the intervening darts are original
edges with no repetition.
-/

public section

open Function Set

namespace AttainmentCarpet.FaceGraph

variable {E V : Type*} (D : FaceGraph E V) [Fintype V]

private theorem sink_edge_of_pole_head {A : D.terminalAugmentedGraph.CycleOnEdges}
    (hμ : ∀ v, 0 ≤ A.current (Sum.inr (Sum.inl v)))
    (hν : ∀ v, 0 ≤ A.current (Sum.inr (Sum.inr v)))
    {i : Fin A.length} (hi : A.vertex (i.val + 1) = none) :
    ∃ v, A.edge i = Sum.inr (Sum.inr v) ∧ A.sign i = 1 ∧ A.vertex i = some v := by
  rcases A.orientation i with ⟨hs, ht, hh⟩ | ⟨hs, _, hh⟩
  · rw [hi] at hh
    rcases he : A.edge i with e | (v | v)
    · rw [he] at hh
      contradiction
    · rw [he] at hh
      contradiction
    · rw [he] at ht
      exact ⟨v, rfl, hs, ht.symm⟩
  · rw [hi] at hh
    rcases he : A.edge i with e | (v | v)
    · rw [he] at hh
      contradiction
    · have h := hμ v
      rw [← he, A.current_on_edge, hs] at h
      linarith
    · have h := hν v
      rw [← he, A.current_on_edge, hs] at h
      linarith

private theorem original_edge_of_some_vertices {A : D.terminalAugmentedGraph.CycleOnEdges}
    {i : Fin A.length} {a b : V} (ha : A.vertex i = some a) (hb : A.vertex (i.val + 1) = some b) :
    ∃ e ∈ D.edges, A.edge i = Sum.inl e ∧
      ((A.sign i = 1 ∧ D.right e = a ∧ D.left e = b) ∨
        (A.sign i = -1 ∧ D.left e = a ∧ D.right e = b)) := by
  have hm := A.edge_mem i
  rcases he : A.edge i with e | (v | v)
  · rw [he] at hm
    have hmem : e ∈ D.edges := by simpa [terminalAugmentedGraph] using hm
    refine ⟨e, hmem, rfl, ?_⟩
    rcases A.orientation i with ⟨hs, ht, hh⟩ | ⟨hs, ht, hh⟩ <;>
      rw [he, ha] at ht <;> rw [he, hb] at hh
    · exact Or.inl ⟨hs, Option.some.inj ht, Option.some.inj hh⟩
    · exact Or.inr ⟨hs, Option.some.inj ht, Option.some.inj hh⟩
  · rcases A.orientation i with ⟨_, ht, _⟩ | ⟨_, _, hh⟩
    · rw [he, ha] at ht
      contradiction
    · rw [he, hb] at hh
      contradiction
  · rcases A.orientation i with ⟨_, _, hh⟩ | ⟨_, ht, _⟩
    · rw [he, hb] at hh
      contradiction
    · rw [he, ha] at ht
      contradiction

/-- The original edges traversed by an augmented cycle through the pole. -/
structure CycleTerminalPath (A : D.terminalAugmentedGraph.CycleOnEdges) where
  length : ℕ
  vertex : ℕ → V
  edge : Fin length ↪ E
  edge_mem : ∀ i, edge i ∈ D.edges
  orientation : ∀ i, (D.right (edge i) = vertex i ∧ D.left (edge i) = vertex (i.val + 1)) ∨
    (D.left (edge i) = vertex i ∧ D.right (edge i) = vertex (i.val + 1))
  edge_current : ∀ i, |A.current (Sum.inl (edge i))| = 1
  source_current : A.current (Sum.inr (Sum.inl (vertex 0))) = 1
  sink_current : A.current (Sum.inr (Sum.inr (vertex length))) = 1

theorem exists_cycleTerminalPath {A : D.terminalAugmentedGraph.CycleOnEdges}
    (hμ : ∀ v, 0 ≤ A.current (Sum.inr (Sum.inl v)))
    (hν : ∀ v, 0 ≤ A.current (Sum.inr (Sum.inr v)))
    {i : Fin A.length} (hi : A.vertex i = none) :
    Nonempty (D.CycleTerminalPath A) := by
  classical
  let B := A.rotate i
  have hB : B.current = A.current := A.rotate_current i
  have hb₀ : B.vertex 0 = none := (A.rotate_vertex_zero i).trans hi
  let j₀ : Fin B.length := ⟨0, B.length_pos⟩
  have hμB (v : V) : 0 ≤ B.current (Sum.inr (Sum.inl v)) := hB.symm ▸ hμ v
  have hνB (v : V) : 0 ≤ B.current (Sum.inr (Sum.inr v)) := hB.symm ▸ hν v
  obtain ⟨a, ha, hsa⟩ := B.source_edge_of_pole D hμB hνB (i := j₀) hb₀
  have hav : B.vertex 1 = some a := by
    rcases B.orientation j₀ with ⟨_, _, hh⟩ | ⟨h, _, _⟩
    · rw [ha] at hh
      exact hh.symm
    · rw [hsa] at h
      linarith
  have hlen : 2 ≤ B.length := by
    by_contra! h
    have he : B.length = 1 := by have hp := B.length_pos; omega
    have hc := B.close
    rw [he, hav, hb₀] at hc
    contradiction
  let m := B.length - 2
  have hm : m + 2 = B.length := Nat.sub_add_cancel hlen
  let j₁ : Fin B.length := ⟨m + 1, by omega⟩
  have hlast : B.vertex (j₁.val + 1) = none := by
    change B.vertex (m + 2) = none
    rw [hm, B.close, hb₀]
  obtain ⟨b, hb, hsb, hbv⟩ := D.sink_edge_of_pole_head hμB hνB hlast
  have he (k : ℕ) (hk : k ≤ m) : ∃ v, B.vertex (k + 1) = some v := by
    cases h : B.vertex (k + 1) with
    | none =>
      have hlt : k + 1 < B.length := by omega
      have hz := B.distinct hlt B.length_pos (h.trans hb₀.symm)
      omega
    | some v => exact ⟨v, rfl⟩
  let v (k : ℕ) : V := if h : k ≤ m then (he k h).choose else a
  have hv (k : ℕ) (hk : k ≤ m) : B.vertex (k + 1) = some (v k) := by
    dsimp only [v]
    rw [dite_eq_left hk]
    exact (he k hk).choose_spec
  let j (k : Fin m) : Fin B.length := ⟨k.val + 1, by have h := k.isLt; omega⟩
  have hstep (k : Fin m) := D.original_edge_of_some_vertices
    (i := j k) (hv k k.isLt.le) (hv (k.val + 1) k.isLt)
  choose e hmemb heq hd using hstep
  have hinj : Injective e := by
    intro k l he
    apply Fin.ext
    have h := B.edge.injective ((heq k).trans ((congrArg Sum.inl he).trans (heq l).symm))
    exact Nat.add_right_cancel (congrArg Fin.val h)
  have hfirst : v 0 = a := Option.some.inj ((hv 0 (Nat.zero_le _)).symm.trans hav)
  have hend : v m = b := Option.some.inj ((hv m le_rfl).symm.trans hbv)
  refine ⟨⟨m, v, ⟨e, hinj⟩, hmemb, ?_, ?_, ?_, ?_⟩⟩
  · intro k
    exact (hd k).elim (fun h ↦ Or.inl h.2) (fun h ↦ Or.inr h.2)
  · intro k
    change |A.current (Sum.inl (e k))| = 1
    rw [← hB, ← heq k, B.current_on_edge]
    rcases hd k with ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> simp only [h, abs_neg, abs_one]
  · rw [hfirst, ← hB, ← ha, B.current_on_edge, hsa]
  · rw [hend, ← hB, ← hb, B.current_on_edge, hsb]

end AttainmentCarpet.FaceGraph
