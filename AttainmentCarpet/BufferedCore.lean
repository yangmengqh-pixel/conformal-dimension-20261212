module

public import AttainmentCarpet.CornerRouting
public import AttainmentCarpet.SidePorts

/-!
# Side paths in the fine cells of a touching neighborhood

A corner contact between two chosen neighbors can be replaced by two
side steps. Adjacent coarse cells have a fine seam edge, and every
individual cell has a connected model graph.
-/

public section

open Function Relation Set SimpleGraph

namespace AttainmentCarpet

/-- Side connectivity with both endpoints of each step in the same set. -/
@[expose] def sideConnectedOn {n : ℕ} (P : Vertex n → Prop) : Prop :=
  ∀ a b, P a → P b →
    ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ P u ∧ P v) a b

/-- The coarse square itself and all retained squares touching it. -/
@[expose] def TouchingNeighborhood {n : ℕ} (a : Vertex n) (b : Vertex n) : Prop :=
  b = a ∨ (contactGraph n).Adj a b

private theorem restrict_side_path_symm {n : ℕ} {P : Vertex n → Prop} {a b : Vertex n}
    (h : ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ P u ∧ P v) a b) :
    ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ P u ∧ P v) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.head ⟨hstep.1.symm, hstep.2.2, hstep.2.1⟩

private theorem side_path_from_touchingNeighborhood_center {n : ℕ} {a b : Vertex n}
    (hb : TouchingNeighborhood a b) :
    ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧
      TouchingNeighborhood a u ∧ TouchingNeighborhood a v) a b := by
  rcases hb with rfl | hb
  · exact .refl
  · have ha : TouchingNeighborhood a a := Or.inl rfl
    rcases sideRoute_of_contact hb with he | ⟨c, hac, hcb⟩
    · exact .single ⟨he, ha, Or.inr hb⟩
    · have hca : TouchingNeighborhood a c := Or.inr (sideGraph_le_contactGraph n hac)
      exact (ReflTransGen.single ⟨hac, ha, hca⟩).tail ⟨hcb, hca, Or.inr hb⟩

theorem sideConnected_touchingNeighborhood {n : ℕ} (a : Vertex n) :
    sideConnectedOn (TouchingNeighborhood a) := by
  intro b c hb hc
  exact (restrict_side_path_symm (side_path_from_touchingNeighborhood_center hb)).trans
    (side_path_from_touchingNeighborhood_center hc)

theorem sideConnected_union_touchingNeighborhoods {n : ℕ} {a b : Vertex n}
    (hab : TouchingNeighborhood a b) :
    sideConnectedOn (fun c ↦ TouchingNeighborhood a c ∨ TouchingNeighborhood b c) := by
  let P (c : Vertex n) := TouchingNeighborhood a c ∨ TouchingNeighborhood b c
  let R (u v : Vertex n) := (sideGraph n).Adj u v ∧ P u ∧ P v
  have h₀ {c : Vertex n} (hc : TouchingNeighborhood a c) : ReflTransGen R a c :=
    ReflTransGen.mono (fun _ _ h ↦ ⟨h.1, Or.inl h.2.1, Or.inl h.2.2⟩) _ _
      (side_path_from_touchingNeighborhood_center hc)
  have h₁ {c : Vertex n} (hc : TouchingNeighborhood b c) : ReflTransGen R b c :=
    ReflTransGen.mono (fun _ _ h ↦ ⟨h.1, Or.inr h.2.1, Or.inr h.2.2⟩) _ _
      (side_path_from_touchingNeighborhood_center hc)
  have hpath (c : Vertex n) (hc : P c) : ReflTransGen R a c :=
    hc.elim h₀ (fun h ↦ (h₀ hab).trans (h₁ h))
  intro c d hc hd
  exact (restrict_side_path_symm (hpath c hc)).trans (hpath d hd)

/-- A fine vertex whose coarse block belongs to the given collection. -/
@[expose] def InFineBlocks {k m : ℕ} (P : Vertex k → Prop) (x : Vertex (k + m)) : Prop :=
  ∃ (a : Vertex k) (b : Vertex m), P a ∧ subcellVertex a b = x

theorem exists_subcell_edge_of_adjacent_blocks {k : ℕ} (m : ℕ) {a b : Vertex k}
    (hab : (sideGraph k).Adj a b) :
    ∃ c d : Vertex m, (sideGraph (k + m)).Adj (subcellVertex a c) (subcellVertex b d) := by
  let i : Fin (3 ^ m) := ⟨0, grid_width_pos m⟩
  have hf {a b : Vertex k} (h : IsSideEdge a b) :
      ∃ c d : Vertex m, (sideGraph (k + m)).Adj (subcellVertex a c) (subcellVertex b d) := by
    rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · exact ⟨SquareSide.right.portVertex m i, SquareSide.left.portVertex m i,
        Or.inl (right_left_subcells_share_edge hx hy i)⟩
    · exact ⟨SquareSide.top.portVertex m i, SquareSide.bottom.portVertex m i,
        Or.inl (top_bottom_subcells_share_edge hy hx i)⟩
  rcases hab with he | he
  · exact hf he
  · obtain ⟨d, c, hc⟩ := hf he
    exact ⟨c, d, hc.symm⟩

theorem sideConnected_fineBlocks {k m : ℕ} {P : Vertex k → Prop}
    (hP : sideConnectedOn P) : sideConnectedOn (InFineBlocks (m := m) P) := by
  let R (x y : Vertex (k + m)) := (sideGraph (k + m)).Adj x y ∧
    InFineBlocks (m := m) P x ∧ InFineBlocks (m := m) P y
  have hinside {a : Vertex k} (ha : P a) (c d : Vertex m) :
      ReflTransGen R (subcellVertex a c) (subcellVertex a d) := by
    have h := (reachable_iff_reflTransGen c d).mp ((sideGraph_connected m).preconnected c d)
    apply h.lift (subcellVertex a)
    intro u v huv
    have hside : (sideGraph (k + m)).Adj (subcellVertex a u) (subcellVertex a v) :=
      huv.elim (fun h ↦ Or.inl ((isSideEdge_subcellVertex_iff a u v).mpr h))
        (fun h ↦ Or.inr ((isSideEdge_subcellVertex_iff a v u).mpr h))
    exact ⟨hside, ⟨a, u, ha, rfl⟩, ⟨a, v, ha, rfl⟩⟩
  let z := cornerVertex m
  let F (a : Vertex k) := subcellVertex a z
  have hstep {a b : Vertex k} (ha : P a) (hb : P b) (he : (sideGraph k).Adj a b) :
      ReflTransGen R (F a) (F b) := by
    obtain ⟨c, d, hside⟩ := exists_subcell_edge_of_adjacent_blocks m he
    exact ((hinside ha z c).tail ⟨hside, ⟨a, c, ha, rfl⟩, ⟨b, d, hb, rfl⟩⟩).trans
      (hinside hb d z)
  rintro a b ⟨a₀, a₁, ha, rfl⟩ ⟨b₀, b₁, hb, rfl⟩
  have h := (hP a₀ b₀ ha hb).lift' F (fun _ _ h ↦ hstep h.2.1 h.2.2 h.1)
  exact (hinside ha a₁ z).trans (h.trans (hinside hb z b₁))

end AttainmentCarpet
