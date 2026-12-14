module

public import AttainmentCarpet.LatticeBlocks
public import AttainmentCarpet.PartialAnnulusGrid

/-!
# Lattice coordinates for all blocks in the enclosing ring

The shifted order starts at the first retained block. The lattice
coordinates also describe the missing blocks and the outward step at
either terminal port.
-/

public section

open Function Set

namespace AttainmentCarpet

@[expose] def annulusBlockPosition (x y : ℕ) (i : Fin 68) : ℕ × ℕ :=
  (x + (annulusOffset i).1, y + (annulusOffset i).2)

theorem annulusBlockPosition_injective (x y : ℕ) : Injective (annulusBlockPosition x y) := by
  intro i j h
  exact annulusOffset_injective (Prod.ext (Nat.add_left_cancel (congrArg Prod.fst h))
    (Nat.add_left_cancel (congrArg Prod.snd h)))

theorem annulusBlockPosition_neighbors_iff (x y : ℕ) (i j : Fin 68) :
    OffsetNeighbors (annulusBlockPosition x y i) (annulusBlockPosition x y j) ↔
      OffsetNeighbors (annulusOffset i) (annulusOffset j) := by
  simp only [OffsetNeighbors, annulusBlockPosition, Nat.add_assoc, Nat.add_left_cancel_iff]

theorem annulusBlockPosition_step (x y : ℕ) (i : Fin 68) :
    OffsetNeighbors (annulusBlockPosition x y i) (annulusBlockPosition x y (annulusNext i)) := by
  apply (annulusBlockPosition_neighbors_iff x y i _).mpr
  rcases annulus_port_step i with ⟨_, _, h₁, h₂⟩ | ⟨_, _, h₁, h₂⟩ |
    ⟨_, _, h₁, h₂⟩ | ⟨_, _, h₁, h₂⟩
  · exact Or.inl ⟨h₁, h₂⟩
  · exact Or.inr (Or.inl ⟨h₁, h₂⟩)
  · exact Or.inr (Or.inr (Or.inl ⟨h₁, h₂⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h₁, h₂⟩))

theorem lifted_retainedAnnulusBlock_latticeBlock {k m x y : ℕ}
    (hx₀ : 0 < x) (hx : x < 3 ^ k) (hy₀ : 0 < y) (hy : y < 3 ^ k)
    (i : Fin 68) (hi : IsRetained (quadrantGrid x y hx₀ hx hy₀ hy (annulusQuadrant i)))
    {u : Vertex ((k + 2) + m)}
    (hu : u ∈ range (subcellVertex (m := m) (retainedAnnulusBlock hx₀ hx hy₀ hy i hi))) :
    LatticeBlock (3 ^ m) (annulusBlockPosition (9 * (x - 1)) (9 * (y - 1)) i) (gridPosition u) := by
  obtain ⟨d, rfl⟩ := hu
  constructor
  · change gridIndex (subcellVertex _ d) 0 / 3 ^ m = _
    rw [gridIndex_subcellVertex_div, retainedAnnulusBlock_index_zero]
    rfl
  · change gridIndex (subcellVertex _ d) 1 / 3 ^ m = _
    rw [gridIndex_subcellVertex_div, retainedAnnulusBlock_index_one]
    rfl

/-- Position in a fine block of a retained model vertex, for any coarse indices. -/
@[expose] def latticeBlockVertex {m : ℕ} (a : ℕ × ℕ) (u : Vertex m) : ℕ × ℕ :=
  (3 ^ m * a.1 + gridIndex u 0, 3 ^ m * a.2 + gridIndex u 1)

theorem latticeBlock_latticeBlockVertex {m : ℕ} (a : ℕ × ℕ) (u : Vertex m) :
    LatticeBlock (3 ^ m) a (latticeBlockVertex a u) := by
  apply (latticeBlock_iff_bounds (grid_width_pos m) _ _).mpr
  have hx : gridIndex u 0 < 3 ^ m := u.val.1.isLt
  have hy : gridIndex u 1 < 3 ^ m := u.val.2.isLt
  exact ⟨by dsimp [latticeBlockVertex]; omega, by dsimp [latticeBlockVertex]; omega,
    by dsimp [latticeBlockVertex]; omega, by dsimp [latticeBlockVertex]; omega⟩

theorem gridPosition_lifted_retainedAnnulusBlock {k m x y : ℕ}
    (hx₀ : 0 < x) (hx : x < 3 ^ k) (hy₀ : 0 < y) (hy : y < 3 ^ k)
    (i : Fin 68) (hi : IsRetained (quadrantGrid x y hx₀ hx hy₀ hy (annulusQuadrant i))) (u : Vertex m) :
    gridPosition (subcellVertex (retainedAnnulusBlock hx₀ hx hy₀ hy i hi) u) =
      latticeBlockVertex (annulusBlockPosition (9 * (x - 1)) (9 * (y - 1)) i) u := by
  apply Prod.ext
  · change gridIndex (subcellVertex _ u) 0 = _
    rw [gridIndex_subcellVertex, retainedAnnulusBlock_index_zero]
    rfl
  · change gridIndex (subcellVertex _ u) 1 = _
    rw [gridIndex_subcellVertex, retainedAnnulusBlock_index_one]
    rfl

private theorem latticeBlock_outward_east {m : ℕ} {a b : ℕ × ℕ}
    (_hx : b.1 = a.1 + 1) (hy : b.2 = a.2) {u : ℕ × ℕ}
    (hu : LatticeBlock m a u) (hs : u.1 + 1 = m * b.1) (hm : 0 < m) :
    ∃ v, LatticeBlock m b v ∧ OffsetNeighbors u v := by
  obtain ⟨_, _, h₁, h₂⟩ := (latticeBlock_iff_bounds hm a u).mp hu
  refine ⟨(u.1 + 1, u.2), (latticeBlock_iff_bounds hm _ _).mpr ?_, Or.inl ⟨rfl, rfl⟩⟩
  exact ⟨hs.ge, by change u.1 + 1 < _; omega, by rw [hy]; exact h₁, by rw [hy]; exact h₂⟩

private theorem latticeBlock_outward_north {m : ℕ} {a b : ℕ × ℕ}
    (_hy : b.2 = a.2 + 1) (hx : b.1 = a.1) {u : ℕ × ℕ}
    (hu : LatticeBlock m a u) (hs : u.2 + 1 = m * b.2) (hm : 0 < m) :
    ∃ v, LatticeBlock m b v ∧ OffsetNeighbors u v := by
  obtain ⟨h₁, h₂, _, _⟩ := (latticeBlock_iff_bounds hm a u).mp hu
  refine ⟨(u.1, u.2 + 1), (latticeBlock_iff_bounds hm _ _).mpr ?_, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
  exact ⟨by rw [hx]; exact h₁, by rw [hx]; exact h₂, hs.ge, by change u.2 + 1 < _; omega⟩

private theorem latticeBlock_outward_west {m : ℕ} {a b : ℕ × ℕ}
    (hx : a.1 = b.1 + 1) (hy : a.2 = b.2) {u : ℕ × ℕ}
    (hu : LatticeBlock m a u) (hs : u.1 = m * a.1) (hm : 0 < m) :
    ∃ v, LatticeBlock m b v ∧ OffsetNeighbors u v := by
  obtain ⟨_, _, h₁, h₂⟩ := (latticeBlock_iff_bounds hm a u).mp hu
  rw [hx, Nat.mul_succ] at hs
  refine ⟨(u.1 - 1, u.2), (latticeBlock_iff_bounds hm _ _).mpr ?_,
    Or.inr (Or.inr (Or.inl ⟨by dsimp; omega, rfl⟩))⟩
  exact ⟨by change _ ≤ u.1 - 1; omega, by change u.1 - 1 < _; omega,
    by rw [← hy]; exact h₁, by rw [← hy]; exact h₂⟩

private theorem latticeBlock_outward_south {m : ℕ} {a b : ℕ × ℕ}
    (hy : a.2 = b.2 + 1) (hx : a.1 = b.1) {u : ℕ × ℕ}
    (hu : LatticeBlock m a u) (hs : u.2 = m * a.2) (hm : 0 < m) :
    ∃ v, LatticeBlock m b v ∧ OffsetNeighbors u v := by
  obtain ⟨h₁, h₂, _, _⟩ := (latticeBlock_iff_bounds hm a u).mp hu
  rw [hy, Nat.mul_succ] at hs
  refine ⟨(u.1, u.2 - 1), (latticeBlock_iff_bounds hm _ _).mpr ?_,
    Or.inr (Or.inr (Or.inr ⟨by dsimp; omega, rfl⟩))⟩
  exact ⟨by rw [← hx]; exact h₁, by rw [← hx]; exact h₂,
    by change _ ≤ u.2 - 1; omega, by change u.2 - 1 < _; omega⟩

theorem exists_lattice_neighbor_at_annulusExit {m : ℕ} (x y : ℕ) (i : Fin 68) {u : Vertex m}
    (hu : (annulusExit i).Contains u) :
    ∃ v, LatticeBlock (3 ^ m) (annulusBlockPosition x y (annulusNext i)) v ∧
      OffsetNeighbors (latticeBlockVertex (annulusBlockPosition x y i) u) v := by
  let a := annulusBlockPosition x y i
  let b := annulusBlockPosition x y (annulusNext i)
  let z := latticeBlockVertex a u
  have hz := latticeBlock_latticeBlockVertex a u
  have hm := grid_width_pos m
  rcases annulus_port_step i with ⟨hs, _, h₁, h₂⟩ | ⟨hs, _, h₁, h₂⟩ |
    ⟨hs, _, h₁, h₂⟩ | ⟨hs, _, h₁, h₂⟩
  · rw [hs, SquareSide.contains_right_iff] at hu
    have e₁ : b.1 = a.1 + 1 := by simp [a, b, annulusBlockPosition, h₁, Nat.add_assoc]
    have e₂ : b.2 = a.2 := by simp [a, b, annulusBlockPosition, h₂]
    apply latticeBlock_outward_east e₁ e₂ hz _ hm
    change 3 ^ m * a.1 + u.val.1.val + 1 = 3 ^ m * b.1
    rw [e₁, Nat.mul_succ, Nat.add_assoc, hu]
  · rw [hs, SquareSide.contains_top_iff] at hu
    have e₁ : b.2 = a.2 + 1 := by simp [a, b, annulusBlockPosition, h₁, Nat.add_assoc]
    have e₂ : b.1 = a.1 := by simp [a, b, annulusBlockPosition, h₂]
    apply latticeBlock_outward_north e₁ e₂ hz _ hm
    change 3 ^ m * a.2 + u.val.2.val + 1 = 3 ^ m * b.2
    rw [e₁, Nat.mul_succ, Nat.add_assoc, hu]
  · rw [hs, SquareSide.contains_left_iff] at hu
    have e₁ : a.1 = b.1 + 1 := by simp [a, b, annulusBlockPosition, h₁, Nat.add_assoc]
    have e₂ : a.2 = b.2 := by simp [a, b, annulusBlockPosition, h₂]
    apply latticeBlock_outward_west e₁ e₂ hz _ hm
    change 3 ^ m * a.1 + u.val.1.val = 3 ^ m * a.1
    rw [hu, Nat.add_zero]
  · rw [hs, SquareSide.contains_bottom_iff] at hu
    have e₁ : a.2 = b.2 + 1 := by simp [a, b, annulusBlockPosition, h₁, Nat.add_assoc]
    have e₂ : a.1 = b.1 := by simp [a, b, annulusBlockPosition, h₂]
    apply latticeBlock_outward_south e₁ e₂ hz _ hm
    change 3 ^ m * a.2 + u.val.2.val = 3 ^ m * a.2
    rw [hu, Nat.add_zero]

theorem exists_lattice_neighbor_at_annulusEntry {m : ℕ} (x y : ℕ) (i : Fin 68) {u : Vertex m}
    (hu : (annulusEntry (annulusNext i)).Contains u) :
    ∃ v, LatticeBlock (3 ^ m) (annulusBlockPosition x y i) v ∧
      OffsetNeighbors v (latticeBlockVertex (annulusBlockPosition x y (annulusNext i)) u) := by
  let a := annulusBlockPosition x y i
  let b := annulusBlockPosition x y (annulusNext i)
  let z := latticeBlockVertex b u
  have hz := latticeBlock_latticeBlockVertex b u
  have hm := grid_width_pos m
  have flip {c : ℕ × ℕ}
      (h : ∃ v, LatticeBlock (3 ^ m) c v ∧ OffsetNeighbors z v) :
      ∃ v, LatticeBlock (3 ^ m) c v ∧ OffsetNeighbors v z := by
    obtain ⟨v, hv, h⟩ := h
    exact ⟨v, hv, h.symm⟩
  apply flip
  rcases annulus_port_step i with ⟨_, hs, h₁, h₂⟩ | ⟨_, hs, h₁, h₂⟩ |
    ⟨_, hs, h₁, h₂⟩ | ⟨_, hs, h₁, h₂⟩
  · rw [hs, SquareSide.contains_left_iff] at hu
    have e₁ : b.1 = a.1 + 1 := by simp [a, b, annulusBlockPosition, h₁, Nat.add_assoc]
    have e₂ : b.2 = a.2 := by simp [a, b, annulusBlockPosition, h₂]
    apply latticeBlock_outward_west e₁ e₂ hz _ hm
    change 3 ^ m * b.1 + u.val.1.val = 3 ^ m * b.1
    rw [hu, Nat.add_zero]
  · rw [hs, SquareSide.contains_bottom_iff] at hu
    have e₁ : b.2 = a.2 + 1 := by simp [a, b, annulusBlockPosition, h₁, Nat.add_assoc]
    have e₂ : b.1 = a.1 := by simp [a, b, annulusBlockPosition, h₂]
    apply latticeBlock_outward_south e₁ e₂ hz _ hm
    change 3 ^ m * b.2 + u.val.2.val = 3 ^ m * b.2
    rw [hu, Nat.add_zero]
  · rw [hs, SquareSide.contains_right_iff] at hu
    have e₁ : a.1 = b.1 + 1 := by simp [a, b, annulusBlockPosition, h₁, Nat.add_assoc]
    have e₂ : a.2 = b.2 := by simp [a, b, annulusBlockPosition, h₂]
    apply latticeBlock_outward_east e₁ e₂ hz _ hm
    change 3 ^ m * b.1 + u.val.1.val + 1 = 3 ^ m * a.1
    rw [e₁, Nat.mul_succ, Nat.add_assoc, hu]
  · rw [hs, SquareSide.contains_top_iff] at hu
    have e₁ : a.2 = b.2 + 1 := by simp [a, b, annulusBlockPosition, h₁, Nat.add_assoc]
    have e₂ : a.1 = b.1 := by simp [a, b, annulusBlockPosition, h₂]
    apply latticeBlock_outward_north e₁ e₂ hz _ hm
    change 3 ^ m * b.2 + u.val.2.val + 1 = 3 ^ m * a.2
    rw [e₁, Nat.mul_succ, Nat.add_assoc, hu]

end AttainmentCarpet
