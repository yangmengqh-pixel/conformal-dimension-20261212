module

public import AttainmentCarpet.SideFlows
public import AttainmentCarpet.SubcellEmbedding

/-!
# Corresponding ports on neighboring blocks

The order on a side is the increasing free coordinate. All four side
laws agree at the same index, and corresponding fine vertices on an
interface are joined by a side edge.
-/

public section

open Function Set
open scoped BigOperators

namespace AttainmentCarpet

/-- The retained vertex in the left column at a given height index. -/
@[expose] def leftPortVertex (n : ℕ) (i : Fin (3 ^ n)) : Vertex n :=
  ⟨(⟨0, grid_width_pos n⟩, i), fun _ h ↦ by
    simpa only [Nat.zero_div, Nat.zero_mod, Nat.zero_ne_one] using h.1⟩

/-- A side vertex at its increasing tangential index. -/
@[expose] def SquareSide.portVertex (n : ℕ) : SquareSide → Fin (3 ^ n) → Vertex n
  | .left => leftPortVertex n
  | .right => horizontalMirror ∘ leftPortVertex n
  | .bottom => diagonalReflection ∘ leftPortVertex n
  | .top => diagonalReflection ∘ horizontalMirror ∘ leftPortVertex n

theorem SquareSide.toLeft_portVertex (n : ℕ) (s : SquareSide) (i : Fin (3 ^ n)) :
    s.toLeft n (s.portVertex n i) = leftPortVertex n i := by
  cases s
  · rfl
  · exact horizontalMirror_horizontalMirror _
  · exact diagonalReflection_involution _
  · change horizontalMirror (diagonalReflection (diagonalReflection (horizontalMirror (leftPortVertex n i)))) =
      leftPortVertex n i
    rw [diagonalReflection_involution, horizontalMirror_horizontalMirror]

theorem SquareSide.injective_portVertex (n : ℕ) (s : SquareSide) : Injective (s.portVertex n) := by
  intro i j h
  have he := congrArg (s.toLeft n) h
  rw [s.toLeft_portVertex, s.toLeft_portVertex] at he
  exact congrArg (fun v : Vertex n ↦ v.val.2) he

theorem SquareSide.mem_range_portVertex_iff {n : ℕ} (s : SquareSide) (a : Vertex n) :
    a ∈ range (s.portVertex n) ↔ s.Contains a := by
  constructor
  · rintro ⟨i, rfl⟩
    change (s.toLeft n (s.portVertex n i)).val.1.val = 0
    rw [s.toLeft_portVertex]
    rfl
  · intro h
    let b := s.toLeft n a
    have h₀ : b.val.1.val = 0 := h
    have he : leftPortVertex n b.val.2 = b :=
      Subtype.ext (Prod.ext (Fin.ext h₀.symm) rfl)
    exact ⟨b.val.2, (s.toLeft n).injective ((s.toLeft_portVertex n _).trans he)⟩

theorem SquareSide.sum_portVertex_of_supported {n : ℕ} (s : SquareSide) (f : Vertex n → ℝ)
    (hf : ∀ a, ¬ s.Contains a → f a = 0) :
    (∑ i : Fin (3 ^ n), f (s.portVertex n i)) = ∑ a : Vertex n, f a := by
  classical
  let e : Fin (3 ^ n) ↪ Vertex n := ⟨s.portVertex n, s.injective_portVertex n⟩
  let T : Finset (Vertex n) := Finset.univ.map e
  calc
    _ = ∑ a ∈ T, f a := (Finset.sum_map _ _ _).symm
    _ = _ := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro a _ ha
      apply hf a
      intro h
      obtain ⟨i, hi⟩ := (s.mem_range_portVertex_iff a).mpr h
      exact ha (Finset.mem_map.mpr ⟨i, Finset.mem_univ _, hi⟩)

theorem matching_right_left_laws {n : ℕ} (W : SquareSide → Vertex n → ℝ)
    (hW : ∀ s a, W s.mirror (horizontalMirror a) = W s a) (i : Fin (3 ^ n)) :
    W .right (SquareSide.right.portVertex n i) = W .left (SquareSide.left.portVertex n i) :=
  hW .left (leftPortVertex n i)

theorem matching_top_bottom_laws {n : ℕ} (W : SquareSide → Vertex n → ℝ)
    (hM : ∀ s a, W s.mirror (horizontalMirror a) = W s a)
    (hD : ∀ s a, W s.diagonal (diagonalReflection a) = W s a) (i : Fin (3 ^ n)) :
    W .top (SquareSide.top.portVertex n i) = W .bottom (SquareSide.bottom.portVertex n i) := by
  exact (hD .right (horizontalMirror (leftPortVertex n i))).trans
    ((hM .left (leftPortVertex n i)).trans (hD .left (leftPortVertex n i)).symm)

private theorem rightPort_end {m : ℕ} (i : Fin (3 ^ m)) :
    (SquareSide.right.portVertex m i).val.1.val + 1 = 3 ^ m := by
  apply (horizontalMirror_on_right_iff (leftPortVertex m i)).mpr
  rfl

private theorem topPort_end {m : ℕ} (i : Fin (3 ^ m)) :
    (SquareSide.top.portVertex m i).val.2.val + 1 = 3 ^ m := rightPort_end i

theorem right_left_subcells_share_edge {k m : ℕ} {a b : Vertex k}
    (hx : b.val.1.val = a.val.1.val + 1) (hy : b.val.2 = a.val.2) (i : Fin (3 ^ m)) :
    IsSideEdge (subcellVertex a (SquareSide.right.portVertex m i))
      (subcellVertex b (SquareSide.left.portVertex m i)) := by
  refine Or.inl ⟨?_, ?_⟩
  · change gridIndex (subcellVertex b (SquareSide.left.portVertex m i)) 0 =
      gridIndex (subcellVertex a (SquareSide.right.portVertex m i)) 0 + 1
    rw [gridIndex_subcellVertex, gridIndex_subcellVertex]
    change 3 ^ m * b.val.1.val + 0 =
      3 ^ m * a.val.1.val + (SquareSide.right.portVertex m i).val.1.val + 1
    rw [hx, Nat.mul_add, Nat.mul_one, Nat.add_zero, Nat.add_assoc, rightPort_end]
  · apply Fin.ext
    change gridIndex (subcellVertex b (SquareSide.left.portVertex m i)) 1 =
      gridIndex (subcellVertex a (SquareSide.right.portVertex m i)) 1
    rw [gridIndex_subcellVertex, gridIndex_subcellVertex]
    change 3 ^ m * b.val.2.val + i.val = 3 ^ m * a.val.2.val + i.val
    rw [hy]

theorem top_bottom_subcells_share_edge {k m : ℕ} {a b : Vertex k}
    (hy : b.val.2.val = a.val.2.val + 1) (hx : b.val.1 = a.val.1) (i : Fin (3 ^ m)) :
    IsSideEdge (subcellVertex a (SquareSide.top.portVertex m i))
      (subcellVertex b (SquareSide.bottom.portVertex m i)) := by
  refine Or.inr ⟨?_, ?_⟩
  · change gridIndex (subcellVertex b (SquareSide.bottom.portVertex m i)) 1 =
      gridIndex (subcellVertex a (SquareSide.top.portVertex m i)) 1 + 1
    rw [gridIndex_subcellVertex, gridIndex_subcellVertex]
    change 3 ^ m * b.val.2.val + 0 =
      3 ^ m * a.val.2.val + (SquareSide.top.portVertex m i).val.2.val + 1
    rw [hy, Nat.mul_add, Nat.mul_one, Nat.add_zero, Nat.add_assoc, topPort_end]
  · apply Fin.ext
    change gridIndex (subcellVertex b (SquareSide.bottom.portVertex m i)) 0 =
      gridIndex (subcellVertex a (SquareSide.top.portVertex m i)) 0
    rw [gridIndex_subcellVertex, gridIndex_subcellVertex]
    change 3 ^ m * b.val.1.val + i.val = 3 ^ m * a.val.1.val + i.val
    rw [hx]

end AttainmentCarpet
