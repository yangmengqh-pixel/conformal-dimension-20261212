module

public import AttainmentCarpet.VertexModulus

/-!
# The diagonal fold

The vertex map in Section 3 fixes the left column and carries the right
column to the top. It maps each oriented side edge to an oriented side
edge, with at most two oriented preimages.
-/

public section

open Set

namespace AttainmentCarpet

/-- Diagonal reflection exchanges the two coordinates of each retained square. -/
@[expose] def diagonalReflection {n : ℕ} (a : Vertex n) : Vertex n :=
  ⟨(a.val.2, a.val.1), fun k h ↦ a.property k h.symm⟩

@[simp] theorem diagonalReflection_involution {n : ℕ} (a : Vertex n) :
    diagonalReflection (diagonalReflection a) = a := rfl

/-- Fold the lower-right half of the grid onto the upper-left half. -/
@[expose] def diagonalFold {n : ℕ} (a : Vertex n) : Vertex n :=
  if a.val.1 ≤ a.val.2 then a else diagonalReflection a

/-- The two coordinates of the folded vertex are the ordered coordinates
of the input. -/
theorem diagonalFold_coordinates {n : ℕ} (a : Vertex n) :
    (diagonalFold a).val = (min a.val.1 a.val.2, max a.val.1 a.val.2) := by
  by_cases h : a.val.1 ≤ a.val.2
  · simp [diagonalFold, h]
  · have h' : a.val.2 ≤ a.val.1 := (le_of_not_ge h)
    simp [diagonalFold, h, diagonalReflection, min_eq_right h', max_eq_left h']

private theorem fold_horizontal (i j : ℕ) :
    (min (i + 1) j = min i j + 1 ∧ max (i + 1) j = max i j) ∨
      (max (i + 1) j = max i j + 1 ∧ min (i + 1) j = min i j) := by omega

theorem isSideEdge_diagonalFold {n : ℕ} {a b : Vertex n} (hab : IsSideEdge a b) :
    IsSideEdge (diagonalFold a) (diagonalFold b) := by
  unfold IsSideEdge
  rw [diagonalFold_coordinates, diagonalFold_coordinates]
  simp only [Fin.val_min, Fin.val_max]
  rcases hab with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · have h := fold_horizontal a.val.1.val a.val.2.val
    rw [hx, hy]
    exact h.imp
      (fun hs ↦ ⟨hs.1, Fin.ext (by simpa only [Fin.val_max, hx] using hs.2)⟩)
      (fun hs ↦ ⟨hs.1, Fin.ext (by simpa only [Fin.val_min, hx] using hs.2)⟩)
  · have h := fold_horizontal a.val.2.val a.val.1.val
    rw [hy, hx, min_comm a.val.1.val, max_comm a.val.1.val]
    exact h.imp
      (fun hs ↦ ⟨by simpa only [min_comm] using hs.1,
        Fin.ext (by simpa only [Fin.val_max, hy, max_comm] using hs.2)⟩)
      (fun hs ↦ ⟨by simpa only [max_comm] using hs.1,
        Fin.ext (by simpa only [Fin.val_min, hy, min_comm] using hs.2)⟩)

theorem diagonalFold_eq_self_of_left {n : ℕ} {a : Vertex n} (h : a.val.1.val = 0) :
    diagonalFold a = a := ite_eq_left (show a.val.1.val ≤ a.val.2.val by omega)

theorem diagonalFold_mem_top_of_right {n : ℕ} {a : Vertex n}
    (h : a.val.1.val + 1 = 3 ^ n) : (diagonalFold a).val.2.val + 1 = 3 ^ n := by
  have hl := a.val.2.isLt
  have hle : a.val.2 ≤ a.val.1 := show a.val.2.val ≤ a.val.1.val by omega
  rw [diagonalFold_coordinates, max_eq_left hle]
  exact h

/-- A folded vertex can only originate at that vertex or at its reflection. -/
theorem preimage_diagonalFold {n : ℕ} {a b : Vertex n} (h : diagonalFold a = b) :
    a = b ∨ a = diagonalReflection b := by
  by_cases ha : a.val.1 ≤ a.val.2
  · exact Or.inl (by simpa only [diagonalFold, ite_eq_left ha] using h)
  · right
    rw [diagonalFold, ite_eq_right ha] at h
    rw [← h, diagonalReflection_involution]

private theorem edge_diagonalReflection {n : ℕ} {a b : Vertex n} (h : IsSideEdge a b) :
    IsSideEdge (diagonalReflection a) (diagonalReflection b) :=
  h.symm

/-- An oriented edge preimage is the target edge or its diagonal reflection. -/
theorem preimage_diagonalFold_edge {n : ℕ} {a b c d : Vertex n} (hab : IsSideEdge a b)
    (hc : diagonalFold a = c) (hd : diagonalFold b = d) :
    (a = c ∧ b = d) ∨ (a = diagonalReflection c ∧ b = diagonalReflection d) := by
  have out {u v : Vertex n} (h : IsSideEdge u v) (hu : u.val.1 ≤ u.val.2)
      (hv : v.val.2 ≤ v.val.1) : u = diagonalReflection u ∨ v = diagonalReflection v := by
    have h₁ : u.val.1.val ≤ u.val.2.val := hu
    have h₂ : v.val.2.val ≤ v.val.1.val := hv
    have hdiag : u.val.1.val = u.val.2.val ∨ v.val.1.val = v.val.2.val := by
      rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
      · have hy' := congrArg Fin.val hy
        omega
      · have hx' := congrArg Fin.val hx
        omega
    rcases hdiag with h₀ | h₁
    · exact Or.inl (Subtype.ext (Prod.ext (Fin.ext h₀) (Fin.ext h₀.symm)))
    · exact Or.inr (Subtype.ext (Prod.ext (Fin.ext h₁) (Fin.ext h₁.symm)))
  rcases preimage_diagonalFold hc with hca | hca <;> rcases preimage_diagonalFold hd with hdb | hdb
  · exact Or.inl ⟨hca, hdb⟩
  · have hau : a.val.1 ≤ a.val.2 := by rw [hca, ← hc, diagonalFold_coordinates]; exact min_le_max
    have hbu : b.val.2 ≤ b.val.1 := by
      rw [hdb, ← hd]
      change (diagonalFold b).val.1 ≤ (diagonalFold b).val.2
      rw [diagonalFold_coordinates]
      exact min_le_max
    rcases out hab hau hbu with h | h
    · exact Or.inr ⟨hca ▸ h, hdb⟩
    · exact Or.inl ⟨hca, h.trans (by rw [hdb, diagonalReflection_involution])⟩
  · have hau : (diagonalReflection a).val.1 ≤ (diagonalReflection a).val.2 := by
      rw [hca, diagonalReflection_involution, ← hc, diagonalFold_coordinates]
      exact min_le_max
    have hbu : (diagonalReflection b).val.2 ≤ (diagonalReflection b).val.1 := by
      rw [hdb, ← hd]
      change (diagonalFold b).val.1 ≤ (diagonalFold b).val.2
      rw [diagonalFold_coordinates]
      exact min_le_max
    rcases out (edge_diagonalReflection hab) hau hbu with h | h
    · rw [diagonalReflection_involution] at h
      exact Or.inl ⟨h.symm.trans (by rw [hca, diagonalReflection_involution]), hdb⟩
    · rw [diagonalReflection_involution] at h
      exact Or.inr ⟨hca, h.symm.trans (congrArg diagonalReflection hdb)⟩
  · exact Or.inr ⟨hca, hdb⟩

end AttainmentCarpet
