module

public import AttainmentCarpet.GridSymmetry
public import AttainmentCarpet.CellCounting

/-!
# Folding consecutive blocks onto one fine grid

Each coordinate is reflected in alternate coarse blocks. A fine edge
within a block stays an edge, and an edge across a coarse boundary
becomes a repetition of one vertex.
-/

public section

open Function

namespace AttainmentCarpet

/-- Alternate the orientation of a finite interval in consecutive blocks. -/
@[expose] def alternatingIndex {B : ℕ} (a : ℕ) (r : Fin B) : Fin B :=
  if a % 2 = 0 then r else r.rev

theorem alternatingIndex_involutive {B : ℕ} (a : ℕ) :
    Involutive (@alternatingIndex B a) := by
  intro r
  by_cases h : a % 2 = 0 <;> simp [alternatingIndex, h]

theorem alternatingIndex_succ_step {B : ℕ} (a : ℕ) (r s : Fin B) (h : s.val = r.val + 1) :
    (alternatingIndex a s).val = (alternatingIndex a r).val + 1 ∨
      (alternatingIndex a r).val = (alternatingIndex a s).val + 1 := by
  by_cases ha : a % 2 = 0
  · exact Or.inl (by simpa only [alternatingIndex, ite_eq_left ha] using h)
  · right
    simp only [alternatingIndex, ite_eq_right ha, Fin.val_rev]
    have hh := s.isLt
    omega

theorem alternatingIndex_boundary {B : ℕ} (a : ℕ) (r s : Fin B)
    (hr : r.val + 1 = B) (hs : s.val = 0) :
    alternatingIndex a r = alternatingIndex (a+1) s := by
  apply Fin.ext
  by_cases ha : a % 2 = 0
  · have hb : (a+1) % 2 ≠ 0 := by omega
    simp only [alternatingIndex, ite_eq_left ha, ite_eq_right hb, Fin.val_rev]
    omega
  · have hb : (a+1) % 2 = 0 := by omega
    simp only [alternatingIndex, ite_eq_left hb, ite_eq_right ha, Fin.val_rev]
    omega

/-- The suffix of the unique decomposition into a prefix and a fine vertex. -/
@[expose] noncomputable def fineBlockPrefix {k m : ℕ} (u : Vertex (k+m)) : Vertex k :=
  ((subcellVertexEquiv k m).symm u).1

@[expose] noncomputable def fineBlockSuffix {k m : ℕ} (u : Vertex (k+m)) : Vertex m :=
  ((subcellVertexEquiv k m).symm u).2

theorem subcellVertex_fineBlockSplit {k m : ℕ} (u : Vertex (k+m)) :
    subcellVertex (fineBlockPrefix u) (fineBlockSuffix u) = u :=
  (subcellVertexEquiv k m).apply_symm_apply u

theorem fineBlockPrefix_subcell {k m : ℕ} (a : Vertex k) (b : Vertex m) :
    fineBlockPrefix (subcellVertex a b) = a := by
  exact congrArg Prod.fst ((subcellVertexEquiv k m).symm_apply_apply (a,b))

theorem fineBlockSuffix_subcell {k m : ℕ} (a : Vertex k) (b : Vertex m) :
    fineBlockSuffix (subcellVertex a b) = b := by
  exact congrArg Prod.snd ((subcellVertexEquiv k m).symm_apply_apply (a,b))

theorem gridIndex_fineBlockSplit {k m : ℕ} (u : Vertex (k+m)) (j : Fin 2) :
    gridIndex u j = 3 ^ m * gridIndex (fineBlockPrefix u) j + gridIndex (fineBlockSuffix u) j := by
  conv_lhs => rw [← subcellVertex_fineBlockSplit u]
  exact gridIndex_subcellVertex _ _ j

theorem gridIndex_fineBlockPrefix {k m : ℕ} (u : Vertex (k+m)) (j : Fin 2) :
    gridIndex (fineBlockPrefix u) j = gridIndex u j / 3 ^ m := by
  conv_rhs => rw [← subcellVertex_fineBlockSplit u]
  exact (gridIndex_subcellVertex_div _ _ j).symm

theorem gridIndex_fineBlockSuffix {k m : ℕ} (u : Vertex (k+m)) (j : Fin 2) :
    gridIndex (fineBlockSuffix u) j = gridIndex u j % 3 ^ m := by
  rw [gridIndex_fineBlockSplit, Nat.mul_add_mod, Nat.mod_eq_of_lt]
  fin_cases j
  · exact (fineBlockSuffix u).val.1.isLt
  · exact (fineBlockSuffix u).val.2.isLt

theorem alternatingIndex_digit_eq_one_iff {m : ℕ} (a : ℕ) (r : Fin (3^m))
    (j : Fin m) :
    (alternatingIndex a r).val / 3 ^ j.val % 3 = 1 ↔ r.val / 3 ^ j.val % 3 = 1 := by
  by_cases ha : a % 2 = 0
  · simp only [alternatingIndex, ite_eq_left ha]
  · simpa only [alternatingIndex, ite_eq_right ha] using rev_digit_eq_one_iff r j

/-- Reflect both fine coordinates using the parity of the corresponding block. -/
@[expose] def reflectFineBlock {k m : ℕ} (a : Vertex k) (r : Vertex m) : Vertex m :=
  ⟨(alternatingIndex (gridIndex a 0) r.val.1, alternatingIndex (gridIndex a 1) r.val.2),
    fun j h ↦ r.property j
      ⟨(alternatingIndex_digit_eq_one_iff _ _ _).mp h.1,
        (alternatingIndex_digit_eq_one_iff _ _ _).mp h.2⟩⟩

theorem reflectFineBlock_involutive {k m : ℕ} (a : Vertex k) :
    Involutive (@reflectFineBlock k m a) := by
  intro r
  exact Subtype.ext (Prod.ext (alternatingIndex_involutive _ _) (alternatingIndex_involutive _ _))

/-- The fine coordinate after identifying the blocks by alternating reflections. -/
@[expose] noncomputable def foldedFineVertex {k m : ℕ} (v : Vertex (k+m)) : Vertex m :=
  reflectFineBlock (fineBlockPrefix v) (fineBlockSuffix v)

theorem foldedFineVertex_subcell {k m : ℕ} (a : Vertex k) (b : Vertex m) :
    foldedFineVertex (subcellVertex a b) = reflectFineBlock a b := by
  rw [foldedFineVertex, fineBlockPrefix_subcell, fineBlockSuffix_subcell]

/-- On one coarse index, a step on the fine grid either remains in the same
block or crosses from the last fine index of one block to the first of the next. -/
theorem fineIndex_succ_cases {B x y a b r s : ℕ} (hB : 0 < B) (hr : r < B) (hs : s < B)
    (hx : x = B*a+r) (hy : y = B*b+s) (h : y = x+1) :
    (b = a ∧ s = r+1) ∨ (b = a+1 ∧ r+1 = B ∧ s = 0) := by
  have hb : y / B = b := by rw [hy, Nat.mul_add_div hB, Nat.div_eq_of_lt hs, add_zero]
  have hbs : y % B = s := by rw [hy, Nat.mul_add_mod, Nat.mod_eq_of_lt hs]
  by_cases hr' : r + 1 = B
  · have he : y = B*(a+1)+0 := by rw [h,hx,Nat.mul_succ,← hr']; omega
    rw [he, Nat.mul_add_div hB, Nat.zero_div, add_zero] at hb
    rw [he, Nat.mul_add_mod, Nat.zero_mod] at hbs
    exact Or.inr ⟨hb.symm, hr', hbs.symm⟩
  · have he : y = B*a+(r+1) := by rw [h,hx,Nat.add_assoc]
    have hlt : r+1 < B := by omega
    rw [he, Nat.mul_add_div hB, Nat.div_eq_of_lt hlt, add_zero] at hb
    rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at hbs
    exact Or.inl ⟨hb.symm,hbs.symm⟩

end AttainmentCarpet
