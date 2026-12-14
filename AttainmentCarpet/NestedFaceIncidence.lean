module

public import AttainmentCarpet.SubcellIncidence
public import AttainmentCarpet.FaceCellSupport
public import AttainmentCarpet.SubcellFaces

/-!
# Face labels under nested restrictions

The reparenthesized corner coordinates agree exactly. Consequently the
same quotient face and the same incident labels are used on both grids.
-/

public section

namespace AttainmentCarpet

@[expose] def cornerDepthEquiv {n m : ℕ} (h : n = m) : GridCorner n ≃ GridCorner m :=
  Equiv.cast (congrArg GridCorner h)

@[expose] def faceDepthEquiv {n m : ℕ} (h : n = m) : GridFace n ≃ GridFace m :=
  Equiv.cast (congrArg GridFace h)

theorem cornerDepthEquiv_val {n m : ℕ} (h : n = m) (z : GridCorner n) :
    (cornerDepthEquiv h z).val = z.val := by
  subst m
  rfl

theorem faceDepthEquiv_mk {n m : ℕ} (h : n = m) (z : GridCorner n) :
    faceDepthEquiv h (Quot.mk _ z) = Quot.mk _ (cornerDepthEquiv h z) := by
  subst m
  rfl

theorem cornerDepthEquiv_subcellCorner_assoc {k n m : ℕ}
    (A : Vertex k) (a : Vertex n) (z : GridCorner m) :
    cornerDepthEquiv (Nat.add_assoc k n m) (subcellCorner (subcellVertex A a) z) =
      subcellCorner A (subcellCorner a z) := by
  apply Subtype.ext
  rw [cornerDepthEquiv_val]
  apply Prod.ext
  · change 3^m*gridIndex (subcellVertex A a) 0+z.val.1 =
      3^(n+m)*gridIndex A 0+(3^m*gridIndex a 0+z.val.1)
    rw [gridIndex_subcellVertex,pow_add]
    ring
  · change 3^m*gridIndex (subcellVertex A a) 1+z.val.2 =
      3^(n+m)*gridIndex A 1+(3^m*gridIndex a 1+z.val.2)
    rw [gridIndex_subcellVertex,pow_add]
    ring

theorem faceDepthEquiv_subcellFace_assoc {k n m : ℕ}
    (A : Vertex k) (a : Vertex n) (f : GridFace m) :
    faceDepthEquiv (Nat.add_assoc k n m) (subcellFace (subcellVertex A a) f) =
      subcellFace A (subcellFace a f) := by
  induction f using Quot.inductionOn with
  | h z =>
    change faceDepthEquiv _ (Quot.mk _ (subcellCorner (subcellVertex A a) z)) =
      Quot.mk _ (subcellCorner A (subcellCorner a z))
    rw [faceDepthEquiv_mk,cornerDepthEquiv_subcellCorner_assoc]

theorem CellTouchesFace.subcell {k m : ℕ} (a : Vertex k) {u : Vertex m} {f : GridFace m}
    (h : CellTouchesFace u f) : CellTouchesFace (subcellVertex a u) (subcellFace a f) := by
  obtain ⟨z,hz,rfl⟩ := h
  refine ⟨subcellCorner a z,?_,rfl⟩
  obtain ⟨hx₀,hx₁,hy₀,hy₁⟩ := hz
  change gridIndex u 0 ≤ z.val.1 at hx₀
  change z.val.1 ≤ gridIndex u 0+1 at hx₁
  change gridIndex u 1 ≤ z.val.2 at hy₀
  change z.val.2 ≤ gridIndex u 1+1 at hy₁
  change gridIndex (subcellVertex a u) 0 ≤ 3^m*gridIndex a 0+z.val.1 ∧
    3^m*gridIndex a 0+z.val.1 ≤ gridIndex (subcellVertex a u) 0+1 ∧
    gridIndex (subcellVertex a u) 1 ≤ 3^m*gridIndex a 1+z.val.2 ∧
    3^m*gridIndex a 1+z.val.2 ≤ gridIndex (subcellVertex a u) 1+1
  rw [gridIndex_subcellVertex,gridIndex_subcellVertex]
  exact ⟨by omega,by omega,by omega,by omega⟩

end AttainmentCarpet
