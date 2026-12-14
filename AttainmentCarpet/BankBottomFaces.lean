module

public import AttainmentCarpet.RestrictedProfileLabels
public import AttainmentCarpet.HoleBoundarySamples

/-!
# Bottom faces of cells above a peripheral top side

All bottom corners of such a cell belong to the same deleted block
at every finer depth. The corresponding ambient face label is constant.
-/

public section

namespace AttainmentCarpet

namespace MissingBlock

@[expose] def TopBankCell {d n : ℕ} (B : MissingBlock d) (hd : d ≤ n) (u : Vertex n) : Prop :=
  let D := B.refineTo hd
  D.bounds.x ≤ gridIndex u 0 ∧ gridIndex u 0+1 ≤ D.bounds.x+D.bounds.width ∧
    gridIndex u 1 = D.bounds.y+D.bounds.width

theorem refineTo_bounds {d n : ℕ} (B : MissingBlock d) (hd : d ≤ n) : (B.refineTo hd).bounds =
    ⟨3^(n-d)*B.bounds.x,3^(n-d)*B.bounds.y,3^(n-d)*B.bounds.width⟩ := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hd
  rw [refineTo_add,refine_bounds,Nat.add_sub_cancel_left]

theorem refineTo_bounds_of_add {d n : ℕ} (B : MissingBlock d) (hd : d ≤ n) (m : ℕ) :
    (B.refineTo (hd.trans (Nat.le_add_right n m))).bounds =
      ⟨3^m*(B.refineTo hd).bounds.x,3^m*(B.refineTo hd).bounds.y,3^m*(B.refineTo hd).bounds.width⟩ := by
  rw [B.refineTo_bounds (hd.trans (Nat.le_add_right n m)),B.refineTo_bounds hd,show n+m-d = (n-d)+m by omega,pow_add]
  congr 1 <;> ring

theorem TopBankCell.subcell {d n m : ℕ} {B : MissingBlock d} {hd : d ≤ n} {u : Vertex n}
    (hu : B.TopBankCell hd u) (w : Vertex m) (hw : gridIndex w 1 = 0) :
    B.TopBankCell (hd.trans (Nat.le_add_right n m)) (subcellVertex u w) := by
  let D := B.refineTo hd
  change D.bounds.x ≤ gridIndex u 0 ∧ gridIndex u 0+1 ≤ D.bounds.x+D.bounds.width ∧
    gridIndex u 1 = D.bounds.y+D.bounds.width at hu
  dsimp only [TopBankCell]
  rw [B.refineTo_bounds_of_add hd m,gridIndex_subcellVertex,gridIndex_subcellVertex,hw,Nat.add_zero,hu.2.2,Nat.mul_add]
  change 3^m*D.bounds.x ≤ 3^m*gridIndex u 0+gridIndex w 0 ∧
    3^m*gridIndex u 0+gridIndex w 0+1 ≤ 3^m*D.bounds.x+3^m*D.bounds.width ∧ _
  refine ⟨(Nat.mul_le_mul_left _ hu.1).trans (Nat.le_add_right _ _),?_,rfl⟩
  have h := Nat.mul_le_mul_left (3^m) hu.2.1
  have hw' : gridIndex w 0+1 ≤ 3^m := w.val.1.isLt
  simp only [Nat.mul_add,Nat.mul_one] at h
  omega

theorem TopBankCell.contains_bottomCorner {d n m : ℕ} {B : MissingBlock d} {hd : d ≤ n} {u : Vertex n}
    (hu : B.TopBankCell hd u) (z : GridCorner m) (hz : z.val.2 = 0) :
    (B.refineTo (hd.trans (Nat.le_add_right n m))).ContainsCorner (subcellCorner u z) := by
  rw [ContainsCorner,B.refineTo_bounds_of_add hd m]
  let D := B.refineTo hd
  change D.bounds.x ≤ gridIndex u 0 ∧ gridIndex u 0+1 ≤ D.bounds.x+D.bounds.width ∧
    gridIndex u 1 = D.bounds.y+D.bounds.width at hu
  change 3^m*D.bounds.x ≤ 3^m*gridIndex u 0+z.val.1 ∧
    3^m*gridIndex u 0+z.val.1 ≤ 3^m*D.bounds.x+3^m*D.bounds.width ∧
    3^m*D.bounds.y ≤ 3^m*gridIndex u 1+z.val.2 ∧
    3^m*gridIndex u 1+z.val.2 ≤ 3^m*D.bounds.y+3^m*D.bounds.width
  rw [hz,Nat.add_zero,hu.2.2,Nat.mul_add]
  have h := Nat.mul_le_mul_left (3^m) hu.2.1
  simp only [Nat.mul_add,Nat.mul_one] at h
  exact ⟨(Nat.mul_le_mul_left _ hu.1).trans (Nat.le_add_right _ _),by have := z.property.1; omega,
    Nat.le_add_right _ _,le_rfl⟩

theorem TopBankCell.subcellFace_bottom_eq {d n m : ℕ} {B : MissingBlock d} (hB : B.Valid)
    {hd : d ≤ n} {u : Vertex n} (hu : B.TopBankCell hd u)
    {z z' : GridCorner m} (hz : z.val.2 = 0) (hz' : z'.val.2 = 0) :
    subcellFace u (Quot.mk _ z) = subcellFace u (Quot.mk _ z') :=
  gridFace_eq_of_common_block (B.refineTo_valid hB (hd.trans (Nat.le_add_right n m)))
    (hu.contains_bottomCorner z hz) (hu.contains_bottomCorner z' hz')

end MissingBlock

theorem ModelTilingSource.restrictNormalized_stream_bottom_constant {p : ℝ} {M : ℕ → ℕ}
    (W : ModelTilingSource p M)
    (σ n m : ℕ → ℕ) (h : ∀ j, n j+m j = M (σ j))
    (a : ∀ j, Vertex (n j)) (v s t : ℕ → ℝ) (ht : ∀ j, 0 < t j)
    {d : ℕ} (B : MissingBlock d) (hB : B.Valid)
    (hd : ∀ j, d ≤ n j) (ha : ∀ j, B.TopBankCell (hd j) (a j)) (j : ℕ) :
    ∃ c : ℝ, ∀ z : GridCorner (m j), z.val.2 = 0 →
      (W.restrictNormalized σ n m h a v s t ht).streamLabel j (Quot.mk _ z) = c := by
  let z₀ : GridCorner (m j) := ⟨(0,0),Nat.zero_le _,Nat.zero_le _⟩
  refine ⟨(W.restrictNormalized σ n m h a v s t ht).streamLabel j (Quot.mk _ z₀),?_⟩
  intro z hz
  rw [W.restrictNormalized_streamLabel,W.restrictNormalized_streamLabel,
    (ha j).subcellFace_bottom_eq hB hz (show z₀.val.2 = 0 from rfl)]

end AttainmentCarpet
