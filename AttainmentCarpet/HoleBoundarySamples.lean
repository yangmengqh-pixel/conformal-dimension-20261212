module

public import AttainmentCarpet.HoleRings
public import AttainmentCarpet.CellMetric
import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Sampling a peripheral circle by its fine hole ring

At every refinement depth the physical hole perimeter is the same.
Every point of that perimeter lies in a retained ring cell with a
corner carrying the deleted block's face value.
-/

public section

open Set

namespace AttainmentCarpet

/-- View the deleted block at a later depth. -/
@[expose] def MissingBlock.refine {n : ℕ} (B : MissingBlock n) : (l : ℕ) → MissingBlock (n+l)
  | 0 => B
  | l+1 => (B.refine l).inherited

theorem MissingBlock.refine_valid {n : ℕ} {B : MissingBlock n} (hB : B.Valid) (l : ℕ) :
    (B.refine l).Valid := by
  induction l with
  | zero => exact hB
  | succ l ih => exact ih

theorem MissingBlock.refine_bounds {n : ℕ} (B : MissingBlock n) (l : ℕ) :
    (B.refine l).bounds = ⟨3^l*B.bounds.x,3^l*B.bounds.y,3^l*B.bounds.width⟩ := by
  induction l with
  | zero => simp [MissingBlock.refine]
  | succ l ih =>
    simp only [MissingBlock.refine,MissingBlock.bounds,ih,pow_succ',Nat.mul_assoc]

/-- The boundary of the physical deleted square, restricted to the carpet. -/
@[expose] def MissingBlock.perimeter {n : ℕ} (B : MissingBlock n) : Set Carpet :=
  {z | let X := (3 : ℝ)^n * z.val 0
       let Y := (3 : ℝ)^n * z.val 1
       (B.bounds.x : ℝ) ≤ X ∧ X ≤ (B.bounds.x : ℝ) + B.bounds.width ∧
       (B.bounds.y : ℝ) ≤ Y ∧ Y ≤ (B.bounds.y : ℝ) + B.bounds.width ∧
       (X = B.bounds.x ∨ X = (B.bounds.x : ℝ) + B.bounds.width ∨
        Y = B.bounds.y ∨ Y = (B.bounds.y : ℝ) + B.bounds.width)}

theorem MissingBlock.refine_perimeter {n : ℕ} (B : MissingBlock n) (l : ℕ) :
    (B.refine l).perimeter = B.perimeter := by
  ext z
  unfold MissingBlock.perimeter
  simp only [mem_ofPred_eq,MissingBlock.refine_bounds,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  let X := (3 : ℝ)^n * z.val 0
  let Y := (3 : ℝ)^n * z.val 1
  let b := (3 : ℝ)^l
  have hb : 0 < b := by dsimp [b]; positivity
  have hX : (3 : ℝ)^n * b * z.val 0 = b*X := by dsimp only [X]; ring
  have hY : (3 : ℝ)^n * b * z.val 1 = b*Y := by dsimp only [Y]; ring
  change (_ ≤ (3 : ℝ)^n * b * z.val 0 ∧ _ ) ↔ _
  rw [hX,hY,← mul_add,← mul_add]
  dsimp only [b,X,Y] at hb ⊢
  simp only [mul_le_mul_iff_right₀ hb,mul_right_inj' hb.ne']

/-- View a deleted block at any specified depth at least its original depth. -/
@[expose] def MissingBlock.refineTo {n d : ℕ} (B : MissingBlock n) (h : n ≤ d) : MissingBlock d :=
  Nat.leRecOn (motive := MissingBlock) h (fun b ↦ b.inherited) B

theorem MissingBlock.refineTo_add {n : ℕ} (B : MissingBlock n) (l : ℕ) :
    B.refineTo (Nat.le_add_right n l) = B.refine l := by
  induction l with
  | zero => exact Nat.leRecOn_self _
  | succ l ih =>
    unfold MissingBlock.refineTo at ih ⊢
    rw [Nat.leRecOn_succ (Nat.le_add_right n l),ih]
    rfl

theorem MissingBlock.refineTo_valid {n d : ℕ} {B : MissingBlock n} (hB : B.Valid) (h : n ≤ d) :
    (B.refineTo h).Valid := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [B.refineTo_add]
  exact B.refine_valid hB l

theorem MissingBlock.refineTo_perimeter {n d : ℕ} (B : MissingBlock n) (h : n ≤ d) :
    (B.refineTo h).perimeter = B.perimeter := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [B.refineTo_add]
  exact B.refine_perimeter l

private theorem exists_unit_index_containing_point {a L : ℕ} (hL : 0 < L)
    {u : ℝ} (hu : (a : ℝ) ≤ u ∧ u ≤ (a : ℝ) + L) :
    ∃ i : ℕ, a ≤ i ∧ i < a+L ∧ (i : ℝ) ≤ u ∧ u ≤ (i : ℝ)+1 := by
  let i := min ⌊u⌋₊ (a+L-1)
  have h₀ : a ≤ ⌊u⌋₊ := Nat.le_floor hu.1
  have hN : a ≤ a+L-1 := by omega
  have h₁ : 0 ≤ u := (Nat.cast_nonneg a).trans hu.1
  refine ⟨i,le_min h₀ hN,(min_le_right _ _).trans_lt (by omega),?_,?_⟩
  · exact (show (i : ℝ) ≤ ⌊u⌋₊ by exact_mod_cast min_le_left ⌊u⌋₊ (a+L-1)).trans (Nat.floor_le h₁)
  · dsimp only [i]
    rcases le_total ⌊u⌋₊ (a+L-1) with hlo | hhi
    · rw [min_eq_left hlo]
      exact (Nat.lt_floor_add_one u).le
    · rw [min_eq_right hhi]
      have hsum : a+L-1+1 = a+L := by omega
      exact hu.2.trans_eq (by exact_mod_cast hsum.symm)

theorem MissingBlock.exists_ring_cell_and_corner_of_perimeter {n : ℕ} (B : MissingBlock n)
    (hB : B.Valid) {z : Carpet} (hz : z ∈ B.perimeter) :
    ∃ a : Vertex n, B.OuterRing a.val ∧ z ∈ gridCellInCarpet a ∧
      ∃ (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1), B.ContainsCorner
        ⟨(gridIndex a 0+i,gridIndex a 1+j),
          by have h := a.val.1.isLt; change a.val.1.val+i ≤ 3^n; omega,
          by have h := a.val.2.isLt; change a.val.2.val+j ≤ 3^n; omega⟩ := by
  let X := (3 : ℝ)^n * z.val 0
  let Y := (3 : ℝ)^n * z.val 1
  let b := B.bounds
  have ⟨hw,hxb,hxB,hyb,hyB⟩ := B.bounds_strictly_inside
  obtain ⟨hX₀,hX₁,hY₀,hY₁,hside⟩ := hz
  change 0 < b.width at hw
  change 0 < b.x at hxb
  change 0 < b.y at hyb
  change b.x+b.width < 3^n at hxB
  change b.y+b.width < 3^n at hyB
  change (b.x : ℝ) ≤ X at hX₀
  change X ≤ (b.x : ℝ)+b.width at hX₁
  change (b.y : ℝ) ≤ Y at hY₀
  change Y ≤ (b.y : ℝ)+b.width at hY₁
  change X = b.x ∨ X = (b.x : ℝ)+b.width ∨ Y = b.y ∨ Y = (b.y : ℝ)+b.width at hside
  obtain ⟨u,hu₀,hu₁,huX,huX'⟩ := exists_unit_index_containing_point hw ⟨hX₀,hX₁⟩
  obtain ⟨v,hv₀,hv₁,hvY,hvY'⟩ := exists_unit_index_containing_point hw ⟨hY₀,hY₁⟩
  have make (i j : ℕ) (hi : i < 3^n) (hj : j < 3^n)
      (hR : B.OuterRing (⟨i,hi⟩,⟨j,hj⟩))
      (hXi : (i : ℝ) ≤ X ∧ X ≤ (i : ℝ)+1)
      (hYj : (j : ℝ) ≤ Y ∧ Y ≤ (j : ℝ)+1)
      (u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1)
      (hC : b.x ≤ i+u ∧ i+u ≤ b.x+b.width ∧ b.y ≤ j+v ∧ j+v ≤ b.y+b.width) :
      ∃ a : Vertex n, B.OuterRing a.val ∧ z ∈ gridCellInCarpet a ∧
        ∃ (i j : ℕ) (hi : i ≤ 1) (hj : j ≤ 1), B.ContainsCorner
          ⟨(gridIndex a 0+i,gridIndex a 1+j),
            by have h := a.val.1.isLt; change a.val.1.val+i ≤ 3^n; omega,
            by have h := a.val.2.isLt; change a.val.2.val+j ≤ 3^n; omega⟩ := by
    let a : Vertex n := ⟨(⟨i,hi⟩,⟨j,hj⟩),B.isRetained_of_outerRing hB hR⟩
    refine ⟨a,hR,?_,u,v,hu,hv,hC⟩
    change z.val ∈ gridCell a
    rw [gridCell_eq_carpet_inter_gridSquare]
    refine ⟨z.property,mem_gridSquare_iff.mpr fun l ↦ ?_⟩
    fin_cases l
    · exact hXi
    · exact hYj
  rcases hside with hx | hx | hy | hy
  · have hcast : ((b.x-1 : ℕ) : ℝ)+1 = b.x := by exact_mod_cast (show b.x-1+1=b.x by omega)
    refine make (b.x-1) v (by omega) (hv₁.trans hyB) ?_
      ⟨by linarith only [hx,hcast],by linarith only [hx,hcast]⟩ ⟨hvY,hvY'⟩ 1 0 (by decide) (by decide) ?_
    · change b.x-1 ≤ b.x-1 ∧ b.x-1 ≤ b.x+b.width ∧
        b.y-1 ≤ v ∧ v ≤ b.y+b.width ∧ _
      exact ⟨le_rfl,by omega,by omega,by omega,Or.inl rfl⟩
    · omega
  · have he : X = ((b.x+b.width : ℕ) : ℝ) := by simpa only [Nat.cast_add] using hx
    refine make (b.x+b.width) v hxB (hv₁.trans hyB) ?_
      (by rw [he]; exact ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩)
      ⟨hvY,hvY'⟩ 0 0 (by decide) (by decide) ?_
    · unfold MissingBlock.OuterRing
      change b.x-1 ≤ b.x+b.width ∧ b.x+b.width ≤ b.x+b.width ∧
        b.y-1 ≤ v ∧ v ≤ b.y+b.width ∧ _
      exact ⟨by omega,le_rfl,by omega,by omega,Or.inr (Or.inl rfl)⟩
    · omega
  · have hcast : ((b.y-1 : ℕ) : ℝ)+1 = b.y := by exact_mod_cast (show b.y-1+1=b.y by omega)
    refine make u (b.y-1) (hu₁.trans hxB) (by omega) ?_
      ⟨huX,huX'⟩ ⟨by linarith only [hy,hcast],by linarith only [hy,hcast]⟩ 0 1 (by decide) (by decide) ?_
    · change b.x-1 ≤ u ∧ u ≤ b.x+b.width ∧
        b.y-1 ≤ b.y-1 ∧ b.y-1 ≤ b.y+b.width ∧ _
      exact ⟨by omega,by omega,le_rfl,by omega,Or.inr (Or.inr (Or.inl rfl))⟩
    · omega
  · have he : Y = ((b.y+b.width : ℕ) : ℝ) := by simpa only [Nat.cast_add] using hy
    refine make u (b.y+b.width) (hu₁.trans hxB) hyB ?_ ⟨huX,huX'⟩
      (by rw [he]; exact ⟨le_rfl, le_add_of_nonneg_right zero_le_one⟩)
      0 0 (by decide) (by decide) ?_
    · change b.x-1 ≤ u ∧ u ≤ b.x+b.width ∧
        b.y-1 ≤ b.y+b.width ∧ b.y+b.width ≤ b.y+b.width ∧ _
      exact ⟨by omega,by omega,by omega,le_rfl,Or.inr (Or.inr (Or.inr rfl))⟩
    · omega

end AttainmentCarpet
