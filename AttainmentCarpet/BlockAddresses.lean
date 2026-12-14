module

public import AttainmentCarpet.BlockWeights
public import AttainmentCarpet.ModelCellSamples

/-!
# Splitting a block address

A block address splits at a specified block depth. Its cell is contained
in the prefix cell, and its weight factors into prefix and suffix weights.
Every point in a prefix cell lies in such a descendant at each later depth.
-/

public section

open Set

namespace AttainmentCarpet

/-- Concatenate a prefix and suffix of whole blocks. -/
@[expose] noncomputable def blockConcatEquiv (n k l : ℕ) :
    BlockVertex n k × BlockVertex n l ≃ BlockVertex n (k + l) :=
  (subcellVertexEquiv (k*n) (l*n)).trans (vertexDepthEquiv (Nat.add_mul k l n).symm)

theorem gridIndex_blockConcatEquiv {n k l : ℕ} (a : BlockVertex n k) (b : BlockVertex n l)
    (j : Fin 2) :
    gridIndex (blockConcatEquiv n k l (a,b)) j = 3 ^ (l*n) * gridIndex a j + gridIndex b j := by
  simp only [blockConcatEquiv, Equiv.trans_apply, gridIndex_vertexDepthEquiv, subcellVertexEquiv_apply,
    gridIndex_subcellVertex]

private theorem eq_of_gridIndex {n : ℕ} {a b : Vertex n} (h : ∀ j, gridIndex a j = gridIndex b j) :
    a = b := Subtype.ext (Prod.ext (Fin.ext (h 0)) (Fin.ext (h 1)))

theorem blockConcatEquiv_zero {n k : ℕ} (a : BlockVertex n k) (b : BlockVertex n 0) :
    blockConcatEquiv n k 0 (a,b) = a := by
  apply eq_of_gridIndex
  intro j
  have hb (j : Fin 2) : gridIndex b j = 0 := by
    fin_cases j
    · have h := b.val.1.isLt
      have hh : 3 ^ (0 * n : ℕ) = 1 := by simp
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (h.trans_le hh.le))
    · have h := b.val.2.isLt
      have hh : 3 ^ (0 * n : ℕ) = 1 := by simp
      exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (h.trans_le hh.le))
  simp only [gridIndex_blockConcatEquiv, zero_mul, pow_zero, one_mul, hb, add_zero]

theorem blockConcatEquiv_child {n k l : ℕ} (a : BlockVertex n k) (b : BlockVertex n l) (d : Vertex n) :
    blockConcatEquiv n k (l+1) (a,blockChildEquiv n l (b,d)) =
      blockChildEquiv n (k+l) (blockConcatEquiv n k l (a,b),d) := by
  apply eq_of_gridIndex
  intro j
  simp only [gridIndex_blockConcatEquiv,gridIndex_blockChildEquiv,Nat.succ_mul,pow_add]
  ring

theorem blockWeight_concat {n k l : ℕ} (r : Vertex n → ℝ)
    (a : BlockVertex n k) (b : BlockVertex n l) :
    blockWeight r (k+l) (blockConcatEquiv n k l (a,b)) = blockWeight r k a * blockWeight r l b := by
  induction l with
  | zero =>
    rw [blockConcatEquiv_zero]
    change blockWeight r k a = blockWeight r k a * 1
    rw [mul_one]
  | succ l ih =>
    obtain ⟨⟨b,d⟩,rfl⟩ := (blockChildEquiv n l).surjective b
    rw [blockConcatEquiv_child]
    change blockWeight r ((k+l)+1) (blockChildEquiv n (k+l) (blockConcatEquiv n k l (a,b),d)) =
      blockWeight r k a * blockWeight r (l+1) (blockChildEquiv n l (b,d))
    rw [blockWeight_child,blockWeight_child,ih,mul_assoc]

theorem gridCell_blockConcat_subset {n k l : ℕ} (a : BlockVertex n k) (b : BlockVertex n l) :
    gridCellInCarpet (blockConcatEquiv n k l (a,b)) ⊆ gridCellInCarpet a := by
  induction l with
  | zero => rw [blockConcatEquiv_zero]
  | succ l ih =>
    obtain ⟨⟨b,d⟩,rfl⟩ := (blockChildEquiv n l).surjective b
    rw [blockConcatEquiv_child]
    exact (gridCell_blockChild_subset _ _).trans (ih b)

theorem gridMapOnCarpet_blockConcatEquiv {n k l : ℕ} (a : BlockVertex n k) (b : BlockVertex n l)
    (x : Carpet) :
    gridMapOnCarpet (blockConcatEquiv n k l (a,b)) x = gridMapOnCarpet a (gridMapOnCarpet b x) := by
  apply Subtype.ext
  change gridMap (vertexDepthEquiv (Nat.add_mul k l n).symm (subcellVertex a b)) x.val =
    gridMap a (gridMap b x.val)
  have h {m : ℕ} (he : k*n+l*n=m) :
      gridMap (vertexDepthEquiv he (subcellVertex a b)) x.val = gridMap (subcellVertex a b) x.val := by
    subst m
    rfl
  rw [h,gridMap_subcellVertex]

theorem exists_blockDescendant_contains {n k : ℕ} (a : BlockVertex n k) {x : Carpet}
    (hx : x ∈ gridCellInCarpet a) (l : ℕ) :
    ∃ b : BlockVertex n l, x ∈ gridCellInCarpet (blockConcatEquiv n k l (a,b)) := by
  rw [← range_gridMapOnCarpet] at hx
  obtain ⟨y,rfl⟩ := hx
  obtain ⟨b,hb⟩ := exists_cell_covering_point (l*n) y
  refine ⟨b,?_⟩
  have hy : y ∈ range (gridMapOnCarpet b) := range_gridMapOnCarpet b ▸ hb
  obtain ⟨z,rfl⟩ := hy
  rw [← gridMapOnCarpet_blockConcatEquiv a b z, ← range_gridMapOnCarpet]
  exact mem_range_self z

/-- The selected prefix at the specified block depth. -/
@[expose] noncomputable def blockPrefix {n : ℕ} (k l : ℕ) (u : BlockVertex n (k+l)) : BlockVertex n k :=
  ((blockConcatEquiv n k l).symm u).1

/-- The selected suffix after the specified block depth. -/
@[expose] noncomputable def blockSuffix {n : ℕ} (k l : ℕ) (u : BlockVertex n (k+l)) : BlockVertex n l :=
  ((blockConcatEquiv n k l).symm u).2

theorem blockPrefix_concat {n k l : ℕ} (a : BlockVertex n k) (b : BlockVertex n l) :
    blockPrefix k l (blockConcatEquiv n k l (a,b)) = a := by
  simp only [blockPrefix, Equiv.symm_apply_apply]

theorem blockSuffix_concat {n k l : ℕ} (a : BlockVertex n k) (b : BlockVertex n l) :
    blockSuffix k l (blockConcatEquiv n k l (a,b)) = b := by
  simp only [blockSuffix, Equiv.symm_apply_apply]

theorem blockConcat_prefix_suffix {n k l : ℕ} (a : BlockVertex n (k+l)) :
    blockConcatEquiv n k l (blockPrefix k l a,blockSuffix k l a) = a :=
  (blockConcatEquiv n k l).apply_symm_apply a

end AttainmentCarpet
