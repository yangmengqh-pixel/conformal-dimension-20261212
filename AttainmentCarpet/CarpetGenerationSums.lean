module

public import AttainmentCarpet.CarpetGridCuts
public import AttainmentCarpet.BlockWeights
public import AttainmentCarpet.AdditiveCellMasses

/-!
# Generation sums and block addresses

Refining by one generation replaces each summand by the sum of its
children. This tracks a single local loss in the difference between
the root mass and the mass at a later generation.
-/

public section

open scoped BigOperators

namespace AttainmentCarpet

theorem subcellVertex_corner_zero_left {n : ℕ} (a : Vertex n) :
    vertexDepthEquiv (Nat.zero_add n) (subcellVertex (cornerVertex 0) a) = a := by
  apply eq_of_all_gridIndex_eq
  intro j
  have h : gridIndex (cornerVertex 0) j = 0 := by fin_cases j <;> rfl
  rw [gridIndex_vertexDepthEquiv,gridIndex_subcellVertex,h,mul_zero,zero_add]

theorem blockChildEquiv_one_cast (k : ℕ) (u : BlockVertex 1 k) (v : Vertex 1) :
    vertexDepthEquiv (Nat.mul_one (k+1)) (blockChildEquiv 1 k (u,v)) =
      subcellVertex (vertexDepthEquiv (Nat.mul_one k) u) v := by
  apply eq_of_all_gridIndex_eq
  intro j
  rw [gridIndex_vertexDepthEquiv,gridIndex_blockChildEquiv,gridIndex_subcellVertex,
    gridIndex_vertexDepthEquiv]

theorem blockVertex_zero_unique (n : ℕ) (u v : BlockVertex n 0) : u = v := by
  apply (vertexDepthEquiv (Nat.zero_mul n)).injective
  apply eq_of_all_gridIndex_eq
  intro j
  have hu := gridIndex_lt_pow (vertexDepthEquiv (Nat.zero_mul n) u) j
  have hv := gridIndex_lt_pow (vertexDepthEquiv (Nat.zero_mul n) v) j
  rw [pow_zero] at hu hv
  omega

theorem sum_grid_children {k : ℕ} (W : Vertex (k+1) → ℝ) :
    (∑ u : Vertex (k+1), W u) =
      ∑ a : Vertex k, ∑ b : Vertex 1, W (subcellVertex a b) := by
  have h := (Equiv.sum_comp (subcellVertexEquiv k 1) W).symm
  rw [Fintype.sum_prod_type] at h
  exact h

theorem grid_generationSum_mono (W : ∀ k, Vertex k → ℝ)
    (hW : ∀ k a, W k a ≤ ∑ b : Vertex 1, W (k+1) (subcellVertex a b)) :
    Monotone (fun k ↦ ∑ a : Vertex k, W k a) := by
  apply monotone_nat_of_le_succ
  intro k
  rw [sum_grid_children]
  exact Finset.sum_le_sum fun a _ ↦ hW k a

theorem grid_localLoss_le_total (W : ∀ k, Vertex k → ℝ)
    (hW : ∀ k a, W k a ≤ ∑ b : Vertex 1, W (k+1) (subcellVertex a b))
    (N k : ℕ) (hk : k < N) (a : Vertex k) :
    (∑ b : Vertex 1, W (k+1) (subcellVertex a b)) - W k a ≤
      (∑ b : Vertex N, W N b) - W 0 (cornerVertex 0) := by
  have h := Finset.single_le_sum (s := (Finset.univ : Finset (Vertex k)))
    (f := fun a ↦ (∑ b : Vertex 1, W (k+1) (subcellVertex a b))-W k a)
    (fun a _ ↦ sub_nonneg.mpr (hW k a)) (Finset.mem_univ a)
  rw [Finset.sum_sub_distrib,← sum_grid_children] at h
  have h₁ := grid_generationSum_mono W hW (show k+1 ≤ N by omega)
  have h₀ := grid_generationSum_mono W hW (Nat.zero_le k)
  have hroot (v : Vertex 0) : v = cornerVertex 0 := by
    apply eq_of_all_gridIndex_eq
    intro j
    have hv := gridIndex_lt_pow v j
    have h₀' := gridIndex_lt_pow (cornerVertex 0) j
    rw [pow_zero] at hv h₀'
    omega
  have hu : (Finset.univ : Finset (Vertex 0)) = {cornerVertex 0} := by
    classical
    ext v
    simp [hroot v]
  dsimp only at h₀ h₁
  rw [hu,Finset.sum_singleton] at h₀
  linarith only [h,h₁,h₀]

namespace AdditiveCellMasses

/-- Turn an additive assignment on all generations into one on single-digit blocks. -/
@[expose] noncomputable def ofGrid (W : ∀ k, Vertex k → ℝ) (hW : ∀ k a, 0 ≤ W k a)
    (hroot : ∀ a, W 0 a = 1)
    (hadd : ∀ k a, (∑ b : Vertex 1, W (k+1) (subcellVertex a b)) = W k a) :
    AdditiveCellMasses 1 where
  mass k a := W k (vertexDepthEquiv (Nat.mul_one k) a)
  nonneg k a := hW _ _
  root a := hroot _
  split k a := by simp only [blockChildEquiv_one_cast,hadd]

/-- The probability assignment obtained by distributing mass in proportion to weights. -/
@[expose] noncomputable def ofPositiveWeights {n : ℕ} (W : ∀ k, BlockVertex n k → ℝ)
    (hW : ∀ k a, 0 < W k a) : AdditiveCellMasses n where
  mass := FiniteTree.splitMass (blockChildEquiv n) W
  nonneg := FiniteTree.splitMass_nonneg _ (fun k a ↦ (hW k a).le)
  root _ := rfl
  split := by
    let : Nonempty (Vertex n) := ⟨cornerVertex n⟩
    exact FiniteTree.splitMass_sum_children _ hW

end AdditiveCellMasses

end AttainmentCarpet
