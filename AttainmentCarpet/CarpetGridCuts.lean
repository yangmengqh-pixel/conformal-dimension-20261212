module

public import AttainmentCarpet.FiniteTreeCosts
public import AttainmentCarpet.FoldedFineEdges
public import AttainmentCarpet.SubcellIncidence

/-!
# Mixed-depth covers of a full generation

A horizon cost is realized by a finite collection of ancestor cells.
Every deeper vertex has a prefix in the collection, including when
the horizon was reached on branches of different lengths.
-/

public section

open Set Finset
open scoped BigOperators

namespace AttainmentCarpet

/-- A retained grid vertex with its depth. -/
abbrev CarpetGridNode := Σ k : ℕ, Vertex k

@[expose] def IsGridAncestor {k n : ℕ} (a : Vertex k) (v : Vertex n) : Prop :=
  k ≤ n ∧ ∀ j, gridIndex v j / 3 ^ (n-k) = gridIndex a j

theorem IsGridAncestor.refl {n : ℕ} (a : Vertex n) : IsGridAncestor a a :=
  ⟨le_rfl,fun _ ↦ by simp⟩

theorem IsGridAncestor.trans {k l n : ℕ} {a : Vertex k} {b : Vertex l} {c : Vertex n}
    (hab : IsGridAncestor a b) (hbc : IsGridAncestor b c) : IsGridAncestor a c := by
  refine ⟨hab.1.trans hbc.1,fun j ↦ ?_⟩
  have he : n-k = (n-l)+(l-k) := by have := hab.1; have := hbc.1; omega
  rw [he,pow_add,← Nat.div_div_eq_div_mul,hbc.2 j,hab.2 j]

theorem IsGridAncestor.eq_of_same_depth {n : ℕ} {a b : Vertex n}
    (hab : IsGridAncestor a b) : a = b := by
  apply eq_of_all_gridIndex_eq
  intro j
  simpa only [Nat.sub_self,pow_zero,Nat.div_one] using (hab.2 j).symm

theorem ancestor_subcell {k m : ℕ} (a : Vertex k) (b : Vertex m) :
    IsGridAncestor a (subcellVertex a b) := by
  refine ⟨Nat.le_add_right _ _,fun j ↦ ?_⟩
  rw [Nat.add_sub_cancel_left]
  exact gridIndex_subcellVertex_div _ _ j

theorem ancestor_eq_of_gridIndex {k n : ℕ} {a b : Vertex k} {v : Vertex n}
    (ha : IsGridAncestor a v) (hb : IsGridAncestor b v) : a = b :=
  eq_of_all_gridIndex_eq fun j ↦ (ha.2 j).symm.trans (hb.2 j)

theorem exists_gridAncestor_at {n k : ℕ} (h : k ≤ n) (v : Vertex n) :
    ∃ a : Vertex k, IsGridAncestor a v := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le h
  have hv := ancestor_subcell (fineBlockPrefix v) (fineBlockSuffix v)
  rw [subcellVertex_fineBlockSplit] at hv
  exact ⟨_,hv⟩

theorem IsGridAncestor.exists_subcell {k n : ℕ} {a : Vertex k} {v : Vertex n}
    (ha : IsGridAncestor a v) :
    ∃ (m : ℕ) (e : k+m = n) (b : Vertex m), v = vertexDepthEquiv e (subcellVertex a b) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le ha.1
  have hv := ancestor_subcell (fineBlockPrefix v) (fineBlockSuffix v)
  rw [subcellVertex_fineBlockSplit] at hv
  have he : fineBlockPrefix v = a := ancestor_eq_of_gridIndex hv ha
  refine ⟨m,rfl,fineBlockSuffix v,?_⟩
  rw [← he]
  exact (subcellVertex_fineBlockSplit v).symm

theorem IsGridAncestor.cell_subset {k n : ℕ} {a : Vertex k} {b : Vertex n}
    (h : IsGridAncestor a b) : gridCellInCarpet b ⊆ gridCellInCarpet a := by
  obtain ⟨m,e,v,he⟩ := h.exists_subcell
  subst n
  subst b
  exact gridCellInCarpet_subcell_subset _ _

theorem root_gridAncestor {n : ℕ} (v : Vertex n) : IsGridAncestor (cornerVertex 0) v := by
  refine ⟨Nat.zero_le _, fun j ↦ ?_⟩
  rw [Nat.sub_zero, Nat.div_eq_of_lt (gridIndex_lt_pow v j)]
  fin_cases j <;> rfl

theorem exists_gridChild_ancestor {k n : ℕ} {a : Vertex k} {v : Vertex n}
    (ha : IsGridAncestor a v) (hn : k+1 ≤ n) :
    ∃ d : Vertex 1, IsGridAncestor (subcellVertex a d) v := by
  obtain ⟨b,hb⟩ := exists_gridAncestor_at hn v
  obtain ⟨⟨a',d⟩,rfl⟩ := (subcellVertexEquiv k 1).surjective b
  have h : a' = a := ancestor_eq_of_gridIndex ((ancestor_subcell a' d).trans hb) ha
  exact ⟨d,h ▸ hb⟩

private theorem sum_biUnion_le_of_nonneg {A B : Type*} [DecidableEq B] (I : Finset A)
    (F : A → Finset B) (c : B → ℝ) (hc : ∀ b, 0 ≤ c b) :
    ∑ b ∈ I.biUnion F, c b ≤ ∑ a ∈ I, ∑ b ∈ F a, c b := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert a T ha ih =>
    rw [Finset.biUnion_insert,Finset.sum_insert ha]
    have hnon := Finset.sum_nonneg (s := F a ∩ T.biUnion F) (fun b _ ↦ hc b)
    have h := Finset.sum_union_inter (s₁ := F a) (s₂ := T.biUnion F) (f := c)
    linarith only [hnon,h,ih]

theorem exists_gridCut_of_cutCostAt {c : ∀ k, Vertex k → ℝ} (hc : ∀ k a, 0 ≤ c k a)
    (m k : ℕ) (a : Vertex k) :
    ∃ P : Finset CarpetGridNode,
      (∀ w ∈ P, w.1 ≤ k+m ∧ IsGridAncestor a w.2) ∧
      (∀ n ≥ k+m, ∀ b : Vertex n, IsGridAncestor a b →
        ∃ w ∈ P, IsGridAncestor w.2 b) ∧
      ∑ w ∈ P, c w.1 w.2 ≤ FiniteTree.cutCostAt (fun k ↦ subcellVertexEquiv k 1) c m k a := by
  classical
  induction m generalizing k with
  | zero =>
    exact ⟨{⟨k,a⟩},fun w hw ↦ (Finset.mem_singleton.mp hw).symm ▸
      ⟨le_rfl,IsGridAncestor.refl a⟩,fun _ _ b hb ↦ ⟨⟨k,a⟩,Finset.mem_singleton_self _,hb⟩,
      (Finset.sum_singleton _ _).le⟩
  | succ m ih =>
    let S := ∑ d : Vertex 1, FiniteTree.cutCostAt (fun k ↦ subcellVertexEquiv k 1) c m
      (k+1) (subcellVertex a d)
    change ∃ P : Finset CarpetGridNode, _ ∧ _ ∧ ∑ w ∈ P, c w.1 w.2 ≤ min (c k a) S
    by_cases h : c k a ≤ S
    · refine ⟨{⟨k,a⟩},fun w hw ↦ (Finset.mem_singleton.mp hw).symm ▸
        ⟨Nat.le_add_right _ _,IsGridAncestor.refl a⟩,
        fun _ _ b hb ↦ ⟨⟨k,a⟩,Finset.mem_singleton_self _,hb⟩,?_⟩
      rw [min_eq_left h,Finset.sum_singleton]
    have he (d : Vertex 1) := ih (k+1) (subcellVertex a d)
    choose P hP hcov hcost using he
    refine ⟨Finset.univ.biUnion P, ?_, ?_, ?_⟩
    · intro w hw
      obtain ⟨d,_,hd⟩ := Finset.mem_biUnion.mp hw
      exact ⟨by have := (hP d w hd).1; omega, (ancestor_subcell a d).trans (hP d w hd).2⟩
    · intro n hn b hb
      obtain ⟨d,hd⟩ := exists_gridChild_ancestor hb (by omega)
      obtain ⟨w,hw,hwb⟩ := hcov d n (by omega) b hd
      exact ⟨w, Finset.mem_biUnion.mpr ⟨d,Finset.mem_univ _,hw⟩,hwb⟩
    · rw [min_eq_right (le_of_not_ge h)]
      exact (sum_biUnion_le_of_nonneg _ P (fun w ↦ c w.1 w.2) (fun w ↦ hc _ _)).trans
        (Finset.sum_le_sum fun d _ ↦ hcost d)

end AttainmentCarpet
