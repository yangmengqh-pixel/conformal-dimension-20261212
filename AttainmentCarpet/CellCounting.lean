module

public import AttainmentCarpet.SubcellEmbedding

/-!
# Exact cardinalities of retained cells and descendants

A fine address has a unique coarse prefix and a retained suffix. The
eight possible digits give the cardinality `8 ^ n`.
-/

public section

open Function Set

namespace AttainmentCarpet

theorem bijective_subcellVertex_prod (k m : ℕ) :
    Bijective (fun p : Vertex k × Vertex m ↦ subcellVertex p.1 p.2) := by
  constructor
  · intro a b h
    change subcellVertex a.1 a.2 = subcellVertex b.1 b.2 at h
    have h₁ : a.1 = b.1 := by
      by_contra hn
      exact Set.disjoint_left.mp (subcellVertex_ranges_disjoint (m := m) hn)
        ⟨a.2, rfl⟩ ⟨b.2, h.symm⟩
    have h₂ : a.2 = b.2 := injective_subcellVertex b.1 (by rwa [h₁] at h)
    exact Prod.ext h₁ h₂
  · induction m with
    | zero => intro a; exact ⟨(a, cornerVertex 0), rfl⟩
    | succ m ih =>
      intro a
      obtain ⟨⟨b, c⟩, h⟩ := ih (parentVertex a)
      change subcellVertex b c = parentVertex a at h
      refine ⟨(b, childVertex c (finalDigit a)), ?_⟩
      change subcellVertex b (childVertex c (finalDigit a)) = a
      rw [subcellVertex, parentVertex_childVertex, finalDigit_childVertex]
      change childVertex (subcellVertex b c) (finalDigit a) = a
      rw [h, childVertex_parent_finalDigit]

/-- Split a retained address exactly at the coarse depth. -/
@[expose] noncomputable def subcellVertexEquiv (k m : ℕ) : (Vertex k × Vertex m) ≃ Vertex (k + m) :=
  Equiv.ofBijective _ (bijective_subcellVertex_prod k m)

theorem subcellVertexEquiv_apply (k m : ℕ) (p : Vertex k × Vertex m) :
    subcellVertexEquiv k m p = subcellVertex p.1 p.2 := rfl

theorem card_vertex (n : ℕ) : Fintype.card (Vertex n) = 8 ^ n := by
  have h₀ : Fintype.card (Vertex 0) = 1 := by decide
  have h₁ : Fintype.card (Vertex 1) = 8 := by decide
  induction n with
  | zero => exact h₀
  | succ n ih =>
    have h := Fintype.card_congr (subcellVertexEquiv n 1)
    rw [Fintype.card_prod, ih, h₁] at h
    exact h.symm.trans (pow_succ 8 n).symm

end AttainmentCarpet
