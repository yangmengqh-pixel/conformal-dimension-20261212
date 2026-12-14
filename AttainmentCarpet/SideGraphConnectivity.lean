module

public import AttainmentCarpet.VertexModulus
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Tactic.NormNum

/-!
# Connectivity of the retained-square graph

Each child block is an eight-cycle. Neighboring blocks can be joined through
their complete bottom rows or left columns. This matches the base-three
description of vertices at every depth.
-/

public section

open SimpleGraph

namespace AttainmentCarpet

theorem grid_width_pos (n : ℕ) : 0 < (3 : ℕ) ^ n := pow_pos (by decide) _

/-- The retained square at the lower-left corner. -/
@[expose] def cornerVertex (n : ℕ) : Vertex n :=
  ⟨(⟨0, grid_width_pos n⟩, ⟨0, grid_width_pos n⟩), fun _ h ↦ by
    simpa only [Nat.zero_div, Nat.zero_mod, Nat.zero_ne_one] using h.2⟩

theorem div_three_lt_width {n r : ℕ} (hr : r < 3 ^ (n + 1)) : r / 3 < 3 ^ n := by
  apply (Nat.div_lt_iff_lt_mul (by decide)).mpr
  simpa only [pow_succ] using hr

/-- The parent block obtained by dropping the last base-three digit. -/
@[expose] def parentVertex {n : ℕ} (a : Vertex (n + 1)) : Vertex n :=
  ⟨(⟨a.val.1.val / 3, div_three_lt_width a.val.1.isLt⟩,
    ⟨a.val.2.val / 3, div_three_lt_width a.val.2.isLt⟩), fun k ↦ by
      change ¬ (a.val.1.val / 3 / 3 ^ k.val % 3 = 1 ∧ a.val.2.val / 3 / 3 ^ k.val % 3 = 1)
      simp only [Nat.div_div_eq_div_mul, ← pow_succ']
      exact a.property k.succ⟩

/-- The final digit of a fine vertex, as a vertex of the eight-cycle. -/
@[expose] def finalDigit {n : ℕ} (a : Vertex (n + 1)) : Vertex 1 :=
  ⟨(⟨a.val.1.val % 3, Nat.mod_lt _ (by decide)⟩,
    ⟨a.val.2.val % 3, Nat.mod_lt _ (by decide)⟩), fun k ↦ by
      have hk : k.val = 0 := by omega
      simpa only [hk, Fin.val_zero, pow_zero, Nat.div_one, Nat.mod_mod] using
        a.property (0 : Fin (n + 1))⟩

theorem append_digit_lt_width {n r d : ℕ} (hr : r < 3 ^ n) (hd : d < 3) :
    3 * r + d < 3 ^ (n + 1) := by
  rw [pow_succ']
  omega

theorem div_three_append_digit (r d : ℕ) (hd : d < 3) : (3 * r + d) / 3 = r := by omega

/-- Append a retained digit to a retained square. -/
@[expose] def childVertex {n : ℕ} (a : Vertex n) (d : Vertex 1) : Vertex (n + 1) :=
  ⟨(⟨3 * a.val.1.val + d.val.1.val, append_digit_lt_width a.val.1.isLt d.val.1.isLt⟩,
    ⟨3 * a.val.2.val + d.val.2.val, append_digit_lt_width a.val.2.isLt d.val.2.isLt⟩), by
    apply Fin.cases
    · have h := d.property (0 : Fin 1)
      simp only [Fin.val_zero, pow_zero, Nat.div_one, Nat.mul_add_mod] at h ⊢
      exact h
    · intro k
      simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul,
        div_three_append_digit a.val.1.val d.val.1.val d.val.1.isLt,
        div_three_append_digit a.val.2.val d.val.2.val d.val.2.isLt]
      exact a.property k⟩

theorem childVertex_parent_finalDigit {n : ℕ} (a : Vertex (n + 1)) :
    childVertex (parentVertex a) (finalDigit a) = a := by
  apply Subtype.ext
  exact Prod.ext (Fin.ext (Nat.div_add_mod _ _)) (Fin.ext (Nat.div_add_mod _ _))

@[simp] theorem parentVertex_childVertex {n : ℕ} (a : Vertex n) (d : Vertex 1) :
    parentVertex (childVertex a d) = a := by
  apply Subtype.ext
  exact Prod.ext (Fin.ext (div_three_append_digit _ _ d.val.1.isLt))
    (Fin.ext (div_three_append_digit _ _ d.val.2.isLt))

@[simp] theorem finalDigit_childVertex {n : ℕ} (a : Vertex n) (d : Vertex 1) :
    finalDigit (childVertex a d) = d := by
  apply Subtype.ext
  apply Prod.ext <;> apply Fin.ext
  · exact (Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt d.val.1.isLt)
  · exact (Nat.mul_add_mod _ _ _).trans (Nat.mod_eq_of_lt d.val.2.isLt)

private theorem child_sideEdge {n : ℕ} (a : Vertex n) {d e : Vertex 1}
    (h : IsSideEdge d e) : IsSideEdge (childVertex a d) (childVertex a e) := by
  rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact Or.inl ⟨by dsimp only [childVertex]; omega, Fin.ext (by simp only [childVertex, hy])⟩
  · exact Or.inr ⟨by dsimp only [childVertex]; omega, Fin.ext (by simp only [childVertex, hx])⟩

private def childHom {n : ℕ} (a : Vertex n) : sideGraph 1 →g sideGraph (n + 1) where
  toFun := childVertex a
  map_rel' := fun {d e} h ↦ by
    have h' : IsSideEdge d e ∨ IsSideEdge e d := h
    exact h'.imp (child_sideEdge a) (child_sideEdge a)

instance (n : ℕ) : DecidableRel (sideGraph n).Adj :=
  fun a b ↦ inferInstanceAs (Decidable (IsSideEdge a b ∨ IsSideEdge b a))

private theorem sideGraph_one_connected : (sideGraph 1).Connected := by decide

private def eastDigit : Vertex 1 := ⟨(2, 0), by decide⟩
private def northDigit : Vertex 1 := ⟨(0, 2), by decide⟩

private theorem anchor_reachable_of_adj {n : ℕ} {a b : Vertex n} (hab : (sideGraph n).Adj a b) :
    (sideGraph (n + 1)).Reachable (childVertex a (cornerVertex 1))
      (childVertex b (cornerVertex 1)) := by
  have forward {a b : Vertex n} (h : IsSideEdge a b) :
      (sideGraph (n + 1)).Reachable (childVertex a (cornerVertex 1))
        (childVertex b (cornerVertex 1)) := by
    rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · refine ((sideGraph_one_connected (cornerVertex 1) eastDigit).map (childHom a)).trans ?_
      apply Adj.reachable
      change (sideGraph (n + 1)).Adj (childVertex a eastDigit) (childVertex b (cornerVertex 1))
      refine Or.inl (Or.inl ⟨?_, ?_⟩)
      · dsimp [childVertex, cornerVertex, eastDigit]
        omega
      · apply Fin.ext
        simp only [childVertex, eastDigit, cornerVertex, hy, Fin.val_zero]
    · refine ((sideGraph_one_connected (cornerVertex 1) northDigit).map (childHom a)).trans ?_
      apply Adj.reachable
      change (sideGraph (n + 1)).Adj (childVertex a northDigit) (childVertex b (cornerVertex 1))
      refine Or.inl (Or.inr ⟨?_, ?_⟩)
      · dsimp [childVertex, cornerVertex, northDigit]
        omega
      · apply Fin.ext
        simp only [childVertex, northDigit, cornerVertex, hx, Fin.val_zero]
  have h : IsSideEdge a b ∨ IsSideEdge b a := hab
  exact h.elim forward (fun hba ↦ (forward hba).symm)

/-- The side-adjacency graph is connected at every depth. -/
theorem sideGraph_connected (n : ℕ) : (sideGraph n).Connected := by
  induction n with
  | zero => decide
  | succ n ih =>
    let : Nonempty (Vertex (n + 1)) := ⟨cornerVertex (n + 1)⟩
    refine ⟨?_⟩
    intro a b
    obtain ⟨w⟩ := ih (parentVertex a) (parentVertex b)
    have hanchor {u v : Vertex n} (w : (sideGraph n).Walk u v) :
        (sideGraph (n + 1)).Reachable (childVertex u (cornerVertex 1))
          (childVertex v (cornerVertex 1)) := by
      induction w with
      | nil => exact Reachable.refl _
      | cons h _ ih => exact (anchor_reachable_of_adj h).trans ih
    have ha := (sideGraph_one_connected (finalDigit a) (cornerVertex 1)).map
      (childHom (parentVertex a))
    have hb := (sideGraph_one_connected (cornerVertex 1) (finalDigit b)).map
      (childHom (parentVertex b))
    have h := ha.trans ((hanchor w).trans hb)
    change (sideGraph (n + 1)).Reachable (childVertex (parentVertex a) (finalDigit a))
      (childVertex (parentVertex b) (finalDigit b)) at h
    simpa only [childVertex_parent_finalDigit] using h

private def northeastDigit : Vertex 1 := ⟨(2, 2), by decide⟩

private theorem sideGraph_one_connected_delete (f : Vertex 1) :
    ((sideGraph 1).induce {x | x ≠ f}).Connected := by
  revert f
  decide

private theorem two_child_connectors {n : ℕ} {a b : Vertex n} (hab : (sideGraph n).Adj a b) :
    ∃ d₀ d₁ e₀ e₁ : Vertex 1, d₀ ≠ d₁ ∧ e₀ ≠ e₁ ∧
      (sideGraph (n + 1)).Adj (childVertex a d₀) (childVertex b e₀) ∧
      (sideGraph (n + 1)).Adj (childVertex a d₁) (childVertex b e₁) := by
  have forward {a b : Vertex n} (h : IsSideEdge a b) :
      ∃ d₀ d₁ e₀ e₁ : Vertex 1, d₀ ≠ d₁ ∧ e₀ ≠ e₁ ∧
        (sideGraph (n + 1)).Adj (childVertex a d₀) (childVertex b e₀) ∧
        (sideGraph (n + 1)).Adj (childVertex a d₁) (childVertex b e₁) := by
    rcases h with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · refine ⟨eastDigit, northeastDigit, cornerVertex 1, northDigit, by decide, by decide, ?_, ?_⟩
      all_goals
        refine Or.inl (Or.inl ⟨?_, ?_⟩)
        · dsimp [childVertex, cornerVertex, eastDigit, northDigit, northeastDigit]
          omega
        · apply Fin.ext
          simp only [childVertex, cornerVertex, eastDigit, northDigit, northeastDigit, hy,
            Fin.val_zero]
    · refine ⟨northDigit, northeastDigit, cornerVertex 1, eastDigit, by decide, by decide, ?_, ?_⟩
      all_goals
        refine Or.inl (Or.inr ⟨?_, ?_⟩)
        · dsimp [childVertex, cornerVertex, eastDigit, northDigit, northeastDigit]
          omega
        · apply Fin.ext
          simp only [childVertex, cornerVertex, eastDigit, northDigit, northeastDigit, hx,
            Fin.val_zero]
  rcases (show IsSideEdge a b ∨ IsSideEdge b a from hab) with h | h
  · exact forward h
  · obtain ⟨d₀, d₁, e₀, e₁, hd, he, h₀, h₁⟩ := forward h
    exact ⟨e₀, e₁, d₀, d₁, he, hd, h₀.symm, h₁.symm⟩

private theorem child_connector_avoiding {n : ℕ} {a b : Vertex n} (hab : (sideGraph n).Adj a b)
    (f : Vertex (n + 1)) :
    ∃ d e : Vertex 1, childVertex a d ≠ f ∧ childVertex b e ≠ f ∧
      (sideGraph (n + 1)).Adj (childVertex a d) (childVertex b e) := by
  obtain ⟨d₀, d₁, e₀, e₁, hd, he, h₀, h₁⟩ := two_child_connectors hab
  by_cases hs : childVertex a d₀ ≠ f ∧ childVertex b e₀ ≠ f
  · exact ⟨d₀, e₀, hs.1, hs.2, h₀⟩
  have hfree : childVertex a d₀ = f ∨ childVertex b e₀ = f := by
    rcases eq_or_ne (childVertex a d₀) f with h | h
    · exact Or.inl h
    · exact Or.inr (by by_contra hb; exact hs ⟨h, hb⟩)
  refine ⟨d₁, e₁, fun ha ↦ ?_, fun hb ↦ ?_, h₁⟩
  · rcases hfree with hh | hh
    · exact hd (by
        simpa only [finalDigit_childVertex] using congrArg finalDigit (hh.trans ha.symm))
    · exact hab.ne (by
        simpa only [parentVertex_childVertex] using congrArg parentVertex (ha.trans hh.symm))
  · rcases hfree with hh | hh
    · exact hab.ne (by
        simpa only [parentVertex_childVertex] using congrArg parentVertex (hh.trans hb.symm))
    · exact he (by
        simpa only [finalDigit_childVertex] using congrArg finalDigit (hh.trans hb.symm))

private theorem child_reachable_avoiding {n : ℕ} (f : Vertex (n + 1)) (a : Vertex n)
    {d e : Vertex 1} (hd : childVertex a d ≠ f) (he : childVertex a e ≠ f) :
    ((sideGraph (n + 1)).induce {v | v ≠ f}).Reachable ⟨childVertex a d, hd⟩
      ⟨childVertex a e, he⟩ := by
  by_cases h : a = parentVertex f
  · have hnot (z : Vertex 1) (hz : childVertex a z ≠ f) : z ≠ finalDigit f := by
      rintro rfl
      exact hz (h.symm ▸ childVertex_parent_finalDigit f)
    let lift : (sideGraph 1).induce {z | z ≠ finalDigit f} →g
        (sideGraph (n + 1)).induce {v | v ≠ f} :=
      { toFun := fun z ↦ ⟨childVertex a z.val, fun hz ↦ z.property (by
          simpa only [finalDigit_childVertex] using congrArg finalDigit hz)⟩
        map_rel' := (childHom a).map_adj }
    exact ((sideGraph_one_connected_delete (finalDigit f)) ⟨d, hnot d hd⟩
      ⟨e, hnot e he⟩).map lift
  · let lift : sideGraph 1 →g (sideGraph (n + 1)).induce {v | v ≠ f} :=
      { toFun := fun z ↦ ⟨childVertex a z, fun hz ↦ h (by
          simpa only [parentVertex_childVertex] using congrArg parentVertex hz)⟩
        map_rel' := (childHom a).map_adj }
    exact (sideGraph_one_connected d e).map lift

/-- In the retained-square graph at positive depth, deleting any single
vertex leaves a connected graph. -/
theorem sideGraph_connected_delete {n : ℕ} (f : Vertex (n + 1)) :
    ((sideGraph (n + 1)).induce {v | v ≠ f}).Connected := by
  let G := (sideGraph (n + 1)).induce {v | v ≠ f}
  have hlocal (a : Vertex n) : ∃ d : Vertex 1, childVertex a d ≠ f := by
    by_cases h : childVertex a (cornerVertex 1) = f
    · refine ⟨eastDigit, fun h' ↦ ?_⟩
      exact (by decide : cornerVertex 1 ≠ eastDigit)
        (by simpa only [finalDigit_childVertex] using congrArg finalDigit (h.trans h'.symm))
    · exact ⟨cornerVertex 1, h⟩
  choose d hd using hlocal
  let anchor (a : Vertex n) : {v : Vertex (n + 1) // v ≠ f} :=
    ⟨childVertex a (d a), hd a⟩
  let : Nonempty {v : Vertex (n + 1) // v ≠ f} := ⟨anchor (cornerVertex n)⟩
  refine ⟨?_⟩
  intro u v
  have step {a b : Vertex n} (hab : (sideGraph n).Adj a b) :
      G.Reachable (anchor a) (anchor b) := by
    obtain ⟨da, db, ha, hb, h⟩ := child_connector_avoiding hab f
    have h' : G.Adj ⟨childVertex a da, ha⟩ ⟨childVertex b db, hb⟩ := h
    exact (child_reachable_avoiding f a (hd a) ha).trans
      (h'.reachable.trans (child_reachable_avoiding f b hb (hd b)))
  have lift {a b : Vertex n} (w : (sideGraph n).Walk a b) :
      G.Reachable (anchor a) (anchor b) := by
    induction w with
    | nil => exact Reachable.refl _
    | cons h _ ih => exact (step h).trans ih
  obtain ⟨w⟩ := sideGraph_connected n (parentVertex u.val) (parentVertex v.val)
  have hu : childVertex (parentVertex u.val) (finalDigit u.val) ≠ f := by
    rw [childVertex_parent_finalDigit]
    exact u.property
  have hv : childVertex (parentVertex v.val) (finalDigit v.val) ≠ f := by
    rw [childVertex_parent_finalDigit]
    exact v.property
  have h := (child_reachable_avoiding f (parentVertex u.val) hu (hd _)).trans
    ((lift w).trans (child_reachable_avoiding f (parentVertex v.val) (hd _) hv))
  have hU : (⟨childVertex (parentVertex u.val) (finalDigit u.val), hu⟩ :
      {z : Vertex (n + 1) // z ≠ f}) = u :=
    Subtype.ext (childVertex_parent_finalDigit u.val)
  have hV : (⟨childVertex (parentVertex v.val) (finalDigit v.val), hv⟩ :
      {z : Vertex (n + 1) // z ≠ f}) = v :=
    Subtype.ext (childVertex_parent_finalDigit v.val)
  exact hU ▸ hV ▸ h

end AttainmentCarpet
