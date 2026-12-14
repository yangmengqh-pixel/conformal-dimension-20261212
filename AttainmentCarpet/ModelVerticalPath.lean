module

public import AttainmentCarpet.SubcellInteriorFaces
public import AttainmentCarpet.NormalizedVerticalPath

/-!
# Restricting a slice path to a buffered model

An original edge in the model has a unique model edge label. Interior
dual faces also have unique model labels, so adjacent slice steps retain
their shared face after restriction.
-/

public section

open Set Function

namespace AttainmentCarpet

theorem exists_model_path_of_interior_whole_path {k m N : ℕ} (A : Vertex k) (hN : 0 < N)
    (e : Fin N ↪ ↥(edges (k+m))) (f : ℕ → GridFace (k+m))
    (hpath : ∀ i : Fin N,
      ({leftFace (e i).val,rightFace (e i).val} : Set (GridFace (k+m))) = {f i.val,f (i.val+1)})
    (hmodel : ∀ i, ∃ d : ↥(edges m), subcellEdge A d = e i ∧
      (leftCorner d.val).StrictInterior ∧ (rightCorner d.val).StrictInterior) :
    ∃ (d : Fin N ↪ ↥(edges m)) (g : ℕ → GridFace m),
      (∀ i, subcellEdge A (d i) = e i) ∧ (∀ j ≤ N, subcellFace A (g j) = f j) ∧
      ∀ i : Fin N, ({leftFace (d i).val,rightFace (d i).val} : Set (GridFace m)) =
        {g i.val,g (i.val+1)} := by
  classical
  choose d hd hl hr using hmodel
  have hdi : Injective d := fun i j he ↦ e.injective ((hd i).symm.trans (congrArg (subcellEdge A) he |>.trans (hd j)))
  have hpair (i : Fin N) :
      ({subcellFace A (leftFace (d i).val),subcellFace A (rightFace (d i).val)} : Set (GridFace (k+m))) =
        {f i.val,f (i.val+1)} := by
    rw [subcellFace_leftFace,subcellFace_rightFace,hd]
    exact hpath i
  have hpre (j : ℕ) (hj : j ≤ N) : ∃ g : GridFace m, subcellFace A g = f j := by
    have hmem {i : Fin N} {z : GridFace (k+m)} (hz : z ∈ ({f i.val,f (i.val+1)} : Set (GridFace (k+m)))) :
        ∃ g : GridFace m, subcellFace A g = z := by
      rw [← hpair i,mem_insert_iff,mem_singleton_iff] at hz
      exact hz.elim (fun h ↦ ⟨_,h.symm⟩) (fun h ↦ ⟨_,h.symm⟩)
    by_cases h : j < N
    · exact hmem (i := ⟨j,h⟩) (mem_insert _ _)
    have he : N-1+1 = j := by omega
    let i : Fin N := ⟨N-1,Nat.sub_lt hN Nat.one_pos⟩
    have hw : f j ∈ ({f i.val,f (i.val+1)} : Set (GridFace (k+m))) :=
      mem_insert_of_mem _ (mem_singleton_iff.mpr (congrArg f he).symm)
    exact hmem hw
  let g (j : ℕ) : GridFace m := if hj : j ≤ N then (hpre j hj).choose else
    Quot.mk _ ⟨(0,0),Nat.zero_le _,Nat.zero_le _⟩
  have hg (j : ℕ) (hj : j ≤ N) : subcellFace A (g j) = f j := by
    unfold g
    rw [dite_eq_left hj]
    exact (hpre j hj).choose_spec
  refine ⟨⟨d,hdi⟩,g,hd,hg,?_⟩
  intro i
  have hp := hpair i
  rw [← hg _ i.isLt.le,← hg _ i.isLt] at hp
  apply pair_eq_pair_iff.mpr
  rcases pair_eq_pair_iff.mp hp with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact Or.inl ⟨eq_of_subcellFace_eq_of_strictInterior A (hl i) h₁,
      eq_of_subcellFace_eq_of_strictInterior A (hr i) h₂⟩
  · exact Or.inr ⟨eq_of_subcellFace_eq_of_strictInterior A (hl i) h₁,
      eq_of_subcellFace_eq_of_strictInterior A (hr i) h₂⟩

end AttainmentCarpet
