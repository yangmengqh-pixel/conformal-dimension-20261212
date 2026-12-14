module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Sort
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Greedy selection of disjoint enlarged cells

From a finite family with nonempty supports, select disjoint supports
in decreasing size order. Each excluded support meets a selected support
of at least its size.
-/

public section

open Finset Set

namespace AttainmentCarpet

theorem exists_pairwiseDisjoint_subcover {A B R : Type*} [DecidableEq A] [LinearOrder R]
    (P : Finset A) (S : A → Set B) (size : A → R) (hS : ∀ a ∈ P, (S a).Nonempty) :
    ∃ T : Finset A, T ⊆ P ∧ (↑T : Set A).PairwiseDisjoint S ∧
      ∀ a ∈ P, ∃ b ∈ T, size a ≤ size b ∧ (S a ∩ S b).Nonempty := by
  classical
  induction P using Finset.strongInductionOn with
  | _ P ih =>
    by_cases h : P.Nonempty
    · obtain ⟨b, hb, hmax⟩ := P.exists_max_image size h
      let Q := P.filter (fun a ↦ Disjoint (S a) (S b))
      have hbQ : b ∉ Q := fun hQ ↦
        (Finset.mem_filter.mp hQ).2.ne_of_mem (hS b hb).choose_spec
          (hS b hb).choose_spec rfl
      have hQP : Q ⊂ P := Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.filter_subset _ _,fun h ↦ hbQ (h.symm ▸ hb)⟩
      obtain ⟨T, hT, hdis, hcov⟩ := ih Q hQP
        (fun a ha ↦ hS a (hQP.subset ha))
      refine ⟨insert b T, Finset.insert_subset hb (hT.trans hQP.subset), ?_, ?_⟩
      · intro x hx y hy hxy
        have hx' : x = b ∨ x ∈ T := Finset.mem_insert.mp hx
        have hy' : y = b ∨ y ∈ T := Finset.mem_insert.mp hy
        rcases hx' with rfl | hx'
        · rcases hy' with rfl | hy'
          · exact False.elim (hxy rfl)
          · exact (Finset.mem_filter.mp (hT hy')).2.symm
        · rcases hy' with rfl | hy'
          · exact (Finset.mem_filter.mp (hT hx')).2
          · exact hdis hx' hy' hxy
      · intro x hx
        by_cases hxQ : x ∈ Q
        · obtain ⟨a, ha, hxa, hs⟩ := hcov x hxQ
          exact ⟨a, Finset.mem_insert_of_mem ha, hxa, hs⟩
        · exact ⟨b, Finset.mem_insert_self _ _, hmax x hx,
            not_disjoint_iff_nonempty_inter.mp fun h ↦ hxQ (Finset.mem_filter.mpr ⟨hx,h⟩)⟩
    · rw [Finset.not_nonempty_iff_eq_empty.mp h]
      simp

end AttainmentCarpet
