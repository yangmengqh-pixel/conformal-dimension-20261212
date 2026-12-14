module

public import AttainmentCarpet.StreamSublevelLimits
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Comparison on a region bounded by a crosscut

A strict negative sublevel cannot reach the model boundary without
meeting the frontier of an interior region. The crosscut can lie in
the filled square because only its intersection with the carpet is used.
-/

public section

open Set

namespace AttainmentCarpet

theorem nonneg_of_sublevel_reaches_boundary {X : Type*} [TopologicalSpace X]
    (H : X → ℝ) (B : Set X)
    (hpath : ∀ x, ∃ C : Set X, IsPreconnected C ∧ x ∈ C ∧ (C ∩ B).Nonempty ∧ ∀ y ∈ C, H y ≤ H x)
    {U : Set X} (hU : IsOpen U) (hUB : Disjoint U B)
    (hfr : ∀ y ∈ frontier U, 0 ≤ H y) :
    ∀ x ∈ closure U, 0 ≤ H x := by
  intro x hx
  by_cases hxU : x ∈ U
  · by_contra! hneg
    obtain ⟨C,hC,hxC,⟨y,hyC,hyB⟩,hClev⟩ := hpath x
    have hyU : y ∉ U := fun h ↦ Set.disjoint_left.mp hUB h hyB
    have hfr' : (C ∩ frontier U).Nonempty := by
      by_contra hn
      have hcover : C ⊆ U ∪ (closure U)ᶜ := by
        intro z hz
        by_cases hzU : z ∈ U
        · exact Or.inl hzU
        · exact Or.inr (fun hzcl ↦ hn ⟨z,hz,hzcl,by rw [hU.interior_eq]; exact hzU⟩)
      have hdis : Disjoint U (closure U)ᶜ :=
        Set.disjoint_left.mpr fun _ hz hzc ↦ hzc (subset_closure hz)
      rcases hC.subset_or_subset hU isClosed_closure.isOpen_compl hdis hcover with h | h
      · exact hyU (h hyC)
      · exact h hxC (subset_closure hxU)
    obtain ⟨z,hz,hzfr⟩ := hfr'
    exact ((hClev z hz).trans_lt hneg).not_ge (hfr z hzfr)
  · exact hfr x ⟨hx,by rwa [hU.interior_eq]⟩

theorem crosscut_chart_region_nonneg
    {X : Type*} [TopologicalSpace X] (π : X → ℝ × ℝ) (hπ : Continuous π)
    (H : X → ℝ) (B : Set X)
    (hpath : ∀ x, ∃ C : Set X, IsPreconnected C ∧ x ∈ C ∧ (C ∩ B).Nonempty ∧ ∀ y ∈ C, H y ≤ H x)
    (f : ℝ → ℝ) (hf : Continuous f) {η : ℝ}
    (hUB : ∀ x ∈ B, ¬ (0 < (π x).2 ∧ (π x).2 < η ∧ 0 < (π x).1 ∧ (π x).1 < f (π x).2))
    (hfr : ∀ x, 0 ≤ (π x).2 → (π x).2 ≤ η → 0 ≤ (π x).1 → (π x).1 ≤ f (π x).2 →
      ((π x).2 = 0 ∨ (π x).2 = η ∨ (π x).1 = 0 ∨ (π x).1 = f (π x).2) → 0 ≤ H x) :
    ∀ x, 0 ≤ (π x).2 → (π x).2 ≤ η → 0 ≤ (π x).1 → (π x).1 ≤ f (π x).2 → 0 ≤ H x := by
  let U := {x | 0 < (π x).2 ∧ (π x).2 < η ∧ 0 < (π x).1 ∧ (π x).1 < f (π x).2}
  let V := {x | 0 ≤ (π x).2 ∧ (π x).2 ≤ η ∧ 0 ≤ (π x).1 ∧ (π x).1 ≤ f (π x).2}
  have hfst := continuous_fst.comp hπ
  have hsnd := continuous_snd.comp hπ
  have hff := hf.comp hsnd
  have hU : IsOpen U := (isOpen_lt continuous_const hsnd).inter
    ((isOpen_lt hsnd continuous_const).inter ((isOpen_lt continuous_const hfst).inter (isOpen_lt hfst hff)))
  have hV : IsClosed V := (isClosed_le continuous_const hsnd).inter
    ((isClosed_le hsnd continuous_const).inter ((isClosed_le continuous_const hfst).inter (isClosed_le hfst hff)))
  have hcl : closure U ⊆ V := closure_minimal
    (fun _ hx ↦ ⟨hx.1.le,hx.2.1.le,hx.2.2.1.le,hx.2.2.2.le⟩) hV
  have hUB' : Disjoint U B := Set.disjoint_left.mpr fun x hx hxb ↦ hUB x hxb hx
  have hfront (x : X) (hx : x ∈ V) (hxU : x ∉ U) : 0 ≤ H x := by
    apply hfr x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    by_contra! h
    exact hxU ⟨lt_of_le_of_ne hx.1 h.1.symm,lt_of_le_of_ne hx.2.1 h.2.1,
      lt_of_le_of_ne hx.2.2.1 h.2.2.1.symm,lt_of_le_of_ne hx.2.2.2 h.2.2.2⟩
  have hcomp := nonneg_of_sublevel_reaches_boundary H B hpath hU hUB'
    (fun x hx ↦ hfront x (hcl hx.1) (by have h := hx.2; rwa [hU.interior_eq] at h))
  intro x h₀ h₁ h₂ h₃
  by_cases h : x ∈ U
  · exact hcomp x (subset_closure h)
  · exact hfront x ⟨h₀,h₁,h₂,h₃⟩ h

end AttainmentCarpet
