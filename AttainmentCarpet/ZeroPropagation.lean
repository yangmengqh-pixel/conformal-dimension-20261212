module

public import AttainmentCarpet.SlitColumnZeros
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.ContinuousOn

/-!
# Propagation from a zero set with an interval of first coordinates

The local classification consists of an open patch on which the function
vanishes, or an open patch whose zeros project into a null set. The former
patches propagate through the connected domain. A compact zero set with
an interval of first coordinates forces such a patch to exist.
-/

public section

open MeasureTheory Set

namespace AttainmentCarpet

theorem zero_on_rectangle_or_null_zero_projection
    (H : ℝ × ℝ → ℝ) {a b c d : ℝ}
    (hH : ContinuousOn H (Ioo a b ×ˢ Ioo c d)) {N : Set ℝ} (hN : volume N = 0)
    (hcol : ∀ t ∈ Ioo a b, t ∉ N → ∀ u ∈ Ioo c d, ∀ v ∈ Ioo c d,
      (H (t,u) = 0 ↔ H (t,v) = 0))
    (hslit : ∀ t ∈ Ioo a b, ∃ l r s : ℝ, t ∈ Ioo l r ∧ s ∈ Ioo c d ∧
      ∀ u ∈ Ioo l r, u ∈ Ioo a b → H (u,s) = H (t,s)) :
    (∀ z ∈ Ioo a b ×ˢ Ioo c d, H z = 0) ∨
      ∀ z ∈ Ioo a b ×ˢ Ioo c d, H z = 0 → z.1 ∈ N := by
  rcases good_columns_constant_zero_type H hN hcol hslit with hZ | hP
  · left
    rintro ⟨t,s⟩ ⟨ht,hs⟩
    by_contra hn
    let V := (Ioo a b ×ˢ Ioo c d) ∩ H ⁻¹' ({0} : Set ℝ)ᶜ
    have hV : IsOpen V := hH.isOpen_inter_preimage (isOpen_Ioo.prod isOpen_Ioo)
      isClosed_singleton.isOpen_compl
    have hmem : (t,s) ∈ V := ⟨⟨ht,hs⟩, hn⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV (t,s) hmem
    obtain ⟨v, hv, hvN⟩ := exists_good_in_open_interval hN
      (show t - ε < t + ε by linarith)
    have hvball : (v,s) ∈ Metric.ball (t,s) ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_self]
      exact ⟨abs_lt.mpr ⟨by linarith [hv.1], by linarith [hv.2]⟩, hε⟩
    have h := hball hvball
    exact h.2 (hZ v h.1.1 hvN s hs)
  · right
    rintro ⟨t,s⟩ ⟨ht,hs⟩ he
    by_contra hn
    exact hP t ht hn s hs he

theorem vanishes_of_local_null_projection_or_zero {Ω : Set (ℝ × ℝ)}
    (hΩ : IsOpen Ω) (hconn : IsPreconnected Ω) {H : ℝ × ℝ → ℝ}
    (hlocal : ∀ z ∈ Ω, ∃ R : Set (ℝ × ℝ), IsOpen R ∧ z ∈ R ∧ R ⊆ Ω ∧
      ((∀ w ∈ R, H w = 0) ∨ ∃ N : Set ℝ, volume N = 0 ∧
        ∀ w ∈ R, H w = 0 → w.1 ∈ N))
    {K : Set (ℝ × ℝ)} (hK : IsCompact K) (hKΩ : K ⊆ Ω) (hKzero : ∀ z ∈ K, H z = 0)
    {a b : ℝ} (hab : a < b) (hproj : Ioo a b ⊆ Prod.fst '' K) :
    ∀ z ∈ Ω, H z = 0 := by
  classical
  let Z := interior (Ω ∩ H ⁻¹' ({0} : Set ℝ))
  have hZΩ : Z ⊆ Ω := interior_subset.trans inter_subset_left
  have hZzero (w : ℝ × ℝ) (hw : w ∈ Z) : H w = 0 := (interior_subset hw).2
  have hzeroSub (R : Set (ℝ × ℝ)) (hR : IsOpen R) (hRΩ : R ⊆ Ω)
      (hRzero : ∀ w ∈ R, H w = 0) : R ⊆ Z :=
    interior_maximal (fun w hw ↦ ⟨hRΩ hw, hRzero w hw⟩) hR
  have hnullDisjoint (R : Set (ℝ × ℝ)) (hR : IsOpen R) {N : Set ℝ} (hN : volume N = 0)
      (hn : ∀ w ∈ R, H w = 0 → w.1 ∈ N) : Disjoint R Z := by
    apply Set.disjoint_left.mpr
    intro w hw hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp (hR.inter isOpen_interior) w ⟨hw,hz⟩
    obtain ⟨t, ht, htN⟩ := exists_good_in_open_interval hN
      (show w.1 - ε < w.1 + ε by linarith)
    have htball : (t,w.2) ∈ Metric.ball w ε := by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, dist_self]
      exact ⟨abs_lt.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩, hε⟩
    have h := hball htball
    exact htN (hn (t,w.2) h.1 (hZzero _ h.2))
  have hZ : Z.Nonempty := by
    by_contra hZempty
    have hpatch (z : Ω) : ∃ (R : Set (ℝ × ℝ)) (N : Set ℝ), IsOpen R ∧ z.val ∈ R ∧
        volume N = 0 ∧ ∀ w ∈ R, H w = 0 → w.1 ∈ N := by
      obtain ⟨R, hR, hzR, hRΩ, ht⟩ := hlocal z.val z.property
      rcases ht with h | ⟨N, hN, h⟩
      · exact (hZempty ⟨z.val, hzeroSub R hR hRΩ h hzR⟩).elim
      · exact ⟨R, N, hR, hzR, hN, h⟩
    choose R N hR hzR hN hprojN using hpatch
    have hcover : K ⊆ ⋃ z : Ω, R z := fun z hz ↦
      mem_iUnion.mpr ⟨⟨z, hKΩ hz⟩, hzR ⟨z, hKΩ hz⟩⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover R hR hcover
    let N' := ⋃ i ∈ t, N i
    have hN' : volume N' = 0 :=
      (measure_biUnion_null_iff t.finite_toSet.countable).mpr (fun i _ ↦ hN i)
    obtain ⟨x, hx, hxN⟩ := exists_good_in_open_interval hN' hab
    obtain ⟨z, hz, rfl⟩ := hproj hx
    obtain ⟨i, hi, hzR⟩ := mem_iUnion₂.mp (ht hz)
    exact hxN (mem_iUnion₂.mpr ⟨i, hi, hprojN i z hzR (hKzero z hz)⟩)
  let B := Ω \ closure Z
  have hB : IsOpen B := hΩ.sdiff isClosed_closure
  have hsep : Disjoint Z B := Set.disjoint_left.mpr (fun z hz h ↦ h.2 (subset_closure hz))
  have hBoth : Ω ⊆ Z ∪ B := by
    intro z hz
    obtain ⟨R, ho, hzR, hRΩ, h⟩ := hlocal z hz
    rcases h with hn | ⟨N, hN, hn⟩
    · exact Or.inl (hzeroSub R ho hRΩ hn hzR)
    · apply Or.inr
      refine ⟨hz, fun hc ↦ ?_⟩
      obtain ⟨w, hw₁, hw₂⟩ := mem_closure_iff_nhds.mp hc R (ho.mem_nhds hzR)
      exact Set.disjoint_left.mp (hnullDisjoint R ho hN hn) hw₁ hw₂
  rcases hconn.subset_or_subset isOpen_interior hB hsep hBoth with h | h
  · exact fun z hz ↦ hZzero z (h hz)
  · obtain ⟨z,hz⟩ := hZ
    exact (Set.disjoint_left.mp hsep hz (h (hZΩ hz))).elim

end AttainmentCarpet
