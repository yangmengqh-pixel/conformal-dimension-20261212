module

public import Mathlib.Topology.MetricSpace.Closeds
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.Sequences

/-!
# A limit of compact preconnected approximate sublevels

Vietoris convergence preserves preconnectedness of compact sets,
containment of the starting point and contact with a closed boundary.
-/

public section

open Set Filter TopologicalSpace
open scoped Topology

namespace AttainmentCarpet

theorem isPreconnected_of_tendsto_nonemptyCompacts {X : Type*} [MetricSpace X]
    {ι : Type*} {l : Filter ι} [l.NeBot] {K : ι → NonemptyCompacts X} {L : NonemptyCompacts X}
    (hK : Tendsto K l (𝓝 L)) (hconn : ∀ᶠ i in l, IsPreconnected (K i : Set X)) :
    IsPreconnected (L : Set X) := by
  intro U V hU hV hcover hLU hLV
  by_contra hnone
  let C := (L : Set X)
  have hdis : Disjoint (C ∩ U) (C ∩ V) :=
    Set.disjoint_left.mpr fun x hx hy ↦ hnone ⟨x,hx.1,hx.2,hy.2⟩
  have hEqU : C ∩ U = C ∩ Vᶜ := by
    ext x
    exact ⟨fun hx ↦ ⟨hx.1,fun hv ↦ hnone ⟨x,hx.1,hx.2,hv⟩⟩,
      fun hx ↦ ⟨hx.1,(hcover hx.1).resolve_right hx.2⟩⟩
  have hEqV : C ∩ V = C ∩ Uᶜ := by
    ext x
    exact ⟨fun hx ↦ ⟨hx.1,fun hu ↦ hnone ⟨x,hx.1,hu,hx.2⟩⟩,
      fun hx ↦ ⟨hx.1,(hcover hx.1).resolve_left hx.2⟩⟩
  obtain ⟨A,B,hA,hB,hCA,hCB,hAB⟩ := normal_separation
    (hEqU.symm ▸ L.isCompact.isClosed.sdiff hV) (hEqV.symm ▸ L.isCompact.isClosed.sdiff hU) hdis
  have hC : C ⊆ A ∪ B := by
    intro x hx
    rcases hcover hx with hu | hv
    · exact Or.inl (hCA ⟨hx,hu⟩)
    · exact Or.inr (hCB ⟨hx,hv⟩)
  have hA' : (C ∩ A).Nonempty := by
    obtain ⟨x,hx,hu⟩ := hLU
    exact ⟨x,hx,hCA ⟨hx,hu⟩⟩
  have hB' : (C ∩ B).Nonempty := by
    obtain ⟨x,hx,hv⟩ := hLV
    exact ⟨x,hx,hCB ⟨hx,hv⟩⟩
  have hs : ∀ᶠ i in l, (K i : Set X) ⊆ A ∪ B :=
    hK.eventually ((NonemptyCompacts.isOpen_subsets_of_isOpen (hA.union hB)).mem_nhds hC)
  have ha : ∀ᶠ i in l, ((K i : Set X) ∩ A).Nonempty :=
    hK.eventually ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hA).mem_nhds hA')
  have hb : ∀ᶠ i in l, ((K i : Set X) ∩ B).Nonempty :=
    hK.eventually ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hB).mem_nhds hB')
  obtain ⟨i,hi,hcover,hmeetA,hmeetB⟩ := (hconn.and (hs.and (ha.and hb))).exists
  obtain ⟨x,_,hxA,hxB⟩ := hi A B hA hB hcover hmeetA hmeetB
  exact Set.disjoint_left.mp hAB hxA hxB

theorem exists_continuum_of_approximate_sublevels {X : Type*} [MetricSpace X] [CompactSpace X]
    (B : Set X) (hB : IsClosed B) (H : X → ℝ) (hH : Continuous H) (x : X)
    (hApprox : ∀ ε > (0 : ℝ), ∃ K : Set X, IsCompact K ∧ IsPreconnected K ∧ x ∈ K ∧
      (K ∩ B).Nonempty ∧ ∀ y ∈ K, H y ≤ H x+ε) :
    ∃ K : Set X, IsCompact K ∧ IsPreconnected K ∧ x ∈ K ∧
      (K ∩ B).Nonempty ∧ ∀ y ∈ K, H y ≤ H x := by
  let r (n : ℕ) := ((n : ℝ)+1)⁻¹
  have hr (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  choose K hK hconn hx hKB hbound using fun n ↦ hApprox (r n) (hr n)
  let s (n : ℕ) : NonemptyCompacts X := ⟨⟨K n,hK n⟩,⟨x,hx n⟩⟩
  obtain ⟨L,φ,hφ,hL⟩ := CompactSpace.tendsto_subseq s
  have hpre : IsPreconnected (L : Set X) :=
    isPreconnected_of_tendsto_nonemptyCompacts hL (.of_forall fun j ↦ hconn (φ j))
  refine ⟨L,L.isCompact,hpre,?_,?_,?_⟩
  · by_contra hxL
    have hsub : (L : Set X) ⊆ {x}ᶜ := fun _ hy he ↦ hxL (he ▸ hy)
    have he := hL.eventually ((NonemptyCompacts.isOpen_subsets_of_isOpen isClosed_singleton.isOpen_compl).mem_nhds hsub)
    obtain ⟨j,hj⟩ := he.exists
    exact hj (hx (φ j)) rfl
  · by_contra hLB
    have hsub : (L : Set X) ⊆ Bᶜ := fun y hy hb ↦ hLB ⟨y,hy,hb⟩
    have he := hL.eventually ((NonemptyCompacts.isOpen_subsets_of_isOpen hB.isOpen_compl).mem_nhds hsub)
    obtain ⟨j,hj⟩ := he.exists
    obtain ⟨y,hy,hb⟩ := hKB (φ j)
    exact hj hy hb
  · intro y hy
    by_contra! hlt
    let ε := (H y - H x)/2
    have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
    let U := {z | H x+ε < H z}
    have hU : IsOpen U := isOpen_lt continuous_const hH
    have hyU : y ∈ U := by change H x+ε < H y; dsimp [ε]; linarith only [hlt]
    have he := hL.eventually ((NonemptyCompacts.isOpen_inter_nonempty_of_isOpen hU).mem_nhds
      (show ((L : Set X) ∩ U).Nonempty from ⟨y,hy,hyU⟩))
    have hsmall : ∀ᶠ n in atTop, r n < ε := by
      obtain ⟨N,hN⟩ := exists_nat_gt ε⁻¹
      filter_upwards [eventually_ge_atTop N] with n hn
      have h := hN.trans_le (Nat.cast_le.mpr hn)
      exact (inv_lt_comm₀ (by positivity : 0 < (n : ℝ)+1) hε).mpr (by linarith only [h])
    obtain ⟨j,hj,hj'⟩ := (he.and (hφ.tendsto_atTop.eventually hsmall)).exists
    obtain ⟨z,hz,hzU⟩ := hj
    exact hzU.not_ge ((hbound (φ j) z hz).trans (add_le_add le_rfl hj'.le))

end AttainmentCarpet
