module

public import AttainmentCarpet.ContinuumLimits
import Mathlib.Topology.Separation.Regular

/-!
# Stopping a continuum at a sphere

In the compact intersection with a closed ball, the component of the
center reaches the sphere if the original continuum leaves that ball.
-/

public section

open Set

namespace AttainmentCarpet

theorem exists_local_continuum_reaching_sphere {X : Type*} [MetricSpace X]
    {C : Set X} (hC : IsCompact C) (hconn : IsPreconnected C)
    {x y : X} (hx : x ∈ C) (hy : y ∈ C) {r : ℝ} (hr : 0 < r) (hyout : r < dist y x) :
    ∃ D : Set X, IsCompact D ∧ IsPreconnected D ∧ x ∈ D ∧
      D ⊆ C ∩ Metric.closedBall x r ∧ (D ∩ Metric.sphere x r).Nonempty := by
  let F := C ∩ Metric.closedBall x r
  let : CompactSpace F := isCompact_iff_compactSpace.mp (hC.inter_right Metric.isClosed_closedBall)
  let x₀ : F := ⟨x,hx,Metric.mem_closedBall_self hr.le⟩
  let K := connectedComponent x₀
  let D := Subtype.val '' K
  refine ⟨D,isClosed_connectedComponent.isCompact.image continuous_subtypeVal,
    isPreconnected_connectedComponent.image _ continuous_subtypeVal.continuousOn,
    ⟨x₀,mem_connectedComponent,rfl⟩,fun z hz ↦ ?_,?_⟩
  · obtain ⟨u,_,rfl⟩ := hz
    exact u.property
  by_contra hn
  let B : Set F := Subtype.val ⁻¹' Metric.ball x r
  have hB : IsOpen B := Metric.isOpen_ball.preimage continuous_subtypeVal
  have hKB : K ⊆ B := by
    intro u hu
    exact Metric.mem_ball.mpr (lt_of_le_of_ne (Metric.mem_closedBall.mp u.property.2)
      (fun he ↦ hn ⟨u.val,⟨u,hu,rfl⟩,Metric.mem_sphere.mpr he⟩))
  let I := {s : Set F // IsClopen s ∧ x₀ ∈ s}
  have hcl := hB.isClosed_compl.isCompact.inter_iInter_nonempty (fun s : I ↦ s.val)
    (fun s ↦ s.property.1.1)
  have hdis : Disjoint Bᶜ (⋂ s : I, s.val) := by
    rw [← connectedComponent_eq_iInter_isClopen x₀]
    exact disjoint_compl_left_iff_subset.mpr hKB
  obtain ⟨s,hs⟩ : ∃ s : Finset I, ¬ (Bᶜ ∩ ⋂ t ∈ s, t.val).Nonempty := by
    by_contra! h
    exact (Set.not_disjoint_iff_nonempty_inter.mpr (hcl h)) hdis
  let V := ⋂ t ∈ s, t.val
  have hV : IsClopen V := isClopen_biInter_finset fun t _ ↦ t.property.1
  have hxV : x₀ ∈ V := mem_iInter₂.mpr fun t _ ↦ t.property.2
  have hVB : V ⊆ B := fun z hz ↦ by
    by_contra hz'
    exact hs ⟨z,hz',hz⟩
  obtain ⟨U,hU,hUV⟩ := isOpen_induced_iff.mp hV.2
  let W := Subtype.val '' V
  have hW : IsClosed W := (hV.1.isCompact.image continuous_subtypeVal).isClosed
  have hW' : W = C ∩ (U ∩ Metric.ball x r) := by
    ext z
    constructor
    · rintro ⟨u,hu,rfl⟩
      have huU : u ∈ Subtype.val ⁻¹' U := hUV.symm ▸ hu
      exact ⟨u.property.1,huU,hVB hu⟩
    · rintro ⟨hz,hU',hb⟩
      let u : F := ⟨z,hz,Metric.ball_subset_closedBall hb⟩
      exact ⟨u,hUV ▸ hU',rfl⟩
  have hZW : C ⊆ (U ∩ Metric.ball x r) ∪ Wᶜ := by
    intro z hz
    by_cases hzW : z ∈ W
    · exact Or.inl (hW' ▸ hzW).2
    · exact Or.inr hzW
  have hxin : x ∈ U ∩ Metric.ball x r := (hW' ▸ (show x ∈ W from ⟨x₀,hxV,rfl⟩)).2
  have hyn : y ∉ W := fun hyW ↦ hyout.not_ge (Metric.mem_ball.mp (hW' ▸ hyW).2.2).le
  obtain ⟨z,hz,hzU,hzW⟩ := hconn _ _ (hU.inter Metric.isOpen_ball) hW.isOpen_compl hZW
    ⟨x,hx,hxin⟩ ⟨y,hy,hyn⟩
  exact hzW (hW'.symm ▸ ⟨hz,hzU⟩)

end AttainmentCarpet
