module

public import AttainmentCarpet.NormalizedCells
public import AttainmentCarpet.SideGraphConnectivity
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Topology.Separation.Regular

/-!
# Connectedness of the carpet and each retained compact cell

The retained square graph connects every closed stage. The stages are
nested compact sets, and a separation of their intersection would give
a separation of a sufficiently late stage.
-/

public section

open Set Relation
open scoped Topology

namespace AttainmentCarpet

private theorem unitSquare_preconnected : IsPreconnected (stage 0) := by
  apply Convex.isPreconnected
  intro x hx y hy a b ha hb hab j
  change 0 ≤ a * x j + b * y j ∧ a * x j + b * y j ≤ 1
  refine ⟨add_nonneg (mul_nonneg ha (hx j).1) (mul_nonneg hb (hy j).1), ?_⟩
  have ha' := mul_le_mul_of_nonneg_left (hx j).2 ha
  have hb' := mul_le_mul_of_nonneg_left (hy j).2 hb
  linarith only [ha', hb', hab]

theorem isPreconnected_stage (n : ℕ) : IsPreconnected (stage n) := by
  rw [stage_eq_iUnion_gridSquare]
  apply IsPreconnected.iUnion_of_reflTransGen
  · intro a
    exact unitSquare_preconnected.image _ (continuous_gridMap a).continuousOn
  · intro a b
    have hab := (sideGraph n).reachable_iff_reflTransGen a b |>.mp ((sideGraph_connected n) a b)
    refine ReflTransGen.mono ?_ a b hab
    intro x y he
    obtain ⟨z, hz, _⟩ := (sideGraph_adj_iff_two_common_points he.ne).mp he
    exact ⟨z, gridCell_subset_gridSquare x hz.1, gridCell_subset_gridSquare y hz.2⟩

theorem isPreconnected_carpet : IsPreconnected carpet := by
  intro U V hu hv hcover hU hV
  by_contra hn
  have hi (z : Plane) (hz : z ∈ carpet) (hzU : z ∈ U) (hzV : z ∈ V) : False :=
    hn ⟨z, hz, hzU, hzV⟩
  have h₁ : carpet ∩ U = carpet \ V := by
    ext z
    constructor
    · exact fun hz ↦ ⟨hz.1, fun h ↦ hi z hz.1 hz.2 h⟩
    · exact fun hz ↦ ⟨hz.1, (hcover hz.1).resolve_right hz.2⟩
  have h₂ : carpet ∩ V = carpet \ U := by
    ext z
    constructor
    · exact fun hz ↦ ⟨hz.1, fun h ↦ hi z hz.1 h hz.2⟩
    · exact fun hz ↦ ⟨hz.1, (hcover hz.1).resolve_left hz.2⟩
  have hclosed₁ : IsClosed (carpet ∩ U) := h₁.symm ▸ isCompact_carpet.isClosed.sdiff hv
  have hclosed₂ : IsClosed (carpet ∩ V) := h₂.symm ▸ isCompact_carpet.isClosed.sdiff hu
  have hd : Disjoint (carpet ∩ U) (carpet ∩ V) :=
    Set.disjoint_left.mpr fun z hz hw ↦ hi z hz.1 hz.2 hw.2
  obtain ⟨A, B, hoA, hoB, hA, hB, hAB⟩ := normal_separation hclosed₁ hclosed₂ hd
  have hsubset : carpet ⊆ A ∪ B := by
    intro z hz
    rcases hcover hz with hzU | hzV
    · exact Or.inl (hA ⟨hz,hzU⟩)
    · exact Or.inr (hB ⟨hz,hzV⟩)
  have hdir : Directed (· ⊇ ·) stage := fun i j ↦
    ⟨max i j, stage_antitone (le_max_left _ _), stage_antitone (le_max_right _ _)⟩
  have hopen : A ∪ B ∈ 𝓝ˢ (⋂ n, stage n) := (hoA.union hoB).mem_nhdsSet.mpr hsubset
  obtain ⟨n, hnAB⟩ := exists_subset_nhds_of_isCompact' hdir isCompact_stage
    (fun n ↦ (isCompact_stage n).isClosed) hopen
  obtain ⟨x, hx, hxU⟩ := hU
  obtain ⟨y, hy, hyV⟩ := hV
  obtain ⟨z, _, hza, hzb⟩ := isPreconnected_stage n A B hoA hoB hnAB
    ⟨x, mem_iInter.mp hx n, hA ⟨hx,hxU⟩⟩ ⟨y, mem_iInter.mp hy n, hB ⟨hy,hyV⟩⟩
  exact Set.disjoint_left.mp hAB hza hzb

theorem preconnectedSpace_carpet : PreconnectedSpace Carpet :=
  Subtype.preconnectedSpace isPreconnected_carpet

theorem isPreconnected_gridCellInCarpet {n : ℕ} (a : Vertex n) : IsPreconnected (gridCellInCarpet a) := by
  let : PreconnectedSpace Carpet := preconnectedSpace_carpet
  rw [← range_gridMapOnCarpet, ← image_univ]
  exact isPreconnected_univ.image _ (continuous_gridMapOnCarpet a).continuousOn

end AttainmentCarpet
