module

public import AttainmentCarpet.CarpetConnected
public import AttainmentCarpet.GridBallCounting
public import AttainmentCarpet.SubcellEmbedding
import Mathlib.Analysis.Convex.PathConnected

/-!
# Connectedness of the open part of a retained carpet cell

Clipping the fine perimeters to the open model square leaves each
perimeter connected. Adjacent perimeters still meet at their side
midpoint. The resulting skeletons share a point and are dense.
-/

public section

open Set Relation Function Filter
open scoped Convex

namespace AttainmentCarpet

private def openUnitSquare : Set Plane := {x | ∀ j : Fin 2, x j ∈ Ioo (0 : ℝ) 1}

private noncomputable def clippedPerimeter {n : ℕ} (a : Vertex n) : Set Plane :=
  gridPerimeter a ∩ openUnitSquare

private theorem convex_openUnitSquare : Convex ℝ openUnitSquare := by
  intro x hx y hy a b ha hb hab j
  exact convex_Ioo _ _ (hx j) (hy j) ha hb hab

private theorem convex_gridSquare {n : ℕ} (a : Vertex n) : Convex ℝ (gridSquare a) := by
  intro x hx y hy u v hu hv huv
  apply mem_gridSquare_iff.mpr
  intro j
  change (gridIndex a j : ℝ) ≤ (3:ℝ)^n*(u*x j+v*y j) ∧
    (3:ℝ)^n*(u*x j+v*y j) ≤ (gridIndex a j : ℝ)+1
  rw [show (3:ℝ)^n*(u*x j+v*y j) = u*((3:ℝ)^n*x j)+v*((3:ℝ)^n*y j) by ring]
  exact convex_Icc _ _ (mem_gridSquare_iff.mp hx j) (mem_gridSquare_iff.mp hy j) hu hv huv

private theorem segment_subset_clippedPerimeter {n : ℕ} (a : Vertex n) {x y : Plane}
    (hx : x ∈ gridSquare a ∩ openUnitSquare) (hy : y ∈ gridSquare a ∩ openUnitSquare)
    {j : Fin 2} {c : ℝ} (hc : c = gridIndex a j ∨ c = (gridIndex a j : ℝ)+1)
    (hxj : (3:ℝ)^n*x j = c) (hyj : (3:ℝ)^n*y j = c) :
    segment ℝ x y ⊆ clippedPerimeter a := by
  intro z hz
  have h := ((convex_gridSquare a).inter convex_openUnitSquare).segment_subset hx hy hz
  refine ⟨mem_gridPerimeter_iff.mpr ⟨h.1,j,?_⟩,h.2⟩
  obtain ⟨u,v,_,_,huv,rfl⟩ := hz
  have he : (3:ℝ)^n*(u • x + v • y : Plane) j = c := by
    change (3:ℝ)^n*(u*x j + v*y j) = c
    rw [show (3:ℝ)^n*(u*x j+v*y j) = u*((3:ℝ)^n*x j)+v*((3:ℝ)^n*y j) by ring,
      hxj,hyj,← add_mul,huv,one_mul]
  rw [he]
  exact hc

private def innerCornerIndex {n : ℕ} (a : Vertex n) (j : Fin 2) : ℕ :=
  if gridIndex a j = 0 then 1 else gridIndex a j

private noncomputable def innerCornerPoint {n : ℕ} (a : Vertex n) : Plane :=
  WithLp.toLp 2 (fun j ↦ (innerCornerIndex a j : ℝ)/(3:ℝ)^n)

private theorem innerCornerPoint_scaled {n : ℕ} (a : Vertex n) (j : Fin 2) :
    (3:ℝ)^n * innerCornerPoint a j = innerCornerIndex a j :=
  mul_div_cancel₀ _ (show (3:ℝ)^n ≠ 0 by positivity)

private theorem innerCornerIndex_boundary {n : ℕ} (a : Vertex n) (j : Fin 2) :
    innerCornerIndex a j = gridIndex a j ∨ innerCornerIndex a j = gridIndex a j+1 := by
  unfold innerCornerIndex
  split_ifs with h
  · exact Or.inr (by rw [h,zero_add])
  · exact Or.inl rfl

private theorem innerCornerPoint_mem_clippedPerimeter {n : ℕ} (hn : 0 < n) (a : Vertex n) :
    innerCornerPoint a ∈ clippedPerimeter a := by
  have hSide (j : Fin 2) :
      (3:ℝ)^n * innerCornerPoint a j = gridIndex a j ∨
      (3:ℝ)^n * innerCornerPoint a j = (gridIndex a j : ℝ)+1 := by
    rw [innerCornerPoint_scaled]
    exact_mod_cast innerCornerIndex_boundary a j
  refine ⟨mem_gridPerimeter_iff.mpr ⟨mem_gridSquare_iff.mpr (fun j ↦ ?_),0,hSide 0⟩,?_⟩
  · rcases hSide j with h | h <;> rw [h]
    · exact ⟨le_rfl,le_add_of_nonneg_right zero_le_one⟩
    · exact ⟨le_add_of_nonneg_right zero_le_one,le_rfl⟩
  · intro j
    have h₃ : (0 : ℝ) < 3^n := by positivity
    have hl : 1 < 3^n := one_lt_pow₀ (by decide : 1 < (3 : ℕ)) hn.ne'
    have hi : gridIndex a j < 3^n := by
      fin_cases j
      · exact a.val.1.isLt
      · exact a.val.2.isLt
    have hIndex : innerCornerIndex a j < 3^n := by
      unfold innerCornerIndex
      split_ifs
      · exact hl
      · exact hi
    change 0 < (innerCornerIndex a j : ℝ)/(3:ℝ)^n ∧ (innerCornerIndex a j : ℝ)/(3:ℝ)^n < 1
    refine ⟨div_pos (Nat.cast_pos.mpr ?_) h₃,(div_lt_one h₃).mpr (by exact_mod_cast hIndex)⟩
    unfold innerCornerIndex
    split_ifs with h
    · decide
    · exact Nat.pos_of_ne_zero h

private theorem isPathConnected_clippedPerimeter {n : ℕ} (hn : 0 < n) (a : Vertex n) :
    IsPathConnected (clippedPerimeter a) := by
  let c := innerCornerPoint a
  have hc := innerCornerPoint_mem_clippedPerimeter hn a
  have hc' : c ∈ gridSquare a ∩ openUnitSquare := ⟨(mem_gridPerimeter_iff.mp hc.1).1,hc.2⟩
  refine ⟨c,hc,?_⟩
  intro x hx
  have ⟨hxQ,j,hxj⟩ := mem_gridPerimeter_iff.mp hx.1
  let y : Plane := WithLp.toLp 2 (fun l ↦ if l = j then x l else c l)
  have hVal (l : Fin 2) : y l = if l = j then x l else c l := rfl
  have hy : y ∈ gridSquare a ∩ openUnitSquare := by
    constructor
    · apply mem_gridSquare_iff.mpr
      intro l
      rw [hVal]
      split_ifs
      · exact mem_gridSquare_iff.mp hxQ l
      · exact mem_gridSquare_iff.mp hc'.1 l
    · intro l
      rw [hVal]
      split_ifs
      · exact hx.2 l
      · exact hc.2 l
  have hyj : y j = x j := by rw [hVal,ite_eq_left rfl]
  let k := j.rev
  have hkj : k ≠ j := by fin_cases j <;> decide
  have hyk : y k = c k := by rw [hVal,ite_eq_right hkj]
  have h₁ := segment_subset_clippedPerimeter a ⟨hxQ,hx.2⟩ hy hxj rfl
    (show (3:ℝ)^n*y j = (3:ℝ)^n*x j by rw [hyj])
  have hck : (3:ℝ)^n*c k = gridIndex a k ∨ (3:ℝ)^n*c k = (gridIndex a k : ℝ)+1 := by
    change (3:ℝ)^n*innerCornerPoint a k = _ ∨ (3:ℝ)^n*innerCornerPoint a k = _
    rw [innerCornerPoint_scaled]
    exact_mod_cast innerCornerIndex_boundary a k
  have h₂ := segment_subset_clippedPerimeter a hy hc' hck
    (show (3:ℝ)^n*y k = (3:ℝ)^n*c k by rw [hyk]) rfl
  have hxy := (convex_segment (𝕜 := ℝ) x y).isPathConnected ⟨x,left_mem_segment ℝ x y⟩
  have hyc := (convex_segment (𝕜 := ℝ) y c).isPathConnected ⟨y,left_mem_segment ℝ y c⟩
  exact ((hyc.joinedIn c (right_mem_segment ℝ y c) y (left_mem_segment ℝ y c)).mono h₂).trans
    ((hxy.joinedIn y (right_mem_segment ℝ x y) x (left_mem_segment ℝ x y)).mono h₁)

private theorem clippedPerimeter_inter_of_sideEdge {n : ℕ} {a b : Vertex n}
    (h : IsSideEdge a b) : (clippedPerimeter a ∩ clippedPerimeter b).Nonempty := by
  let e : ↥(edges n) := ⟨(a,b),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩
  let x := edgeMidpointInCarpet e
  have h₁ := gridCell_subset_gridSquare _ (edgeMidpointInCarpet_mem_cells e).1
  have h₂ := gridCell_subset_gridSquare _ (edgeMidpointInCarpet_mem_cells e).2
  have hne : a ≠ b := (show (sideGraph n).Adj a b from Or.inl h).ne
  have hx : x.val ∈ openUnitSquare := edgeMidpoint_unit_coordinates e
  exact ⟨x.val,⟨gridSquare_inter_subset_gridPerimeter hne ⟨h₁,h₂⟩,hx⟩,
    ⟨gridSquare_inter_subset_gridPerimeter hne.symm ⟨h₂,h₁⟩,hx⟩⟩

private theorem isPathConnected_clippedSkeleton {n : ℕ} (hn : 0 < n) :
    IsPathConnected (⋃ a : Vertex n, clippedPerimeter a) := by
  let Z := ⋃ a : Vertex n, clippedPerimeter a
  let c (a : Vertex n) := innerCornerPoint a
  let a₀ := cornerVertex n
  have hc (a : Vertex n) : c a ∈ clippedPerimeter a := innerCornerPoint_mem_clippedPerimeter hn a
  have hstep {a b : Vertex n} (h : (sideGraph n).Adj a b) : JoinedIn Z (c a) (c b) := by
    have hne : (clippedPerimeter a ∩ clippedPerimeter b).Nonempty := by
      rcases h with hab | hba
      · exact clippedPerimeter_inter_of_sideEdge hab
      · exact (inter_comm _ _).symm ▸ clippedPerimeter_inter_of_sideEdge hba
    obtain ⟨x,hxa,hxb⟩ := hne
    exact (((isPathConnected_clippedPerimeter hn a).joinedIn _ (hc a) _ hxa).mono (subset_iUnion _ _)).trans
      (((isPathConnected_clippedPerimeter hn b).joinedIn _ hxb _ (hc b)).mono (subset_iUnion _ _))
  refine ⟨c a₀,mem_iUnion.mpr ⟨a₀,hc a₀⟩,?_⟩
  intro x hx
  obtain ⟨a,hxa⟩ := mem_iUnion.mp hx
  have h := (sideGraph n).reachable_iff_reflTransGen a₀ a |>.mp ((sideGraph_connected n) a₀ a)
  have hcpath : JoinedIn Z (c a₀) (c a) := by
    clear hxa
    induction h with
    | refl => exact JoinedIn.refl (mem_iUnion.mpr ⟨a₀,hc a₀⟩)
    | tail _ h ih => exact ih.trans (hstep h)
  exact hcpath.trans (((isPathConnected_clippedPerimeter hn a).joinedIn _ (hc a) _ hxa).mono (subset_iUnion _ _))

private noncomputable def commonInnerPoint : Plane := WithLp.toLp 2 (fun _ : Fin 2 ↦ (1/3 : ℝ))

private theorem commonInnerPoint_open : commonInnerPoint ∈ openUnitSquare := by
  intro j
  change 0 < (1/3 : ℝ) ∧ (1/3 : ℝ) < 1
  norm_num

private theorem commonInnerPoint_carpet : commonInnerPoint ∈ carpet := by
  have h (j : Fin 2) : (3 : ℝ)^1*commonInnerPoint j = 1 := by change (3:ℝ)^1*(1/3)=1; norm_num
  let a := cornerVertex 1
  have ha (j : Fin 2) : gridIndex a j = 0 := by fin_cases j <;> rfl
  have hR : commonInnerPoint ∈ gridPerimeter a := by
    refine mem_gridPerimeter_iff.mpr ⟨mem_gridSquare_iff.mpr (fun j ↦ ?_),0,Or.inr ?_⟩
    · rw [h,ha,Nat.cast_zero,zero_add]
      exact ⟨zero_le_one,le_rfl⟩
    · rw [h,ha,Nat.cast_zero,zero_add]
  have hc := gridPerimeter_subset_gridCell a hR
  rw [gridCell_eq_carpet_inter_gridSquare] at hc
  exact hc.1

private theorem commonInnerPoint_mem_clippedSkeleton (n : ℕ) :
    commonInnerPoint ∈ ⋃ a : Vertex (n+1), clippedPerimeter a := by
  let x : Carpet := ⟨commonInnerPoint,commonInnerPoint_carpet⟩
  obtain ⟨a,ha⟩ := exists_gridCellInCarpet_mem (n+1) x
  have hQ := gridCell_subset_gridSquare a ha
  have he : (3:ℝ)^(n+1)*commonInnerPoint 0 = (3:ℝ)^n := by
    change (3:ℝ)^(n+1)*(1/3) = _
    rw [pow_succ]
    ring
  have h := mem_gridSquare_iff.mp hQ 0
  change (gridIndex a 0 : ℝ) ≤ (3:ℝ)^(n+1)*commonInnerPoint 0 ∧
    (3:ℝ)^(n+1)*commonInnerPoint 0 ≤ (gridIndex a 0 : ℝ)+1 at h
  rw [he] at h
  have hNat : gridIndex a 0 ≤ 3^n ∧ 3^n ≤ gridIndex a 0+1 := by exact_mod_cast h
  have hB : 3^n = gridIndex a 0 ∨ 3^n = gridIndex a 0+1 := by omega
  refine mem_iUnion.mpr ⟨a,mem_gridPerimeter_iff.mpr ⟨hQ,0,?_⟩,commonInnerPoint_open⟩
  rw [he]
  exact_mod_cast hB

private noncomputable def clippedSkeleton : Set Plane :=
  ⋃ n : ℕ, ⋃ a : Vertex (n+1), clippedPerimeter a

private theorem clippedSkeleton_subset : clippedSkeleton ⊆ carpet ∩ openUnitSquare := by
  intro x hx
  obtain ⟨n,hx⟩ := mem_iUnion.mp hx
  obtain ⟨a,ha⟩ := mem_iUnion.mp hx
  have h := gridPerimeter_subset_gridCell _ ha.1
  rw [gridCell_eq_carpet_inter_gridSquare] at h
  exact ⟨h.1,ha.2⟩

private theorem carpet_subset_closure_clippedSkeleton : carpet ⊆ closure clippedSkeleton := by
  intro x hx
  let c : Carpet := ⟨x,hx⟩
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  have hT : Filter.Tendsto (fun n : ℕ ↦ 2*((3:ℝ)^(n+1))⁻¹) Filter.atTop (nhds 0) := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (show (0:ℝ) ≤ 3⁻¹ by norm_num)
      (by norm_num)).comp (tendsto_atTop_mono (fun n : ℕ ↦ Nat.le_succ n) tendsto_id)
    simpa only [Function.comp_apply,inv_pow,mul_zero] using h.const_mul 2
  obtain ⟨n,hn⟩ := (hT.eventually_lt_const hε).exists
  obtain ⟨a,ha⟩ := exists_gridCellInCarpet_mem (n+1) c
  let y := innerCornerPoint a
  have hy := innerCornerPoint_mem_clippedPerimeter (Nat.succ_pos n) a
  refine ⟨y,mem_iUnion.mpr ⟨n,mem_iUnion.mpr ⟨a,hy⟩⟩,?_⟩
  exact (dist_le_two_mul_gridSide (gridCell_subset_gridSquare a ha) (mem_gridPerimeter_iff.mp hy.1).1).trans_lt hn

private theorem val_image_openModelCarpet :
    Subtype.val '' gridCellInterior (cornerVertex 0) = carpet ∩ openUnitSquare := by
  ext x
  constructor
  · rintro ⟨y,hy,rfl⟩
    refine ⟨y.property,fun j ↦ ?_⟩
    have h0 : gridIndex (cornerVertex 0) j = 0 := by fin_cases j <;> rfl
    simpa only [h0,Nat.cast_zero,pow_zero,one_mul,zero_add,mem_Ioo] using hy j
  · intro hx
    refine ⟨⟨x,hx.1⟩,fun j ↦ ?_,rfl⟩
    have h0 : gridIndex (cornerVertex 0) j = 0 := by fin_cases j <;> rfl
    simpa only [h0,Nat.cast_zero,pow_zero,one_mul,zero_add,mem_Ioo] using hx.2 j

theorem isPreconnected_openModelCarpet : IsPreconnected (gridCellInterior (cornerVertex 0)) := by
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image,val_image_openModelCarpet]
  have hS : IsPreconnected clippedSkeleton :=
    isPreconnected_iUnion ⟨commonInnerPoint,mem_iInter.mpr commonInnerPoint_mem_clippedSkeleton⟩
      (fun n ↦ (isPathConnected_clippedSkeleton (Nat.succ_pos n)).isConnected.isPreconnected)
  exact hS.subset_closure clippedSkeleton_subset (inter_subset_left.trans carpet_subset_closure_clippedSkeleton)

theorem dense_openModelCarpet : Dense (gridCellInterior (cornerVertex 0)) := by
  intro x
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image,val_image_openModelCarpet]
  exact closure_mono clippedSkeleton_subset (carpet_subset_closure_clippedSkeleton x.property)

theorem exists_compact_preconnected_in_openModelCarpet (U V : Set Carpet) (hU : IsOpen U) (hV : IsOpen V)
    (hUn : U.Nonempty) (hVn : V.Nonempty) :
    ∃ C : Set Carpet, IsCompact C ∧ IsPreconnected C ∧ C ⊆ gridCellInterior (cornerVertex 0) ∧
      (C ∩ U).Nonempty ∧ (C ∩ V).Nonempty := by
  let Z : Set Carpet := Subtype.val ⁻¹' clippedSkeleton
  have hZsub : Z ⊆ gridCellInterior (cornerVertex 0) := by
    intro x hx
    obtain ⟨y,hy,he⟩ := val_image_openModelCarpet.symm ▸ clippedSkeleton_subset hx
    exact (Subtype.ext he : y = x) ▸ hy
  have hZdense : Dense Z := by
    intro x
    rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have he : Subtype.val '' Z = clippedSkeleton :=
      image_preimage_eq_of_subset (by
        rw [Subtype.range_val]
        exact clippedSkeleton_subset.trans inter_subset_left)
    rw [he]
    exact carpet_subset_closure_clippedSkeleton x.property
  obtain ⟨x,hxU,hxZ⟩ := hZdense.inter_open_nonempty U hU hUn
  obtain ⟨y,hyV,hyZ⟩ := hZdense.inter_open_nonempty V hV hVn
  obtain ⟨i,hi⟩ := mem_iUnion.mp hxZ
  obtain ⟨j,hj⟩ := mem_iUnion.mp hyZ
  have hpath (k : ℕ) (u : Plane) (hu : u ∈ ⋃ a : Vertex (k+1), clippedPerimeter a) :
      JoinedIn clippedSkeleton commonInnerPoint u :=
    ((isPathConnected_clippedSkeleton (Nat.succ_pos k)).joinedIn _
      (commonInnerPoint_mem_clippedSkeleton k) _ hu).mono
        (subset_iUnion (fun k : ℕ ↦ ⋃ a : Vertex (k+1), clippedPerimeter a) k)
  obtain ⟨γ,hγ⟩ := (hpath i x.val hi).symm.trans (hpath j y.val hj)
  let γ' (t : unitInterval) : Carpet := ⟨γ t,(clippedSkeleton_subset (hγ t)).1⟩
  have hc : Continuous γ' := γ.continuous.subtype_mk _
  let C := range γ'
  refine ⟨C,isCompact_range hc,isPreconnected_range hc,?_,?_,?_⟩
  · rintro _ ⟨t,rfl⟩
    exact hZsub (hγ t)
  · refine ⟨x,⟨0,?_⟩,hxU⟩
    exact Subtype.ext γ.source
  · refine ⟨y,⟨1,?_⟩,hyV⟩
    exact Subtype.ext γ.target

theorem gridMapOnCarpet_image_openModelCarpet {n : ℕ} (a : Vertex n) :
    gridMapOnCarpet a '' gridCellInterior (cornerVertex 0) = gridCellInterior a := by
    ext x
    constructor
    · rintro ⟨y,hy,rfl⟩
      intro j
      have h0 : gridIndex (cornerVertex 0) j = 0 := by fin_cases j <;> rfl
      have hyj : 0 < y.val j ∧ y.val j < 1 := by simpa only [h0,Nat.cast_zero,pow_zero,one_mul,zero_add] using hy j
      change (gridIndex a j : ℝ) < (3:ℝ)^n*gridMap a y.val j ∧
        (3:ℝ)^n*gridMap a y.val j < (gridIndex a j : ℝ)+1
      rw [gridMap_apply,mul_div_cancel₀ _ (by positivity)]
      constructor <;> linarith only [hyj.1,hyj.2]
    · intro hx
      obtain ⟨y,rfl⟩ := (range_gridMapOnCarpet a).symm ▸ gridCellInterior_subset a hx
      refine ⟨y,fun j ↦ ?_,rfl⟩
      have h₀ : gridIndex (cornerVertex 0) j = 0 := by fin_cases j <;> rfl
      have hj := hx j
      change (gridIndex a j : ℝ) < (3:ℝ)^n*gridMap a y.val j ∧
        (3:ℝ)^n*gridMap a y.val j < (gridIndex a j : ℝ)+1 at hj
      rw [gridMap_apply,mul_div_cancel₀ _ (by positivity)] at hj
      simpa only [h₀,Nat.cast_zero,pow_zero,one_mul,zero_add] using
        (show 0 < y.val j ∧ y.val j < 1 by constructor <;> linarith only [hj.1,hj.2])
theorem isPreconnected_gridCellInterior {n : ℕ} (a : Vertex n) :
    IsPreconnected (gridCellInterior a) := by
  rw [← gridMapOnCarpet_image_openModelCarpet]
  exact isPreconnected_openModelCarpet.image _ (continuous_gridMapOnCarpet a).continuousOn

theorem gridCellInCarpet_subset_closure_gridCellInterior {n : ℕ} (a : Vertex n) :
    gridCellInCarpet a ⊆ closure (gridCellInterior a) := by
  intro x hx
  obtain ⟨y,rfl⟩ := (range_gridMapOnCarpet a).symm ▸ hx
  rw [← gridMapOnCarpet_image_openModelCarpet]
  exact mem_closure_image (continuous_gridMapOnCarpet a).continuousAt (dense_openModelCarpet y)

end AttainmentCarpet
