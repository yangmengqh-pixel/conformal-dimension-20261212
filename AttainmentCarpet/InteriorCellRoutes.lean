module

public import AttainmentCarpet.OpenCellConnected
public import AttainmentCarpet.BankCover
public import AttainmentCarpet.CornerRouting
public import AttainmentCarpet.ModelLinkLimits
import AttainmentCarpet.CellBoundaries
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Side routes in a fixed compact interior region

Cover a compact connected set by fine retained cells. Each corner
contact can be replaced by two side steps while staying within
four mesh units of that set.
-/

public section

open Set Filter Relation

namespace AttainmentCarpet

theorem exists_interior_side_route
    (U V : Set Carpet) (hU : IsOpen U) (hV : IsOpen V) (hUn : U.Nonempty) (hVn : V.Nonempty) :
    ∃ (C : Set Carpet), IsCompact C ∧ C ⊆ gridCellInterior (cornerVertex 0) ∧
      ∃ (k : ℕ) (a b : Vertex k), gridCellInCarpet a ⊆ U ∧ gridCellInCarpet b ⊆ V ∧
        gridCellInCarpet a ⊆ C ∧ gridCellInCarpet b ⊆ C ∧
        ReflTransGen (fun u v ↦ gridCellInCarpet u ⊆ C ∧ gridCellInCarpet v ⊆ C ∧ (sideGraph k).Adj u v) a b := by
  obtain ⟨E,hE,hEpre,hEO,⟨x,hx,hxU⟩,⟨y,hy,hyV⟩⟩ :=
    exists_compact_preconnected_in_openModelCarpet U V hU hV hUn hVn
  obtain ⟨r,hr,hrO⟩ := hE.exists_cthickening_subset_open (isOpen_gridCellInterior _) hEO
  obtain ⟨s,hs,hsU⟩ := Metric.isOpen_iff.mp hU x hxU
  obtain ⟨t,ht,htV⟩ := Metric.isOpen_iff.mp hV y hyV
  let C := Metric.cthickening r E
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  have hC : IsCompact C := Metric.isClosed_cthickening.isCompact
  let ε := min r (min s t)
  have hε : 0 < ε := lt_min hr (lt_min hs ht)
  have he := (tendsto_grid_mesh_zero.const_mul (4:ℝ)).eventually_lt_const
    (show (4:ℝ)*0 < ε by simpa only [mul_zero] using hε)
  obtain ⟨k,hk⟩ := he.exists
  let l := ((3:ℝ)^k)⁻¹
  have hl : 0 ≤ l := by positivity
  have hls : 2*l < s := (by linarith only [hl,hk] : 2*l < ε).trans_le
    ((min_le_right _ _).trans (min_le_left _ _))
  have hlt : 2*l < t := (by linarith only [hl,hk] : 2*l < ε).trans_le
    ((min_le_right _ _).trans (min_le_right _ _))
  have hlr : 4*l ≤ r := hk.le.trans (min_le_left _ _)
  obtain ⟨a,ha⟩ := exists_gridCellInCarpet_mem k x
  obtain ⟨b,hb⟩ := exists_gridCellInCarpet_mem k y
  let A (v : Vertex k) := gridCellInCarpet v
  let ι := {v : Vertex k // (A v ∩ E).Nonempty}
  have hAK (u : Vertex k) (hu : (A u ∩ E).Nonempty) : A u ⊆ C := by
    obtain ⟨z,hzu,hzE⟩ := hu
    intro w hw
    exact Metric.mem_cthickening_of_dist_le w z r E hzE
      ((dist_le_two_mul_gridSide_of_mem_cells hw hzu).trans (by linarith only [hl,hlr]))
  have hAdjC (u v : Vertex k) (hu : (A u ∩ E).Nonempty) (h : (sideGraph k).Adj u v) : A v ⊆ C := by
    obtain ⟨z,hzu,hzE⟩ := hu
    obtain ⟨w,hw,_⟩ := (sideGraph_adj_iff_two_common_points h.ne).mp h
    let c : Carpet := ⟨w,(gridCell_eq_carpet_inter_gridSquare u ▸ hw.1).1⟩
    intro y hy
    exact Metric.mem_cthickening_of_dist_le y z r E hzE ((dist_triangle y c z).trans (by
      linarith only [dist_le_two_mul_gridSide_of_mem_cells hy (show c ∈ A v from hw.2),
        dist_le_two_mul_gridSide_of_mem_cells (show c ∈ A u from hw.1) hzu,hlr]))
  have hcover : E ⊆ ⋃ v : ι, A v.val := by
    intro z hz
    obtain ⟨v,hv⟩ := exists_gridCellInCarpet_mem k z
    exact mem_iUnion.mpr ⟨⟨v,z,hv,hz⟩,hv⟩
  let a' : ι := ⟨a,x,ha,hx⟩
  let b' : ι := ⟨b,y,hb,hy⟩
  have hrte := reachable_of_connected_finite_cover (fun v : ι ↦ A v.val)
    (fun v ↦ (isCompact_gridCellInCarpet v.val).isClosed)
    E hEpre hcover (i := a') (j := b') ⟨x,hx,ha⟩ ⟨y,hy,hb⟩
  have hside {i j : ι} (h : ReflTransGen (fun i j : ι ↦ i ≠ j ∧ (A i.val ∩ A j.val).Nonempty) i j) :
      ReflTransGen (fun u v ↦ A u ⊆ C ∧ A v ⊆ C ∧ (sideGraph k).Adj u v) i.val j.val := by
    induction h with
    | refl => exact .refl
    | @tail u v _ huv ih =>
      have hne : u.val ≠ v.val := fun h ↦ huv.1 (Subtype.ext h)
      have hcontact : (contactGraph k).Adj u.val v.val := by
        obtain ⟨z,hzu,hzv⟩ := huv.2
        exact ⟨hne,z.val,hzu,hzv⟩
      rcases sideRoute_of_contact hcontact with h | ⟨w,huw,hwv⟩
      · exact ih.tail ⟨hAK _ u.property,hAK _ v.property,h⟩
      · have hwC := hAdjC u.val w u.property huw
        exact (ih.tail ⟨hAK _ u.property,hwC,huw⟩).tail ⟨hwC,hAK _ v.property,hwv⟩
  exact ⟨C,hC,hrO,k,a,b,
    fun z hz ↦ hsU (Metric.mem_ball.mpr ((dist_le_two_mul_gridSide_of_mem_cells hz ha).trans_lt hls)),
    fun z hz ↦ htV (Metric.mem_ball.mpr ((dist_le_two_mul_gridSide_of_mem_cells hz hb).trans_lt hlt)),
    hAK a a'.property,hAK b b'.property,hside hrte⟩

end AttainmentCarpet
