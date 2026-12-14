module

public import AttainmentCarpet.ModelLinkLimits
public import AttainmentCarpet.BoxBoundaryTiles
import Mathlib.Topology.Order.Compact

/-!
# Model edge samples and exclusion of perimeter tiles

Every sufficiently fine cell has an incident edge. In a buffered
region both cells of that edge stay away from the original perimeter.
-/

public section

open Relation Set Filter
open scoped Topology

namespace AttainmentCarpet

theorem exists_edge_at_model_vertex {n : ℕ} (hn : 0 < n) (a : Vertex n) :
    ∃ e : ↥(edges n), a = e.val.1 ∨ a = e.val.2 := by
  have hL : 1 < 3 ^ n := one_lt_pow₀ (by decide : 1 < (3 : ℕ)) hn.ne'
  let u := SquareSide.portVertex n .left ⟨0,grid_width_pos _⟩
  let v := SquareSide.portVertex n .right ⟨0,grid_width_pos _⟩
  have hu : u.val.1.val = 0 := rfl
  have hv : v.val.1.val + 1 = 3 ^ n := by
    change (0 : Fin (3^n)).rev.val+1 = 3^n
    rw [Fin.val_rev]
    change 3^n - (0+1)+1 = 3^n
    omega
  have huv : u ≠ v := by
    intro he
    rw [he] at hu
    omega
  have aux (b : Vertex n) (hb : a ≠ b) : ∃ c, (sideGraph n).Adj a c := by
    have h := (sideGraph n).reachable_iff_reflTransGen a b |>.mp ((sideGraph_connected n) a b)
    rcases h.cases_head with rfl | ⟨c,hc,_⟩
    · exact (hb rfl).elim
    · exact ⟨c,hc⟩
  obtain ⟨c,hac⟩ := if ha : a = u then aux v (ha.trans_ne huv) else aux u ha
  rcases hac with h | h
  · exact ⟨⟨(a,c),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,Or.inl rfl⟩
  · exact ⟨⟨(c,a),Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩⟩,Or.inr rfl⟩

theorem exists_model_edges_tendsto {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (hm₀ : ∀ j, 0 < m j) (x : Carpet) :
    ∃ e : ∀ j, ↥(edges (m j)), Tendsto (fun j ↦ edgeMidpointInCarpet (e j)) atTop (𝓝 x) := by
  choose a ha using fun j ↦ exists_gridCellInCarpet_mem (m j) x
  choose e he using fun j ↦ exists_edge_at_model_vertex (hm₀ j) (a j)
  refine ⟨e,Metric.tendsto_nhds.mpr ?_⟩
  intro ε hε
  have hsmall : Tendsto (fun j ↦ 2*((3:ℝ)^(m j))⁻¹) atTop (𝓝 0) := by
    simpa only [mul_zero,Function.comp_apply] using (tendsto_grid_mesh_zero.comp hm).const_mul 2
  filter_upwards [hsmall.eventually_lt_const hε] with j hj
  have hme : edgeMidpointInCarpet (e j) ∈ gridCellInCarpet (a j) := by
    rcases he j with h | h
    · rw [h]
      exact (edgeMidpointInCarpet_mem_cells (e j)).1
    · rw [h]
      exact (edgeMidpointInCarpet_mem_cells (e j)).2
  exact (dist_le_two_mul_gridSide_of_mem_cells hme (ha j)).trans_lt hj

theorem buffered_vertex_of_point_in_buffered_cell {k m : ℕ} (A : Vertex k)
    (hA : ∀ l, 1 ≤ gridIndex A l ∧ gridIndex A l+1 < 3^k) (hm : k < m)
    (a : Vertex m) {x : Carpet} (hx : x ∈ gridCellInCarpet a) (hxA : x ∈ gridCellInCarpet A) :
    ∀ l, 0 < gridIndex a l ∧ gridIndex a l+1 < 3^m := by
  intro l
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hm.le
  have hd : 0 < d := by omega
  have h₃ : (1 : ℝ) < 3^d := one_lt_pow₀ (by norm_num) hd.ne'
  have hDat (j : Fin 2) :
      (3:ℝ)^d ≤ (3:ℝ)^(k+d)*x.val j ∧ (3:ℝ)^(k+d)*x.val j ≤ (3:ℝ)^(k+d)-(3:ℝ)^d := by
    have hbox := mem_gridSquare_iff.mp (gridCell_subset_gridSquare _ hxA) j
    have h₀ : (1 : ℝ) ≤ gridIndex A j := by exact_mod_cast (hA j).1
    have h₁ : (gridIndex A j : ℝ)+1+1 ≤ (3:ℝ)^k := by
      exact_mod_cast (Nat.succ_le_of_lt (hA j).2)
    have hI : (3:ℝ)^(k+d)*x.val j = (3:ℝ)^d*((3:ℝ)^k*x.val j) := by rw [pow_add]; ring
    rw [hI]
    refine ⟨?_,?_⟩
    · simpa only [mul_one] using mul_le_mul_of_nonneg_left (h₀.trans hbox.1) (zero_le_one.trans h₃.le)
    rw [pow_add]
    have hh := mul_le_mul_of_nonneg_left (show (3:ℝ)^k*x.val j+1 ≤ (3:ℝ)^k by linarith only [hbox.2,h₁])
      (by positivity : 0 ≤ (3:ℝ)^d)
    rw [mul_add,mul_one,mul_comm ((3:ℝ)^d) ((3:ℝ)^k)] at hh
    linarith only [hh]
  have hbox := mem_gridSquare_iff.mp (gridCell_subset_gridSquare _ hx) l
  have h := hDat l
  have hl : (0 : ℝ) < gridIndex a l := by linarith only [hbox.2,h.1,h₃]
  have hu : (gridIndex a l : ℝ)+1 < (3:ℝ)^(k+d) := by linarith only [hbox.1,h.2,h₃]
  exact ⟨by exact_mod_cast hl,by exact_mod_cast hu⟩

theorem eventually_buffered_vertices_on_compact {k : ℕ} (A : Vertex k)
    {E : Set Carpet} (hE : IsCompact E) (hEO : E ⊆ gridCellInterior A) :
    ∀ᶠ n in atTop, ∀ (a : Vertex n) (x : Carpet), x ∈ gridCellInCarpet a → x ∈ E →
      ∀ j, 0 < gridIndex a j ∧ gridIndex a j+1 < 3^n := by
  let g (j : Fin 2) (x : Carpet) := x.val j
  have hg (j : Fin 2) : Continuous (g j) := (PiLp.continuous_apply 2 _ j).comp continuous_subtypeVal
  let gap (x : Carpet) := min (min (g 0 x) (g 1 x)) (min (1-g 0 x) (1-g 1 x))
  have hgap : Continuous gap :=
    ((hg 0).min (hg 1)).min ((continuous_const.sub (hg 0)).min (continuous_const.sub (hg 1)))
  have hunit (x : Carpet) (hx : x ∈ E) (j : Fin 2) : g j x ∈ Ioo (0:ℝ) 1 := by
    have h := hEO hx j
    have hn : (0 : ℝ) ≤ gridIndex A j := Nat.cast_nonneg _
    have hLT : gridIndex A j+1 ≤ 3^k := by
      fin_cases j
      · exact A.val.1.isLt
      · exact A.val.2.isLt
    have hLT' : (gridIndex A j : ℝ)+1 ≤ (3:ℝ)^k := by exact_mod_cast hLT
    refine ⟨?_,?_⟩
    · exact pos_of_mul_pos_right (hn.trans_lt h.1) (by positivity)
    · rw [← mul_lt_mul_iff_left₀ (show (0:ℝ) < 3^k by positivity),one_mul,
        mul_comm (g j x) ((3:ℝ)^k)]
      exact h.2.trans_le hLT'
  have hgp (x : Carpet) (hx : x ∈ E) : 0 < gap x :=
    lt_min (lt_min (hunit x hx 0).1 (hunit x hx 1).1)
      (lt_min (sub_pos.mpr (hunit x hx 0).2) (sub_pos.mpr (hunit x hx 1).2))
  obtain ⟨δ,hδ,hδE⟩ : ∃ δ > 0, ∀ x ∈ E, δ < gap x := by
    rcases E.eq_empty_or_nonempty with rfl | hn
    · exact ⟨1,zero_lt_one,by simp⟩
    obtain ⟨x,hx,hmin⟩ := hE.exists_isMinOn hn hgap.continuousOn
    exact ⟨gap x/2,half_pos (hgp x hx),fun y hy ↦ (half_lt_self (hgp x hx)).trans_le (hmin hy)⟩
  filter_upwards [tendsto_grid_mesh_zero.eventually_lt_const hδ] with n hn
  intro a x hxa hx j
  have hxj : δ < x.val j ∧ δ < 1-x.val j := by
    have h := lt_min_iff.mp (hδE x hx)
    fin_cases j
    · exact ⟨(lt_min_iff.mp h.1).1,(lt_min_iff.mp h.2).1⟩
    · exact ⟨(lt_min_iff.mp h.1).2,(lt_min_iff.mp h.2).2⟩
  have h := mem_gridSquare_iff.mp (gridCell_subset_gridSquare a hxa) j
  have h₃ : (0:ℝ) < 3^n := by positivity
  have hmesh : (1:ℝ) < δ*3^n := (inv_lt_iff_one_lt_mul₀ h₃).mp hn
  have hN : gridIndex a j+1 ≤ 3^n := by
    fin_cases j
    · exact a.val.1.isLt
    · exact a.val.2.isLt
  constructor
  · by_contra! hzero
    have hZ : (gridIndex a j : ℝ) = 0 := by exact_mod_cast Nat.eq_zero_of_le_zero hzero
    rw [hZ,zero_add] at h
    have hL := mul_lt_mul_of_pos_right hxj.1 h₃
    linarith only [h.2,hL,hmesh,mul_comm (x.val j) ((3:ℝ)^n)]
  · by_contra! htop
    have hZ : (gridIndex a j : ℝ)+1 = (3:ℝ)^n := by exact_mod_cast hN.antisymm htop
    have hR := mul_lt_mul_of_pos_right hxj.2 h₃
    rw [sub_mul,one_mul,mul_comm (x.val j)] at hR
    linarith only [h.1,hR,hZ,hmesh]

theorem not_onWholeGridBoundary_subcell_of_buffered {k m : ℕ} (A : Vertex k) (a : Vertex m)
    (h : ∀ l, 0 < gridIndex a l ∧ gridIndex a l + 1 < 3^m) :
    ¬ OnWholeGridBoundary (subcellVertex A a) := by
  have hbuf (l : Fin 2) : 0 < gridIndex (subcellVertex A a) l ∧
      gridIndex (subcellVertex A a) l+1 < 3^(k+m) := by
    have hA : gridIndex A l+1 ≤ 3^k := by fin_cases l <;> first | exact A.val.1.isLt | exact A.val.2.isLt
    have hA' := Nat.mul_le_mul_left (3^m) hA
    rw [Nat.mul_add,Nat.mul_one,← pow_add,Nat.add_comm m k] at hA'
    rw [gridIndex_subcellVertex]
    have hh := h l
    omega
  intro he
  have hx := hbuf 0
  have hy := hbuf 1
  change 0 < (subcellVertex A a).val.1.val ∧ (subcellVertex A a).val.1.val+1 < 3^(k+m) at hx
  change 0 < (subcellVertex A a).val.2.val ∧ (subcellVertex A a).val.2.val+1 < 3^(k+m) at hy
  rcases he with he | he | he | he <;> omega

end AttainmentCarpet
