module

public import AttainmentCarpet.ModelLinkGeometry
import Mathlib.Order.Filter.Finite

/-!
# Limits of linked model midpoints

Distinct limit points across a link must lie on the same fixed hole.
There are only finitely many possible holes of the required size.
-/

public section

open Set Filter
open scoped Topology

namespace AttainmentCarpet

theorem tendsto_grid_mesh_zero : Tendsto (fun n : ℕ ↦ ((3 : ℝ)^n)⁻¹) atTop (𝓝 0) := by
  simp_rw [← inv_pow]
  exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

private theorem mem_closed_of_frequently_approx {X : Type*} [MetricSpace X] {C : Set X}
    (hC : IsClosed C) {x : X} {v : ℕ → X} {r : ℕ → ℝ}
    (hv : Tendsto v atTop (𝓝 x)) (hr : Tendsto r atTop (𝓝 0))
    (h : ∃ᶠ j in atTop, ∃ y ∈ C, dist (v j) y ≤ r j) : x ∈ C := by
  by_contra hx
  obtain ⟨ε,hε,hball⟩ := Metric.isOpen_iff.mp hC.isOpen_compl x hx
  have hv' := Metric.tendsto_nhds.mp hv (ε/2) (half_pos hε)
  have hr' := hr.eventually_lt_const (half_pos hε)
  obtain ⟨j,⟨y,hy,hd⟩,hvj,hrj⟩ := (h.and_eventually (hv'.and hr')).exists
  have hxy : dist y x < ε := by
    rw [dist_comm (v j) y] at hd
    have h := dist_triangle y (v j) x
    linarith only [h,hd,hvj,hrj]
  exact hball hxy hy

theorem linked_model_midpoint_limits {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (e g : ∀ j, ↥(edges (m j))) (hlink : ∀ᶠ j in atTop, TileEdgeLink (e j).val (g j).val)
    {x y : Carpet} (hx : Tendsto (fun j ↦ edgeMidpointInCarpet (e j)) atTop (𝓝 x))
    (hy : Tendsto (fun j ↦ edgeMidpointInCarpet (g j)) atTop (𝓝 y)) :
    x = y ∨ ∃ (d : ℕ) (a : Vertex d),
      x ∈ (MissingBlock.center a.val).perimeter ∧ y ∈ (MissingBlock.center a.val).perimeter := by
  by_cases hxy : x = y
  · exact Or.inl hxy
  right
  let r := dist x y / 8
  have hr : 0 < r := div_pos (dist_pos.mpr hxy) (by norm_num)
  let δ (j : ℕ) := ((3 : ℝ)^(m j))⁻¹
  have hδ : Tendsto δ atTop (𝓝 0) := tendsto_grid_mesh_zero.comp hm
  have hsmall : ∀ᶠ j in atTop, 4*δ j < r := by
    have h := hδ.const_mul 4
    rw [mul_zero] at h
    exact h.eventually_lt_const hr
  have hwidth : ∀ᶠ d : ℕ in atTop, 2*((3 : ℝ)^(d+1))⁻¹ < r := by
    have hm' : Tendsto (fun d : ℕ ↦ d+1) atTop atTop :=
      tendsto_atTop_mono (fun _ ↦ Nat.le_succ _) tendsto_id
    have h := (tendsto_grid_mesh_zero.comp hm').const_mul 2
    rw [mul_zero] at h
    exact h.eventually_lt_const hr
  obtain ⟨N,hN⟩ := eventually_atTop.mp hwidth
  let A := Σ i : Fin N, Vertex i.val
  let Hole (a : A) := (MissingBlock.center a.2.val).perimeter
  have hwitness : ∀ᶠ j in atTop, ∃ a : A, ∃ v ∈ Hole a, ∃ w ∈ Hole a,
      dist (edgeMidpointInCarpet (e j)) v ≤ 2*δ j ∧
      dist (edgeMidpointInCarpet (g j)) w ≤ 2*δ j := by
    filter_upwards [hlink,hsmall,Metric.tendsto_nhds.mp hx r hr,Metric.tendsto_nhds.mp hy r hr] with j hj hδj hxj hyj
    rw [dist_comm] at hxj
    have htri := dist_triangle4 x (edgeMidpointInCarpet (e j)) (edgeMidpointInCarpet (g j)) y
    rcases TileEdgeLink.midpoints_close_or_peripheral (e j) (g j) hj with hclose | ⟨B,hB,v,hv,w,hw,hv',hw'⟩
    · dsimp only [r,δ] at hδj hxj hyj
      have h := dist_pos.mpr hxy
      exfalso
      linarith only [htri,hclose,hδj,hxj,hyj,h]
    · obtain ⟨d,a,hd,hB'⟩ := B.exists_birth hB
      have hP : B.perimeter = (MissingBlock.center a.val).perimeter := by
        rw [hB',(MissingBlock.center a.val).refineTo_perimeter hd]
      have hW : (B.bounds.width : ℝ) / (3 : ℝ)^(m j) = ((3 : ℝ)^(d+1))⁻¹ := by
        rw [hB',(MissingBlock.center a.val).width_refineTo hd]
        change ((1 : ℕ) : ℝ) / (3 : ℝ)^(d+1) = _
        rw [Nat.cast_one,one_div]
      have hdN : d < N := by
        by_contra! h
        have hdist := B.dist_le_twice_physical_width hv hw
        rw [hW] at hdist
        have hwidth' := hN d h
        have hleft := dist_triangle (edgeMidpointInCarpet (e j)) v (edgeMidpointInCarpet (g j))
        have hright := dist_triangle v w (edgeMidpointInCarpet (g j))
        rw [dist_comm w (edgeMidpointInCarpet (g j))] at hright
        change dist (edgeMidpointInCarpet (e j)) v ≤ 2*δ j at hv'
        change dist (edgeMidpointInCarpet (g j)) w ≤ 2*δ j at hw'
        have hpos := dist_pos.mpr hxy
        dsimp only [r] at hδj hxj hyj hwidth'
        linarith only [htri,hleft,hright,hxj,hyj,hδj,hv',hw',hwidth',hdist,hpos]
      rw [hP] at hv hw
      exact ⟨⟨⟨d,hdN⟩,a⟩,v,hv,w,hw,hv',hw'⟩
  obtain ⟨a,ha⟩ := frequently_exists.mp hwitness.frequently
  have hclosed : IsClosed (Hole a) := (MissingBlock.center a.2.val).isClosed_perimeter
  have hδ₂ : Tendsto (fun j ↦ 2*δ j) atTop (𝓝 0) := by simpa only [mul_zero] using hδ.const_mul 2
  refine ⟨a.1.val,a.2,mem_closed_of_frequently_approx hclosed hx hδ₂ ?_,
    mem_closed_of_frequently_approx hclosed hy hδ₂ ?_⟩
  · exact ha.mono (fun _ ⟨v,hv,_,_,hv',_⟩ ↦ ⟨v,hv,hv'⟩)
  · exact ha.mono (fun _ ⟨_,_,w,hw,_,hw'⟩ ↦ ⟨w,hw,hw'⟩)

end AttainmentCarpet
