module

public import AttainmentCarpet.SlabWindowLimit
public import AttainmentCarpet.CellDescendants
public import AttainmentCarpet.SlabOscillation
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Slab bounds on interior metric balls

An interior ball is contained in the window of a retained cell through
its center whose diameter is comparable to the ball radius.
-/

public section

open MeasureTheory Set
open scoped ENNReal NNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]

theorem exists_cell_ball_subset_window_two {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) :
    ∃ B : ℝ, 0 < B ∧ ∀ {n : ℕ} (a : Vertex n) {x : Carpet}, x ∈ gridCellInCarpet a →
      ballIn[θ] x (diamIn[θ] (gridCellInCarpet a) / B) ⊆ GridWindow a 2 := by
  obtain ⟨η, _, hη⟩ := hθ.exists_dist_le_mul
  let B : ℝ := max 1 (2 * (η 4 : ℝ))
  have hB : 0 < B := zero_lt_one.trans_le (le_max_left _ _)
  refine ⟨B,hB, fun {n} a {x} hx y hy ↦ ?_⟩
  by_contra hfar
  let : PseudoMetricSpace Carpet := pMetric[θ]
  have hx₁ := gridCellInCarpet_subset_gridWindow a hx
  have hbase := euclidean_dist_lower_of_gridWindow_compl hx₁ hfar
  norm_num only [show (2 : ℝ) - 1 = 1 by norm_num] at hbase
  have hxy : x ≠ y := fun he ↦ hfar (he ▸ gridWindow_mono a one_le_two hx₁)
  have hz (z : Carpet) (hz : z ∈ gridCellInCarpet a) :
      dist x z ≤ (η 4 : ℝ) * dist x y := by
    apply hη x z y 4 hxy
    have hu := euclidean_dist_le_of_gridWindow hx₁ (gridCellInCarpet_subset_gridWindow a hz)
    change dist x.val z.val ≤ (4 : ℝ) * dist x.val y.val
    change dist x.val z.val ≤ 2 * (1 + 1) / (3 : ℝ) ^ n at hu
    norm_num only [show (2 : ℝ) * (1 + 1) = 4 by norm_num] at hu
    exact hu.trans (by rw [← mul_one_div]; exact mul_le_mul_of_nonneg_left hbase (by norm_num))
  have hd : diamIn[θ] (gridCellInCarpet a) ≤ B * dist x y := by
    apply Metric.diam_le_of_forall_dist_le (mul_nonneg hB.le dist_nonneg)
    intro z hza w hwa
    calc
      dist z w ≤ dist z x + dist x w := dist_triangle _ _ _
      _ ≤ (2 * (η 4 : ℝ)) * dist x y := by
        rw [dist_comm z x]
        linarith only [hz z hza, hz w hwa]
      _ ≤ B * dist x y := mul_le_mul_of_nonneg_right (le_max_right _ _) dist_nonneg
  exact ((lt_div_iff₀ hB).mp (Metric.mem_ball.mp hy)).not_ge
    (by simpa only [dist_comm x y, mul_comm B] using hd)

theorem exists_buffered_cell_window_for_interior_balls {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) :
    ∃ L R₀ : ℝ, 0 < L ∧ 0 < R₀ ∧ ∀ x ∈ gridCellInCarpet interiorModelCell, ∀ R,
      0 < R → R ≤ R₀ → ∃ (n : ℕ) (a : Vertex n),
        (∀ l, 25 ≤ gridIndex a l ∧ gridIndex a l + 25 < 3 ^ n) ∧
        ballIn[θ] x R ⊆ GridWindow a 2 ∧ diamIn[θ] (gridCellInCarpet a) ≤ L * R := by
  classical
  obtain ⟨B,hB,hball⟩ := exists_cell_ball_subset_window_two hθ
  obtain ⟨C,hC,hcell⟩ := exists_gridCell_subcell_diam_depth hθ
  obtain ⟨_,_,_,hpos⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  let N := 6
  let : Nonempty (Vertex N) := ⟨cornerVertex N⟩
  let D (a : Vertex N) := diamIn[θ] (gridCellInCarpet a)
  let d := Finset.univ.inf' Finset.univ_nonempty D
  have hd : 0 < d := (Finset.lt_inf'_iff _).mpr fun a _ ↦ (hpos N a).1
  let L := B * C
  have hL : 0 < L := mul_pos hB hC
  refine ⟨L, d / (2 * L), hL, div_pos hd (by positivity), ?_⟩
  intro x hx R hR hR₀
  let a₀ := sampleCell N x
  have hd₀ : d ≤ diamIn[θ] (gridCellInCarpet a₀) := Finset.inf'_le D (Finset.mem_univ _)
  have hLd : L * R < diamIn[θ] (gridCellInCarpet a₀) := by
    have h := (le_div_iff₀ (show 0 < 2 * L by positivity)).mp hR₀
    linarith only [h, hd, hd₀]
  obtain ⟨n,a,hn,hxa,_,hlo,hhi⟩ := hcell a₀ (mem_sampleCell N x) (L * R) (mul_pos hL hR) hLd
  have hR' : R ≤ diamIn[θ] (gridCellInCarpet a) / B := by
    apply (le_div_iff₀ hB).mpr
    convert hlo using 1
    dsimp only [L]
    field_simp [hC.ne']
  let : PseudoMetricSpace Carpet := pMetric[θ]
  exact ⟨n,a, buffer_of_cell_meeting_interior_cell hn interiorModelCell interiorModelCell_buffer a ⟨x,hxa,hx⟩,
    (Metric.ball_subset_ball hR').trans (hball a hxa), hhi.le⟩

end AttainmentCarpet
