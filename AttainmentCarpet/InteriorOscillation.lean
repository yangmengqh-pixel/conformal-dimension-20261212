module

public import AttainmentCarpet.BallSlab

/-!
# Quantitative oscillation on interior continua

All balls centered in a fixed inner descendant lie in the domain of
the limiting voltage. The window estimates imply the ball slab bound
there, so the packing argument applies to every interior continuum.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]

theorem exists_interior_voltage_diam_bound {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (hdiam : diamIn[θ] (univ : Set Carpet) = 1)
    {p c M L : ℝ} (hp : 1 < p) (hp₂ : p < 2) (hc : 0 < c) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (U : gridCellInCarpet interiorModelCell → ℝ) (hU : Continuous U)
    (hLip : ∀ x y, |U x - U y| ≤ L * distIn[θ] x.val y.val) :
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    ∀ (ν : Measure Carpet),
    (∀ x r, 0 < r → r ≤ 1 → ENNReal.ofReal (c * r ^ p) ≤ ν (ballIn[θ] x r)) →
    (∀ {n : ℕ} (a : Vertex n), (∀ l, 25 ≤ gridIndex a l ∧ gridIndex a l + 25 < 3 ^ n) →
      ∀ {V : Set Carpet}, IsOpen V → (hV : V ⊆ gridCellInCarpet interiorModelCell) →
        V ⊆ GridWindow a 2 → ∀ {r z : ℝ}, 0 ≤ r →
        (∀ x (hx : x ∈ V), |U ⟨x,hV hx⟩ - z| ≤ r) →
        ν V ≤ ENNReal.ofReal (r * (M * diamIn[θ] (gridCellInCarpet a) ^ (p - 1)))) →
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Set Carpet},
      (hE : E ⊆ gridCellInCarpet (interiorGrandchild interiorModelCell)) →
      IsCompact E → IsPreconnected E →
      diamIn[θ] E ≤ C * Metric.diam (U '' {x | x.val ∈ E}) := by
  classical
  let : MeasurableSpace Carpet := borelIn[dCarpet]
  intro ν hlower hwindow
  let B := interiorModelCell
  let D := gridCellInCarpet (interiorGrandchild B)
  let O := gridCellInterior B
  let F (x : Carpet) : ℝ := if h : x ∈ gridCellInCarpet B then U ⟨x,h⟩ else 0
  have hFD (x : Carpet) (hx : x ∈ gridCellInCarpet B) : F x = U ⟨x,hx⟩ := dite_eq_left hx
  have hOF : O ⊆ gridCellInCarpet B := gridCellInterior_subset B
  have hDO : D ⊆ O := interiorGrandchild_subset_gridCellInterior B
  have hDc : IsCompact D := isCompact_gridCellInCarpet _
  have hOo : IsOpen O := isOpen_gridCellInterior B
  have hF : ContinuousOn F O := by
    refine (continuousOn_iff_continuous_domRestrict.mpr ?_).mono hOF
    have h : (gridCellInCarpet B).domRestrict F = U := by
      funext x
      exact hFD x.val x.property
    rwa [h]
  obtain ⟨K,R₁,hK,hR₁,hballs⟩ := exists_buffered_cell_window_for_interior_balls hθ
  have hBorel : @BorelSpace Carpet topIn[θ] (borelIn[dCarpet]) :=
    @BorelSpace.mk Carpet topIn[θ] (borelIn[dCarpet])
      (congrArg (fun t ↦ @borel Carpet t) hθ.topology_eq.symm)
  have hcompact : @CompactSpace Carpet topIn[θ] := (@isCompact_univ_iff Carpet topIn[θ]).mp (by
    rw [hθ.topology_eq]
    exact @isCompact_univ Carpet topIn[dCarpet] (isCompact_iff_compactSpace.mp isCompact_carpet))
  have hDθ : @IsCompact Carpet topIn[θ] D := by rw [hθ.topology_eq]; exact hDc
  have hOθ : @IsOpen Carpet topIn[θ] O := by rw [hθ.topology_eq]; exact hOo
  obtain ⟨R₂,hR₂,hR₂D⟩ :=
    @IsCompact.exists_thickening_subset_open Carpet pMetric[θ].toPseudoEMetricSpace D O hDθ hOθ hDO
  let R₀ := min 1 (min R₁ R₂)
  have hR₀ : 0 < R₀ := lt_min zero_lt_one (lt_min hR₁ hR₂)
  have hR₀₁ : R₀ ≤ 1 := min_le_left _ _
  have hR₀R₁ : R₀ ≤ R₁ := (min_le_right _ _).trans (min_le_left _ _)
  have hR₀R₂ : R₀ ≤ R₂ := (min_le_right _ _).trans (min_le_right _ _)
  have hDB (x : Carpet) (hx : x ∈ D) : ballIn[θ] x R₀ ⊆ O :=
    (@Metric.ball_subset_ball Carpet pMetric[θ] x _ _ hR₀R₂).trans
      ((@Metric.ball_subset_thickening Carpet pMetric[θ] x D hx R₂).trans hR₂D)
  let M' := M * K ^ (p - 1)
  have hM' : 0 ≤ M' := mul_nonneg hM (Real.rpow_nonneg hK.le _)
  have hslab (x : Carpet) (hx : x ∈ D) (R : ℝ) (hR : 0 < R) (hR₀' : R ≤ R₀)
      (z r : ℝ) (hr : 0 < r) :
      ν {y | y ∈ ballIn[θ] x R ∧ |F y - z| < r} ≤ ENNReal.ofReal (M' * r * R ^ (p - 1)) := by
    let V := {y | y ∈ ballIn[θ] x R ∧ |F y - z| < r}
    have hVO : V ⊆ O := fun y hy ↦ hDB x hx (@Metric.ball_subset_ball Carpet pMetric[θ] x _ _ hR₀' y hy.1)
    have hVopen : IsOpen V := by
      have hball : @IsOpen Carpet topIn[dCarpet] (ballIn[θ] x R) := by
        rw [← hθ.topology_eq]
        exact @Metric.isOpen_ball Carpet pMetric[θ] x R
      have hZ : IsOpen {v : ℝ | |v - z| < r} :=
        isOpen_lt ((continuous_id.sub continuous_const).abs) continuous_const
      have hZ' := hF.isOpen_inter_preimage hOo hZ
      have hEq : V = ballIn[θ] x R ∩ (O ∩ F ⁻¹' {v : ℝ | |v - z| < r}) := by
        ext y
        exact ⟨fun hy ↦ ⟨hy.1,hVO hy,hy.2⟩, fun hy ↦ ⟨hy.1,hy.2.2⟩⟩
      rw [hEq]
      exact @IsOpen.inter Carpet topIn[dCarpet] _ _ hball hZ'
    obtain ⟨n,a,ha,hwin,hd⟩ := hballs x (hOF (hDO hx)) R hR (hR₀'.trans hR₀R₁)
    have hVB := hVO.trans hOF
    have h := hwindow a ha hVopen hVB (fun y hy ↦ hwin hy.1) hr.le
        (fun y hy ↦ by rw [← hFD y (hVB hy)]; exact hy.2.le)
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    have hd' := Real.rpow_le_rpow (@Metric.diam_nonneg Carpet (gridCellInCarpet a) pMetric[θ])
      hd (sub_nonneg.mpr hp.le)
    rw [Real.mul_rpow hK.le hR.le] at hd'
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hd' hM) hr.le).trans_eq ?_
    dsimp only [M']
    ring
  obtain ⟨C,hC,h⟩ := @exists_diam_le_mul_voltageImage_diam_of_local_slab Carpet θ hcompact _ hBorel hdiam ν F O D
    p c M' L R₀
    hp₂ hc hM' hL hR₀ hR₀₁ hDB
    (fun x hx y hy ↦ by rw [hFD x (hOF hx), hFD y (hOF hy)]; exact hLip _ _) hlower hslab
  refine ⟨C,hC,fun {E} hE hEc hConn ↦ ?_⟩
  have hEc' : @IsCompact Carpet topIn[θ] E := by rw [hθ.topology_eq]; exact hEc
  have hConn' : @IsPreconnected Carpet topIn[θ] E := by rw [hθ.topology_eq]; exact hConn
  have hImg : F '' E = U '' {x | x.val ∈ E} := by
    ext z
    constructor
    · rintro ⟨y,hy,rfl⟩
      exact ⟨⟨y,hOF (hDO (hE hy))⟩,hy,(hFD y (hOF (hDO (hE hy)))).symm⟩
    · rintro ⟨y,hy,rfl⟩
      exact ⟨y.val,hy,hFD y.val y.property⟩
  rw [← hImg]
  exact h hE hEc' hConn'

end AttainmentCarpet
