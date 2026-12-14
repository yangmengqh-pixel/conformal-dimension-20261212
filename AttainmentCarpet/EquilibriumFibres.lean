module

public import AttainmentCarpet.EquilibriumInteriorProfile

/-!
# Finite fibres of the interior limiting map

On each compact subregion of the interior domain, a common small
radius works for the regular-ball packing argument. The area bound
is used on the union of the corresponding closed balls.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]

theorem finite_fibre_in_compact_model_region {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {p c L D : ℝ} (hp : 1 < p) (hc : 0 < c)
    (hL : 0 ≤ L) (hD : 0 ≤ D) {n : ℕ} (a : Vertex n)
    (Φ : gridCellInCarpet a → ℝ × ℝ)
    (hΦ : ∀ x y, |(Φ y).1 - (Φ x).1| ≤ L * distIn[θ] x.val y.val ∧
      |(Φ y).2 - (Φ x).2| ≤ D * distIn[θ] x.val y.val ^ (p-1)) :
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    ∀ (μ : Measure Carpet),
    (∀ x r, 0 < r → r ≤ 1 → ENNReal.ofReal (c * r^p) ≤ μ (ballIn[θ] x r)) →
    (∀ (E : Set Carpet), IsCompact E → (hE : E ⊆ gridCellInterior a) →
      ∀ lo hi bot top : ℝ,
        (∀ x (hx : x ∈ E), Φ ⟨x,gridCellInterior_subset a (hE hx)⟩ ∈ Icc lo hi ×ˢ Icc bot top) →
        μ E ≤ volume (Icc lo hi ×ˢ Icc bot top)) →
    ∀ (K : Set Carpet), IsCompact K → K ⊆ gridCellInterior a → ∀ z,
      {x : gridCellInCarpet a | x.val ∈ K ∧ Φ x = z}.Finite := by
  classical
  let : MeasurableSpace Carpet := borelIn[dCarpet]
  intro μ hμ harea K hK hKO z
  let O := gridCellInterior a
  let F (x : Carpet) : ℝ × ℝ := if h : x ∈ gridCellInCarpet a then Φ ⟨x,h⟩ else 0
  have hF (x : Carpet) (hx : x ∈ gridCellInCarpet a) : F x = Φ ⟨x,hx⟩ := dite_eq_left hx
  have hBorel : @BorelSpace Carpet topIn[θ] (borelIn[dCarpet]) :=
    @BorelSpace.mk Carpet topIn[θ] (borelIn[dCarpet])
      (congrArg (fun t ↦ @borel Carpet t) hθ.topology_eq.symm)
  have hcompact : @CompactSpace Carpet topIn[θ] := (@isCompact_univ_iff Carpet topIn[θ]).mp (by
    rw [hθ.topology_eq]
    exact @isCompact_univ Carpet topIn[dCarpet] (isCompact_iff_compactSpace.mp isCompact_carpet))
  have hKθ : @IsCompact Carpet topIn[θ] K := by rw [hθ.topology_eq]; exact hK
  have hOθ : @IsOpen Carpet topIn[θ] O := by rw [hθ.topology_eq]; exact isOpen_gridCellInterior a
  obtain ⟨s,hs,hsK⟩ :=
    @IsCompact.exists_thickening_subset_open Carpet pMetric[θ].toPseudoEMetricSpace K O hKθ hOθ hKO
  let R := min 1 (s/2)
  have hR : 0 < R := lt_min zero_lt_one (half_pos hs)
  have hR₁ : R ≤ 1 := min_le_left _ _
  have hRs : R < s := (min_le_right _ _).trans_lt (half_lt_self hs)
  have hballs (x : Carpet) (hx : x ∈ K) : @Metric.closedBall Carpet pMetric[θ] x R ⊆ O :=
    (@Metric.closedBall_subset_ball Carpet pMetric[θ] x _ _ hRs).trans
      ((@Metric.ball_subset_thickening Carpet pMetric[θ] x K hx s).trans hsK)
  have hreg (x : Carpet) (r : ℝ) (hr : 0 < r) (hr' : r ≤ R) :
      ENNReal.ofReal (c * r^p) ≤ μ (ballIn[θ] x r) := hμ x r hr (hr'.trans hR₁)
  have harea' (E : Set Carpet) (hE : @IsCompact Carpet topIn[θ] E) (hEO : E ⊆ O)
      (lo hi bot top : ℝ) (hbox : ∀ x ∈ E, F x ∈ Icc lo hi ×ˢ Icc bot top) :
      μ E ≤ volume (Icc lo hi ×ˢ Icc bot top) := by
    have hE' : IsCompact E := by
      change @IsCompact Carpet topIn[dCarpet] E
      rw [← hθ.topology_eq]
      exact hE
    exact harea E hE' hEO lo hi bot top fun x hx ↦ hF x (gridCellInterior_subset a (hEO hx)) ▸ hbox x hx
  have hfib := @finite_fibre_of_local_regular_area Carpet θ hcompact _ hBorel p c R L D
    hp hc hR hL hD μ hreg (Prod.fst ∘ F) (Prod.snd ∘ F) O K hballs
    (fun x hx y hy ↦ by
      change |(F y).1 - (F x).1| ≤ _
      rw [hF y (gridCellInterior_subset a hy),hF x (gridCellInterior_subset a hx)]
      rw [@dist_comm Carpet pMetric[θ] y x]
      exact (hΦ _ _).1)
    (fun x hx y hy ↦ by
      change |(F y).2 - (F x).2| ≤ _
      rw [hF y (gridCellInterior_subset a hy),hF x (gridCellInterior_subset a hx)]
      rw [@dist_comm Carpet pMetric[θ] y x]
      exact (hΦ _ _).2)
    harea' z
  refine Set.Finite.of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn hfib
  intro x hx
  exact ⟨hx.1,(hF x.val x.property).trans hx.2⟩

end AttainmentCarpet
