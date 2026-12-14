module

public import AttainmentCarpet.CarpetHausdorffMeasure
public import AttainmentCarpet.NormalizedRegularity
public import AttainmentCarpet.MetricCompactness
public import AttainmentCarpet.SubcellEmbedding

/-!
# Cell restrictions in a fixed quasisymmetry class

The unnormalized distance form of the ratio inequality retains the same
control function. Consequently a single choice of constants works for all
normalized metrics and for all their cell restrictions.
-/

public section

open Set Filter Function
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

local notation "dCarpet" => euclideanCarpetMetric
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "nndistIn[" θ "]" => @nndist Carpet (@PseudoMetricSpace.toNNDist Carpet pMetric[θ])

theorem HasQuasisymmetryControl.quasisymmetric {η : ℝ≥0 ≃ₜ ℝ≥0} {θ : MetricSpace Carpet}
    (h : HasQuasisymmetryControl η θ) (hη : StrictMono η) :
    IsQuasisymmetricIdentity dCarpet θ :=
  (hasQuasisymmetryControl_iff θ).mpr ⟨η, hη, h⟩

theorem HasQuasisymmetryControl.dist_le_mul {η : ℝ≥0 ≃ₜ ℝ≥0} {θ : MetricSpace Carpet}
    (h : HasQuasisymmetryControl η θ) (hη : StrictMono η)
    (x y z : Carpet) (t : ℝ≥0) (hxz : x ≠ z) (hxy : dist x y ≤ t * dist x z) :
    distIn[θ] x y ≤ η t * distIn[θ] x z := by
  have hdpos : 0 < nndistIn[dCarpet] x z := by
    exact_mod_cast (@dist_pos Carpet dCarpet _ _).mpr hxz
  have hθpos : 0 < nndistIn[θ] x z := by
    exact_mod_cast (@dist_pos Carpet θ _ _).mpr hxz
  have hd' : nndistIn[dCarpet] x y ≤ t * nndistIn[dCarpet] x z := by exact_mod_cast hxy
  exact_mod_cast (div_le_iff₀ hθpos).mp ((h.2.2 x y z hxz).trans
    (hη.monotone ((div_le_iff₀ hdpos).mpr hd')))

theorem hasQuasisymmetryControl_of_dist_le_mul {η : ℝ≥0 ≃ₜ ℝ≥0} {θ : MetricSpace Carpet}
    (hTop : topIn[θ] = topIn[dCarpet])
    (h : ∀ x y z (t : ℝ≥0), x ≠ z → dist x y ≤ t * dist x z →
      distIn[θ] x y ≤ η t * distIn[θ] x z) :
    HasQuasisymmetryControl η θ := by
  refine ⟨?_, ?_, fun x y z hxz ↦ ?_⟩
  · rw [hTop]
    exact continuous_id
  · rw [hTop]
    exact continuous_id
  · let t := nndist x y / nndist x z
    have hd : 0 < dist x z := (@dist_pos Carpet dCarpet x z).mpr hxz
    have hd' : 0 < distIn[θ] x z := (@dist_pos Carpet θ x z).mpr hxz
    have ht : dist x y ≤ t * dist x z := by
      change dist x y ≤ ((nndist x y / nndist x z : ℝ≥0) : ℝ) * dist x z
      rw [NNReal.coe_div, coe_nndist, coe_nndist, div_mul_cancel₀ _ hd.ne']
    exact_mod_cast (div_le_iff₀ hd').mpr (h x y z t hxz ht)

theorem HasQuasisymmetryControl.normalizedGridMetric
    {η : ℝ≥0 ≃ₜ ℝ≥0} {θ : MetricSpace Carpet}
    (h : HasQuasisymmetryControl η θ) (hη : StrictMono η) {n : ℕ} (a : Vertex n)
    (hD : 0 < diamIn[θ] (gridCellInCarpet a)) :
    HasQuasisymmetryControl η (normalizedGridMetric θ a hD) :=
  hasQuasisymmetryControl_of_dist_le_mul
    (normalizedGridMetric_topology_eq (h.quasisymmetric hη) a hD)
    (normalizedGridMetric_dist_le_mul a hD (h.dist_le_mul hη))

theorem exists_fixedControl_uniformMetric_subseq (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : StrictMono η)
    (θ : ℕ → MetricSpace Carpet) (hθ : ∀ n, HasQuasisymmetryControl η (θ n))
    (hdiam : ∀ n, diamIn[θ n] (univ : Set Carpet) = 1) :
    ∃ (θ₀ : MetricSpace Carpet) (φ : ℕ → ℕ), StrictMono φ ∧
      HasQuasisymmetryControl η θ₀ ∧ diamIn[θ₀] (univ : Set Carpet) = 1 ∧
      TendstoUniformly (fun i (u : Carpet × Carpet) ↦ distIn[θ (φ i)] u.1 u.2)
        (fun u ↦ distIn[θ₀] u.1 u.2) atTop := by
  let : @CompactSpace Carpet topIn[dCarpet] := isCompact_iff_compactSpace.mp isCompact_carpet
  let : Nontrivial Carpet := by
    obtain ⟨x, y, _, _, hsep, _⟩ := euclidean_cell_interior_ball (cornerVertex 0)
    refine ⟨x, y, fun h ↦ ?_⟩
    rw [h, dist_self] at hsep
    norm_num at hsep
  obtain ⟨θ₀,φ,hφ,htop,hd,_,hRatio,hu⟩ := exists_quasisymmetric_uniformMetric_subseq
    θ η hη hdiam (fun i ↦ (hθ i).dist_le_mul hη)
  exact ⟨θ₀,φ,hφ,hasQuasisymmetryControl_of_dist_le_mul htop hRatio,hd,hu⟩

/-- A common Euclidean lower separation forces a common lower separation
in all metrics of diameter one in the fixed class. -/
theorem fixedControl_exists_dist_lower (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : StrictMono η)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ ε > 0, ∀ θ : MetricSpace Carpet, HasQuasisymmetryControl η θ →
      diamIn[θ] (univ : Set Carpet) = 1 → ∀ x y : Carpet, δ ≤ dist x y →
        ε ≤ distIn[θ] x y := by
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  let R := Metric.diam (univ : Set Carpet)
  let t : ℝ≥0 := ⟨R / δ, div_nonneg Metric.diam_nonneg hδ.le⟩
  have hR (x y : Carpet) : dist x y ≤ R :=
    Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  let A := (η t : ℝ) + 1
  have hA : 0 < A := add_pos_of_nonneg_of_pos (η t).coe_nonneg zero_lt_one
  refine ⟨(1 / 4) / A, div_pos (by norm_num) hA, fun θ hθ hd x y hxy ↦ ?_⟩
  have hfar : ∃ z, (1 / 4 : ℝ) < distIn[θ] x z := by
    by_contra! h
    have hh := @Metric.diam_le_of_forall_dist_le Carpet univ pMetric[θ] (1/2) (by norm_num)
      (fun u _ v _ ↦ by
        have htri := @dist_triangle Carpet pMetric[θ] u x v
        rw [@dist_comm Carpet pMetric[θ] u x] at htri
        linarith only [htri, h u, h v])
    rw [hd] at hh
    norm_num at hh
  obtain ⟨z, hz⟩ := hfar
  have ht : dist x z ≤ t * dist x y := by
    change dist x z ≤ R / δ * dist x y
    have hh := mul_le_mul_of_nonneg_left hxy t.coe_nonneg
    change R / δ * δ ≤ R / δ * dist x y at hh
    rw [div_mul_cancel₀ _ hδ.ne'] at hh
    exact (hR x z).trans hh
  have hy : x ≠ y := (@dist_pos Carpet dCarpet _ _).mp (hδ.trans_le hxy)
  have hc := hθ.dist_le_mul hη x z y t hy ht
  apply (div_le_iff₀ hA).mpr
  have hn := @dist_nonneg Carpet pMetric[θ] x y
  dsimp only [A]
  nlinarith only [hz, hc, hn]

theorem carpetCellDiameter_pos {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {n : ℕ} (a : Vertex n) :
    0 < carpetCellDiameter θ a := by
  obtain ⟨_,_,_,hD⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  exact (hD n a).1

theorem carpetCellDiameter_subcell {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ)
    {k m : ℕ} (a : Vertex k) (b : Vertex m) (hD : 0 < diamIn[θ] (gridCellInCarpet a)) :
    carpetCellDiameter (normalizedGridMetric θ a hD) b =
      carpetCellDiameter θ (subcellVertex a b) / carpetCellDiameter θ a := by
  let D := carpetCellDiameter θ a
  let m₀ := normalizedGridMetric θ a hD
  have he : gridMapOnCarpet a '' gridCellInCarpet b = gridCellInCarpet (subcellVertex a b) := by
    rw [← range_gridMapOnCarpet b, ← range_comp, ← range_gridMapOnCarpet]
    exact congrArg range (funext fun x ↦ (gridMapOnCarpet_subcellVertex a b x).symm)
  have hb₀ : @Bornology.IsBounded Carpet pMetric[m₀].toBornology (gridCellInCarpet b) := by
    refine @IsCompact.isBounded Carpet pMetric[m₀] _ ?_
    rw [normalizedGridMetric_topology_eq hθ a hD]
    exact isCompact_gridCellInCarpet b
  have hb₁ := @IsCompact.isBounded Carpet pMetric[θ] _
    (hθ.isCompact (isCompact_gridCellInCarpet (subcellVertex a b)))
  apply le_antisymm
  · refine @Metric.diam_le_of_forall_dist_le Carpet _ pMetric[m₀] _
      (div_nonneg (@Metric.diam_nonneg Carpet _ pMetric[θ]) hD.le) fun x hx y hy ↦ ?_
    have hx' : gridMapOnCarpet a x ∈ gridCellInCarpet (subcellVertex a b) :=
      he ▸ mem_image_of_mem _ hx
    have hy' : gridMapOnCarpet a y ∈ gridCellInCarpet (subcellVertex a b) :=
      he ▸ mem_image_of_mem _ hy
    change distIn[normalizedGridMetric θ a hD] x y ≤ _
    rw [dist_normalizedGridMetric]
    exact div_le_div_of_nonneg_right
      (@Metric.dist_le_diam_of_mem Carpet _ _ _ pMetric[θ] hb₁ hx' hy') hD.le
  · apply (div_le_iff₀ hD).mpr
    refine @Metric.diam_le_of_forall_dist_le Carpet _ pMetric[θ] _
      (mul_nonneg (@Metric.diam_nonneg Carpet _ pMetric[m₀]) hD.le) fun x hx y hy ↦ ?_
    obtain ⟨x',hx',rfl⟩ := he.symm ▸ hx
    obtain ⟨y',hy',rfl⟩ := he.symm ▸ hy
    have hh := @Metric.dist_le_diam_of_mem Carpet _ _ _ pMetric[m₀] hb₀ hx' hy'
    change distIn[normalizedGridMetric θ a hD] x' y' ≤ _ at hh
    rw [dist_normalizedGridMetric] at hh
    exact (div_le_iff₀ hD).mp hh

end AttainmentCarpet
