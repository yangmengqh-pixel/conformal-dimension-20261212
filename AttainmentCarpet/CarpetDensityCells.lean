module

public import AttainmentCarpet.CellBoundaries
public import AttainmentCarpet.DensityWindow
import Mathlib.Tactic.Positivity

/-!
# Selection of carpet cells at positive energy density

The compact comparison set avoids every cell perimeter. The selected closed
cells have relative error tending to zero for the sum of the two measures.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)

theorem exists_carpet_density_cells {θ : MetricSpace Carpet} {p C : ℝ}
    (hp : 0 ≤ p) (hC : 1 ≤ C) (hθ : IsQuasisymmetricIdentity dCarpet θ) :
    letI : MetricSpace Carpet := θ
    letI : PseudoMetricSpace Carpet := θ.toPseudoMetricSpace
    letI : TopologicalSpace Carpet := θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
    letI : MeasurableSpace Carpet := borel Carpet
    ∀ (σ ν : Measure Carpet), IsFiniteMeasure ν → ¬ σ ⟂ₘ ν →
    (∀ x : Carpet, ∀ r : ℝ, 0 < r → r ≤ Metric.diam (univ : Set Carpet) →
      ENNReal.ofReal (C⁻¹ * r ^ p) ≤ σ (Metric.ball x r) ∧
      σ (Metric.ball x r) ≤ ENNReal.ofReal (C * r ^ p)) →
    ∃ (E : Set Carpet) (a b : ℝ≥0∞) (k : ℕ → ℕ) (A : ∀ j, Vertex (k j)),
      E ⊆ cellPerimetersᶜ ∧ IsCompact E ∧ 0 < σ E ∧ 0 < a ∧ b < ⊤ ∧
      a • σ.restrict E ≤ ν.restrict E ∧ ν.restrict E ≤ b • σ.restrict E ∧
      ∀ j, j ≤ k j ∧ 0 < σ (gridCellInCarpet (A j)) ∧
        (σ + ν) (gridCellInCarpet (A j) \ E) <
          ENNReal.ofReal (((j : ℝ) + 1)⁻¹) * σ (gridCellInCarpet (A j)) := by
  let d : MetricSpace Carpet := dCarpet
  have hBase : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  have hCompact := @IsQuasisymmetricIdentity.isCompact Carpet d θ hθ univ
    (@isCompact_univ Carpet d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace hBase)
  let : MetricSpace Carpet := θ
  let : PseudoMetricSpace Carpet := θ.toPseudoMetricSpace
  let : PseudoEMetricSpace Carpet := θ.toPseudoMetricSpace.toPseudoEMetricSpace
  let : UniformSpace Carpet := θ.toPseudoMetricSpace.toUniformSpace
  let : TopologicalSpace Carpet := θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  let : MeasurableSpace Carpet := borel Carpet
  let : BorelSpace Carpet := ⟨rfl⟩
  let : CompactSpace Carpet := isCompact_univ_iff.mp hCompact
  intro σ ν hν hsing hreg
  let : IsFiniteMeasure ν := hν
  have hσ := (exists_gridCell_measure_diam_bounds hp hC hθ σ hreg).1
  let : IsFiniteMeasure σ := hσ
  obtain ⟨hm, hz⟩ := measurableSet_cellPerimeters_and_measure_zero hp hC hθ σ hreg
  obtain ⟨E, a, b, hEG, hE, hpos, ha, hb, hlo, hhi⟩ :=
    exists_isCompact_measure_comparison σ ν hsing hm.compl (by simpa only [compl_compl] using hz)
  have hsel (j : ℕ) : ∃ (n : ℕ) (v : Vertex n), j ≤ n ∧ 0 < σ (gridCellInCarpet v) ∧
      (σ + ν) (gridCellInCarpet v \ E) <
        ENNReal.ofReal (((j : ℝ) + 1)⁻¹) * σ (gridCellInCarpet v) := by
    have hε : 0 < ENNReal.ofReal (((j : ℝ) + 1)⁻¹) := ENNReal.ofReal_pos.mpr (by positivity)
    have hgood := eventually_exists_gridCell_small_relative_error hθ σ (σ + ν)
      hσ inferInstance inferInstance hE hpos _ hε
    obtain ⟨n, hj, v, hv, herror⟩ := ((eventually_ge_atTop j).and hgood).exists
    exact ⟨n, v, hj, hv, herror⟩
  choose k A hA using hsel
  exact ⟨E, a, b, k, A, hEG, hE, hpos, ha, hb, hlo, hhi, hA⟩

end AttainmentCarpet
