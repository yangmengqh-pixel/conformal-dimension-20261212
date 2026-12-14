module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Regular

/-!
# A compact set with comparable energy and reference measures

The positive part of the Radon–Nikodym derivative admits a compact
positive-measure restriction on which it is bounded above and away from zero.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal

namespace AttainmentCarpet

theorem exists_isCompact_measure_comparison {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    (μ ν : Measure X) [IsFiniteMeasure μ] [IsFiniteMeasure ν] [μ.InnerRegularCompactLTTop]
    (hν : ¬ μ ⟂ₘ ν) {G : Set X} (hG : MeasurableSet G) (hfull : μ Gᶜ = 0) :
    ∃ (E : Set X) (a b : ℝ≥0∞), E ⊆ G ∧ IsCompact E ∧ 0 < μ E ∧
      0 < a ∧ b < ⊤ ∧ a • μ.restrict E ≤ ν.restrict E ∧ ν.restrict E ≤ b • μ.restrict E := by
  let g := ν.rnDeriv μ
  have hg : Measurable g := Measure.measurable_rnDeriv ν μ
  obtain ⟨S, hS, hS₀, hS₁⟩ := Measure.mutuallySingular_singularPart ν μ
  let T (n : ℕ) := (G ∩ S) ∩ g ⁻¹' Icc ((↑(n + 1) : ℝ≥0∞)⁻¹) (↑(n + 1))
  have hTm (n : ℕ) : MeasurableSet (T n) := (hG.inter hS).inter (hg measurableSet_Icc)
  have hT : ∃ n, 0 < μ (T n) := by
    by_contra! h
    have hUnion : μ (⋃ n, T n) = 0 :=
      measure_iUnion_null_iff.mpr (fun n ↦ le_antisymm (h n) zero_le)
    have hOutside : ∀ᵐ x ∂μ, x ∉ ⋃ n, T n := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hUnion
    have hGe : ∀ᵐ x ∂μ, x ∈ G := ae_iff.mpr hfull
    have hSe : ∀ᵐ x ∂μ, x ∈ S := ae_iff.mpr hS₁
    have hfinite : ∀ᵐ x ∂μ, g x ≠ ⊤ := Measure.rnDeriv_ne_top ν μ
    apply hν
    apply Measure.MutuallySingular.symm
    apply (Measure.rnDeriv_eq_zero ν μ).mp
    filter_upwards [hOutside, hGe, hSe, hfinite] with x hx hGx hSx hfx
    by_contra hpos
    have hgx : g x ≠ 0 := hpos
    obtain ⟨n, hn⟩ := ENNReal.exists_nat_gt
      ((max_lt hfx.lt_top (ENNReal.inv_ne_top.mpr hgx).lt_top).ne :
        max (g x) (g x)⁻¹ ≠ ⊤)
    have hnx : max (g x) (g x)⁻¹ ≤ (↑(n + 1) : ℝ≥0∞) :=
      hn.le.trans (Nat.cast_le.mpr (Nat.le_succ n))
    have hlo : (↑(n + 1) : ℝ≥0∞)⁻¹ ≤ g x := by
      rw [← inv_inv (g x)]
      exact ENNReal.inv_le_inv.mpr ((le_max_right _ _).trans hnx)
    exact hx <| mem_iUnion.mpr ⟨n, ⟨⟨hGx, hSx⟩, hlo, (le_max_left _ _).trans hnx⟩⟩
  obtain ⟨n, hn⟩ := hT
  obtain ⟨E, hET, hE, hEpos⟩ := (hTm n).exists_lt_isCompact_of_ne_top
    (measure_ne_top μ _) hn
  let b : ℝ≥0∞ := ↑(n + 1)
  let a := b⁻¹
  have hb : b < ⊤ := ENNReal.natCast_lt_top _
  have ha : 0 < a := pos_iff_ne_zero.mpr (ENNReal.inv_ne_zero.mpr hb.ne)
  have hEν : ν.restrict E = (μ.restrict E).withDensity g := by
    have hzero : (ν.singularPart μ).restrict E = 0 :=
      Measure.restrict_eq_zero.mpr (measure_mono_null (fun x hx ↦ (hET hx).1.2) hS₀)
    calc
      ν.restrict E = (ν.singularPart μ + μ.withDensity g).restrict E := by
        rw [Measure.singularPart_add_rnDeriv]
      _ = (μ.restrict E).withDensity g := by
        rw [Measure.restrict_add, hzero, zero_add, restrict_withDensity hE.measurableSet]
  have hLower : (fun _ : X ↦ a) ≤ᵐ[μ.restrict E] g :=
    (ae_restrict_iff' hE.measurableSet).mpr (Eventually.of_forall fun x hx ↦ (hET hx).2.1)
  have hUpper : g ≤ᵐ[μ.restrict E] (fun _ : X ↦ b) :=
    (ae_restrict_iff' hE.measurableSet).mpr (Eventually.of_forall fun x hx ↦ (hET hx).2.2)
  refine ⟨E, a, b, fun x hx ↦ (hET hx).1.1, hE, hEpos, ha, hb, ?_, ?_⟩
  · simpa only [hEν, withDensity_const] using withDensity_mono hLower
  · simpa only [hEν, withDensity_const] using withDensity_mono hUpper

end AttainmentCarpet
