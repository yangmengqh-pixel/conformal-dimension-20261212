module

public import AttainmentCarpet.ColumnLogLimit

/-!
# A common null set for logarithmic column comparison

The almost-everywhere bound is chosen before the endpoints. Every
admissible segment on a good column then has the same zero status
at both endpoints.
-/

public section

open Set Filter MeasureTheory
open scoped Topology ENNReal

namespace AttainmentCarpet

theorem ae_column_log_bound
    (G : ℝ × ℝ → ℝ) (Segment : ℝ → ℝ → ℝ → Prop)
    (E : ℕ → ℕ → ℝ → ℝ≥0∞) {C : ℝ≥0∞} (hC : C < ∞)
    (hE : ∀ m j, Measurable (E m j))
    (hmono : ∀ m n, m ≤ n → ∀ᶠ j in atTop, ∀ t, E m j t ≤ E n j t)
    (hbound : ∀ m, liminf (fun j ↦ ∫⁻ t, E m j t) atTop ≤ C)
    (Bad : Set ℝ) (hBad : volume Bad = 0)
    (hpaths : ∀ t ∉ Bad, ∀ s₁ s₂ : ℝ, Segment t s₁ s₂ → s₁ < s₂ →
      0 ≤ G (t,s₁) ∧ 0 ≤ G (t,s₂) ∧
      ∀ (m : ℕ) (δ : ℝ), 0 < δ → ∀ᶠ j in atTop, ∃ u v L : ℝ,
        |u-(G (t,s₁)+1/((m:ℝ)+1))| ≤ δ ∧
        |v-(G (t,s₂)+1/((m:ℝ)+1))| ≤ δ ∧
        |L-(s₂-s₁)| ≤ δ ∧ (Real.log v-Real.log u)^2 ≤ L*(E m j t).toReal) :
    ∀ᵐ t : ℝ, ∃ M ≥ (0:ℝ), ∀ s₁ s₂ : ℝ, Segment t s₁ s₂ → s₁ < s₂ →
      ∀ m : ℕ, (Real.log (G (t,s₂)+1/((m:ℝ)+1))-
        Real.log (G (t,s₁)+1/((m:ℝ)+1)))^2 ≤ (s₂-s₁)*M := by
  have hgood := ae_iSup_liminf_lt_top_of_eventual_column_bound volume E hC hE hmono hbound
  have hgood' : ∀ᵐ t ∂(volume : Measure ℝ), t ∉ Bad := by
    rw [ae_iff]
    simpa only [not_notMem,Set.ofPred_mem_eq] using hBad
  filter_upwards [hgood,hgood'] with t ht htB
  let M := (⨆ m : ℕ, liminf (fun j ↦ E m j t) atTop)
  refine ⟨M.toReal,ENNReal.toReal_nonneg,?_⟩
  intro s₁ s₂ hseg hs m
  obtain ⟨h₁,h₂,h⟩ := hpaths t htB s₁ s₂ hseg hs
  have hr : 0 < 1 / ((m:ℝ)+1) := by positivity
  have hMt : M < ∞ := ht
  have hle : liminf (fun j ↦ E m j t) atTop ≤ M := le_iSup (fun b ↦ liminf (fun j ↦ E b j t) atTop) m
  exact (log_endpoint_sq_le_liminf_column_energy_of_approximations (fun j ↦ E m j t)
      (add_pos_of_nonneg_of_pos h₁ hr) (add_pos_of_nonneg_of_pos h₂ hr)
      (hle.trans_lt hMt) (h m)).trans
    (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono hMt.ne hle) (sub_nonneg.mpr hs.le))

end AttainmentCarpet
