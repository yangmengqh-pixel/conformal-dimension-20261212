module

public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Tactic.Positivity

/-!
# Diagonal approximation for weak convergence

Finite measures admit a metrizable weak topology on a separable metric
space. Translate by a point mass before recording the mass and the
normalized probability measure.
-/

public section

open Filter Function MeasureTheory TopologicalSpace Topology
open scoped BoundedContinuousFunction NNReal Topology

namespace AttainmentCarpet

theorem finiteMeasure_metrizable {X : Type*} [MetricSpace X] [SeparableSpace X] [Nonempty X]
    [MeasurableSpace X] [BorelSpace X] : MetrizableSpace (FiniteMeasure X) := by
  let w : X := Classical.choice inferInstance
  let δ : FiniteMeasure X := ⟨Measure.dirac w, isFiniteMeasure_dirac⟩
  let shift (μ : FiniteMeasure X) := μ + δ
  have hnonzero (μ : FiniteMeasure X) : shift μ ≠ 0 := by
    intro h
    have hle : (δ : Measure X) ≤ (shift μ : Measure X) := by
      refine Measure.le_iff'.mpr fun S ↦ ?_
      rw [show shift μ = μ + δ from rfl, FiniteMeasure.toMeasure_add, add_apply]
      exact le_add_self
    have huniv := Measure.le_iff'.mp hle Set.univ
    rw [h, FiniteMeasure.toMeasure_zero] at huniv
    have hfalse : (Measure.dirac w) Set.univ ≤ 0 := huniv
    simp at hfalse
  let encode (μ : FiniteMeasure X) : ProbabilityMeasure X × ℝ≥0 :=
    ((shift μ).normalize, (shift μ).mass)
  have hcontShift : Continuous shift := continuous_id.add continuous_const
  have hencode {l : Filter (FiniteMeasure X)} {μ : FiniteMeasure X}
      (h : Tendsto encode l (𝓝 (encode μ))) : l ≤ 𝓝 μ := by
    have hn : Tendsto (fun q ↦ (shift q).normalize) l (𝓝 (shift μ).normalize) := by
      simpa only [Function.comp_def, encode] using ((continuous_fst.tendsto (encode μ)).comp h)
    have hm : Tendsto (fun q ↦ (shift q).mass) l (𝓝 (shift μ).mass) := by
      simpa only [Function.comp_def, encode] using ((continuous_snd.tendsto (encode μ)).comp h)
    have hshift : Tendsto shift l (𝓝 (shift μ)) :=
      (FiniteMeasure.tendsto_normalize_iff_tendsto (hnonzero μ)).mp
        ⟨hn, hm⟩
    apply tendsto_id'.mp
    apply FiniteMeasure.tendsto_iff_forall_integral_tendsto.mpr
    intro f
    have h := FiniteMeasure.tendsto_iff_forall_integral_tendsto.mp hshift f
    have hsplit (ν : FiniteMeasure X) :
        (∫ x, f x ∂(shift ν : Measure X)) =
          (∫ x, f x ∂(ν : Measure X)) + ∫ x, f x ∂(δ : Measure X) := by
      rw [show shift ν = ν + δ from rfl, FiniteMeasure.toMeasure_add,
        integral_add_measure (f.integrable (μ := (ν : Measure X)))
          (f.integrable (μ := (δ : Measure X)))]
    simp only [hsplit] at h
    simpa only [id_eq, add_sub_cancel_right] using h.sub_const (∫ x, f x ∂(δ : Measure X))
  have hcont : Continuous encode := by
    refine continuous_iff_continuousAt.mpr fun μ ↦ ?_
    exact (FiniteMeasure.tendsto_normalize_of_tendsto (hcontShift.tendsto μ) (hnonzero μ)).prodMk_nhds
      ((FiniteMeasure.continuous_mass.tendsto (shift μ)).comp (hcontShift.tendsto μ))
  have hind : IsInducing encode := isInducing_iff_nhds.mpr fun μ ↦
    ((tendsto_iff_comap.mp (hcont.tendsto μ))).antisymm
      (hencode (tendsto_iff_comap.mpr le_rfl))
  exact hind.isEmbedding.metrizableSpace

/-- Choose strictly increasing diagonal indices, with prescribed lower
bounds, from sequences that repeatedly approximate their row limits. -/
theorem exists_strictMono_diagonal_subseq {X : Type*} [TopologicalSpace X] [MetrizableSpace X]
    (u : ℕ → ℕ → X) (v : ℕ → X) (x : X) (k : ℕ → ℕ)
    (hv : Tendsto v atTop (𝓝 x))
    (h : ∀ j (W : Set X), W ∈ 𝓝 (v j) → ∃ᶠ n in atTop, u j n ∈ W) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ (∀ j, k j ≤ φ j) ∧ Tendsto (fun j ↦ u j (φ j)) atTop (𝓝 x) := by
  classical
  let : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  let r (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have hr (j : ℕ) : 0 < r j := by dsimp only [r]; positivity
  have hnear (j N : ℕ) : ∃ n, max (k j) N ≤ n ∧ dist (u j n) (v j) < r j := by
    have hf := h j (Metric.ball (v j) (r j)) (Metric.ball_mem_nhds _ (hr j))
    exact ((hf.and_eventually (eventually_ge_atTop (max (k j) N))).mono
      (fun _ hn ↦ ⟨hn.2, hn.1⟩)).exists
  choose n hn using hnear
  let φ : ℕ → ℕ := Nat.rec (n 0 0) (fun j a ↦ n (j + 1) (a + 1))
  have hφ (j : ℕ) : k j ≤ φ j ∧ dist (u j (φ j)) (v j) < r j := by
    cases j with
    | zero => exact ⟨(le_max_left _ _).trans (hn 0 0).1, (hn 0 0).2⟩
    | succ j =>
      exact ⟨(le_max_left _ _).trans (hn (j + 1) (φ j + 1)).1, (hn (j + 1) (φ j + 1)).2⟩
  refine ⟨φ, strictMono_nat_of_lt_succ (fun j ↦ ?_), fun j ↦ (hφ j).1, ?_⟩
  · exact (Nat.lt_succ_self _).trans_le ((le_max_right _ _).trans (hn (j + 1) (φ j + 1)).1)
  · have hlim : Tendsto (fun j ↦ dist (u j (φ j)) (v j)) atTop (𝓝 0) :=
      squeeze_zero (fun _ ↦ dist_nonneg) (fun j ↦ (hφ j).2.le) tendsto_one_div_add_atTop_nhds_zero_nat
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hlim.eventually_lt_const (half_pos hε),
      Metric.tendsto_nhds.mp hv (ε / 2) (half_pos hε)] with j h₁ h₂
    exact (dist_triangle (u j (φ j)) (v j) x).trans_lt (by linarith only [h₁, h₂])

end AttainmentCarpet
