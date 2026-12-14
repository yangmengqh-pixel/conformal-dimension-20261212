module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# A one-dimensional lower ball bound gives positive mass to continua

Pack disjoint balls at evenly spaced distances along a continuum inside
an arbitrary open neighborhood, then apply outer regularity.
-/

public section

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace AttainmentCarpet

theorem measure_continuum_ge_of_linear_ball_lower {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [μ.OuterRegular]
    {c R : ℝ} (hR : 0 < R)
    (hball : ∀ x r, 0 < r → r ≤ R → ENNReal.ofReal (c * r) ≤ μ (Metric.ball x r))
    {A : Set X} (hA : IsCompact A) (hConn : IsPreconnected A)
    {x y : X} (hx : x ∈ A) (hy : y ∈ A) :
    ENNReal.ofReal (c * dist x y / 2) ≤ μ A := by
  by_cases hxy : x = y
  · simp [hxy]
  rw [A.measure_eq_iInf_isOpen μ]
  refine le_iInf fun U ↦ le_iInf fun hAU ↦ le_iInf fun hU ↦ ?_
  obtain ⟨δ, hδ, hbuf⟩ := hA.exists_thickening_subset_open hU hAU
  let d := dist y x
  have hd : 0 < d := dist_pos.mpr (Ne.symm hxy)
  let ε := min δ R
  have hε : 0 < ε := lt_min hδ hR
  obtain ⟨N, hN⟩ := exists_nat_gt (d / (2 * ε))
  have hNpos : 0 < (N : ℝ) := (div_pos hd (by positivity)).trans hN
  let ρ := d / (2 * (N : ℝ))
  have hρ : 0 < ρ := div_pos hd (by positivity)
  have hρε : ρ < ε := by
    apply (div_lt_iff₀ (by positivity : 0 < 2 * (N : ℝ))).mpr
    have h := (div_lt_iff₀ (by positivity : 0 < 2 * ε)).mp hN
    nlinarith only [h]
  have hscale : 2 * (N : ℝ) * ρ = d := mul_div_cancel₀ _ (by positivity)
  have hD : Icc 0 d ⊆ (fun z : X ↦ dist z x) '' A := by
    have hf : Continuous (fun z : X ↦ dist z x) := continuous_id.dist continuous_const
    simpa only [dist_self] using hConn.intermediate_value hx hy hf.continuousOn
  have hcenters (i : Fin N) : ∃ z ∈ A, dist z x = 2 * ρ * (i.val : ℝ) := by
    apply hD
    refine ⟨by positivity, ?_⟩
    have hN' : (i.val : ℝ) ≤ N := by exact_mod_cast i.isLt.le
    have hi := mul_le_mul_of_nonneg_left hN' (show 0 ≤ 2 * ρ by positivity)
    nlinarith only [hi, hscale]
  choose b hb hdist using hcenters
  have hsep {i j : Fin N} (hij : i ≠ j) : 2 * ρ ≤ dist (b i) (b j) := by
    have hgap : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
      rcases lt_or_gt_of_ne (show i.val ≠ j.val from fun he ↦ hij (Fin.ext he)) with h | h
      · have hk : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
        have hneg := neg_le_abs ((i.val : ℝ) - j.val)
        linarith only [hk, hneg]
      · have hk : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt h
        have hpos := le_abs_self ((i.val : ℝ) - j.val)
        linarith only [hk, hpos]
    have hρ' : 0 ≤ 2 * ρ := by positivity
    calc
      _ ≤ (2 * ρ) * |(i.val : ℝ) - (j.val : ℝ)| := le_mul_of_one_le_right hρ' hgap
      _ = |dist (b i) x - dist (b j) x| := by
        rw [hdist, hdist, ← mul_sub, abs_mul, abs_of_nonneg hρ']
      _ ≤ _ := abs_dist_sub_le _ _ _
  have hpair : Pairwise (fun i j : Fin N ↦ Disjoint (Metric.ball (b i) ρ) (Metric.ball (b j) ρ)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun z hzi hzj ↦ ?_
    have hi := Metric.mem_ball.mp hzi
    have hj := Metric.mem_ball.mp hzj
    have ht := dist_triangle (b i) z (b j)
    rw [dist_comm (b i) z] at ht
    linarith only [hi, hj, ht, hsep hij]
  have hpack : (∑ _ : Fin N, ENNReal.ofReal (c * ρ)) ≤ μ U := calc
    _ ≤ ∑ i : Fin N, μ (Metric.ball (b i) ρ) :=
      Finset.sum_le_sum (fun i _ ↦ hball (b i) ρ hρ (hρε.le.trans (min_le_right _ _)))
    _ = μ (⋃ i ∈ (Finset.univ : Finset (Fin N)), Metric.ball (b i) ρ) :=
      (measure_biUnion_finset (fun _ _ _ _ hij ↦ hpair hij) fun _ _ ↦ Metric.isOpen_ball.measurableSet).symm
    _ ≤ _ := measure_mono (iUnion₂_subset fun i _ ↦
      (Metric.ball_subset_ball (hρε.le.trans (min_le_left _ _))).trans
        ((Metric.ball_subset_thickening (hb i) δ).trans hbuf))
  have hscale' : c * dist x y / 2 = (N : ℝ) * (c * ρ) := by
    rw [dist_comm x y]
    change c * d / 2 = _
    nlinarith only [hscale, congrArg (fun t ↦ c * t) hscale]
  rw [hscale', ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hpack

end AttainmentCarpet
