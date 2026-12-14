module

public import Mathlib.MeasureTheory.Measure.Basic
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A slab bound forces linear oscillation on continua

At evenly spaced radii from one point of a continuum, choose centers for
disjoint balls. If the voltage oscillation is small, all balls lie in the
same slab, which contradicts the small-slab estimate when \(p < 2\).
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal

namespace AttainmentCarpet

private theorem exists_slab_packing_scale {p c M L : ℝ} (hp : p < 2) (hc : 0 < c) :
    ∃ (N : ℕ), 0 < N ∧ ∀ R : ℝ, 0 < R →
      M * (L + 2) * (R / (4 * (N : ℝ))) * R ^ (p - 1) <
        (N : ℝ) * c * (R / (4 * (N : ℝ))) ^ p := by
  have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (2 - p)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hp)).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN, hbig⟩ := ((eventually_gt_atTop (0 : ℕ)).and
    (hlim.eventually (eventually_gt_atTop (M * (L + 2) * (4 : ℝ) ^ (p - 1) / c)))).exists
  have hNpos : 0 < (N : ℝ) := by exact_mod_cast hN
  have hfour : 0 < (4 : ℝ) ^ (p - 1) := Real.rpow_pos_of_pos (by norm_num) _
  have hineq : M * (L + 2) < c * ((N : ℝ) ^ (2 - p) / (4 : ℝ) ^ (p - 1)) := by
    rw [← mul_div_assoc]
    exact (lt_div_iff₀ hfour).mpr (by
      have h := (div_lt_iff₀ hc).mp hbig
      rwa [mul_comm ((N : ℝ) ^ (2 - p)) c] at h)
  refine ⟨N, hN, fun R hR ↦ ?_⟩
  let r := R / (4 * (N : ℝ))
  have hr : 0 < r := div_pos hR (mul_pos (by norm_num) hNpos)
  have he : (N : ℝ) * c * r ^ p =
      (c * ((N : ℝ) ^ (2 - p) / (4 : ℝ) ^ (p - 1))) * (r * R ^ (p - 1)) := by
    have hrp : r ^ p = r ^ (p - 1) * r := by
      rw [← Real.rpow_add_one hr.ne', sub_add_cancel]
    have hrq : r ^ (p - 1) = R ^ (p - 1) /
        ((4 : ℝ) ^ (p - 1) * (N : ℝ) ^ (p - 1)) := by
      dsimp only [r]
      rw [Real.div_rpow hR.le (mul_nonneg (by norm_num) hNpos.le),
        Real.mul_rpow (by norm_num) hNpos.le]
    have hNp : (N : ℝ) ^ (2 - p) = (N : ℝ) / (N : ℝ) ^ (p - 1) := by
      rw [show 2 - p = 1 - (p - 1) by ring, Real.rpow_sub hNpos, Real.rpow_one]
    rw [hrp, hrq, hNp]
    field_simp [hfour.ne', (Real.rpow_pos_of_pos hNpos (p - 1)).ne']
  change M * (L + 2) * r * R ^ (p - 1) < (N : ℝ) * c * r ^ p
  rw [he, mul_assoc (M * (L + 2))]
  exact mul_lt_mul_of_pos_right hineq (mul_pos hr (Real.rpow_pos_of_pos hR _))

/-- In a diameter-one metric space, a Lipschitz voltage with the slab
bound has uniformly positive oscillation relative to the diameter of
every compact connected subset of the region where the slab bound holds. -/
theorem exists_diam_le_mul_voltageImage_diam_of_local_slab {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (hdiam : Metric.diam (univ : Set X) = 1) (μ : Measure X) (U : X → ℝ) (O D : Set X)
    {p c M L R₀ : ℝ} (hp : p < 2) (hc : 0 < c) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hR₀ : 0 < R₀) (hR₀₁ : R₀ ≤ 1)
    (hDO : ∀ x ∈ D, Metric.ball x R₀ ⊆ O)
    (hU : ∀ x ∈ O, ∀ y ∈ O, |U x - U y| ≤ L * dist x y)
    (hlower : ∀ x r, 0 < r → r ≤ 1 → ENNReal.ofReal (c * r ^ p) ≤ μ (Metric.ball x r))
    (hslab : ∀ x ∈ D, ∀ R, 0 < R → R ≤ R₀ → ∀ z r, 0 < r →
      μ {y | y ∈ Metric.ball x R ∧ |U y - z| < r} ≤ ENNReal.ofReal (M * r * R ^ (p - 1))) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Set X}, E ⊆ D → IsCompact E → IsPreconnected E →
      Metric.diam E ≤ C * Metric.diam (U '' E) := by
  classical
  obtain ⟨N, hN, hcompare⟩ := exists_slab_packing_scale (M := M) (L := L) hp hc
  have hN₁ : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := zero_lt_one.trans_le hN₁
  have hfour : 0 < 4 * (N : ℝ) := mul_pos (by norm_num) hNpos
  let C := (4 * (N : ℝ)) / R₀
  have hC : 0 < C := div_pos hfour hR₀
  have hUc : ContinuousOn U O := by
    have hLip : LipschitzOnWith (NNReal.mk L hL) U O :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ by rw [Real.dist_eq]; exact hU x hx y hy
    exact hLip.continuousOn
  have hDO' : D ⊆ O := fun x hx ↦ hDO x hx (Metric.mem_ball_self hR₀)
  refine ⟨C, hC, fun {E} hED hEc hConn ↦ ?_⟩
  have hBound := (hEc.image_of_continuousOn (hUc.mono (hED.trans hDO'))).isBounded
  apply Metric.diam_le_of_forall_dist_le (mul_nonneg hC.le Metric.diam_nonneg)
  intro x hx y hy
  by_cases hxy : x = y
  · rw [hxy, dist_self]
    exact mul_nonneg hC.le Metric.diam_nonneg
  have hdpos : 0 < dist y x := dist_pos.mpr (fun h ↦ hxy h.symm)
  have hd₁ : dist y x ≤ 1 := by
    rw [← hdiam]
    exact Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
  let R := min R₀ (dist y x)
  have hR : 0 < R := lt_min hR₀ hdpos
  have hR₁ : R ≤ 1 := (min_le_left _ _).trans hR₀₁
  have hRd : R₀ * dist y x ≤ R :=
    le_min (mul_le_of_le_one_right hR₀.le hd₁) (mul_le_of_le_one_left hdpos.le hR₀₁)
  let ρ := R / (4 * (N : ℝ))
  have hρ : 0 < ρ := div_pos hR hfour
  have hρeq : (4 * (N : ℝ)) * ρ = R := by
    dsimp only [ρ]
    exact mul_div_cancel₀ _ hfour.ne'
  have hρ₄ : 4 * ρ ≤ R := by
    have hh := mul_le_mul_of_nonneg_right (show (4 : ℝ) ≤ 4 * ↑N by linarith only [hN₁]) hρ.le
    exact hh.trans_eq hρeq
  have hρ₁ : ρ ≤ 1 := by linarith only [hρ₄, hρ, hR₁]
  have hsmall : ¬ Metric.diam (U '' E) ≤ ρ := by
    intro hosc
    have hcont : Continuous (fun z : X ↦ dist z x) := continuous_id.dist continuous_const
    have hinterval : Icc 0 (dist y x) ⊆ (fun z : X ↦ dist z x) '' E := by
      simpa only [dist_self] using hConn.intermediate_value hx hy
        hcont.continuousOn
    have hcenters (i : Fin N) : ∃ z ∈ E, dist z x = 2 * ρ * (i.val : ℝ) := by
      apply hinterval
      refine ⟨by positivity, ?_⟩
      have hiN : (i.val : ℝ) ≤ N := by exact_mod_cast i.isLt.le
      have hi := mul_le_mul_of_nonneg_left hiN (mul_nonneg zero_le_two hρ.le)
      have hRhalf : 2 * ρ * (N : ℝ) = R / 2 := by linarith only [hρeq]
      exact (hi.trans_eq hRhalf).trans ((half_le_self hR.le).trans (min_le_right _ _))
    choose b hb hbDist using hcenters
    have hsep {i j : Fin N} (hij : i ≠ j) : 2 * ρ ≤ dist (b i) (b j) := by
      have hval : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
      have hgap : (1 : ℝ) ≤ |(i.val : ℝ) - (j.val : ℝ)| := by
        rcases lt_or_gt_of_ne hval with h | h
        · have hs : (i.val : ℝ) + 1 ≤ j.val := by exact_mod_cast Nat.succ_le_of_lt h
          have hneg := neg_le_abs ((i.val : ℝ) - j.val)
          linarith only [hs, hneg]
        · have hs : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast Nat.succ_le_of_lt h
          have hpos := le_abs_self ((i.val : ℝ) - j.val)
          linarith only [hs, hpos]
      have hn : 0 ≤ 2 * ρ := mul_nonneg zero_le_two hρ.le
      calc
        2 * ρ ≤ (2 * ρ) * |(i.val : ℝ) - (j.val : ℝ)| := le_mul_of_one_le_right hn hgap
        _ = |dist (b i) x - dist (b j) x| := by
          rw [hbDist, hbDist, ← mul_sub, abs_mul, abs_of_nonneg hn]
        _ ≤ _ := abs_dist_sub_le _ _ _
    have hpair : Pairwise (fun i j : Fin N ↦ Disjoint (Metric.ball (b i) ρ) (Metric.ball (b j) ρ)) := by
      intro i j hij
      refine Set.disjoint_left.mpr fun z hzi hzj ↦ ?_
      have hi := Metric.mem_ball.mp hzi
      have hj := Metric.mem_ball.mp hzj
      have ht := dist_triangle (b i) z (b j)
      rw [dist_comm (b i) z] at ht
      linarith only [hi, hj, ht, hsep hij]
    let S := {z | z ∈ Metric.ball x R ∧ |U z - U x| < (L + 2) * ρ}
    have hball (i : Fin N) : Metric.ball (b i) ρ ⊆ S := by
      intro z hz
      have hiN : (i.val : ℝ) ≤ N := by exact_mod_cast i.isLt.le
      have hd : dist (b i) x ≤ R / 2 := by
        rw [hbDist]
        have hi := mul_le_mul_of_nonneg_left hiN (mul_nonneg zero_le_two hρ.le)
        linarith only [hi, hρeq]
      have ht := dist_triangle z (b i) x
      have hzρ := Metric.mem_ball.mp hz
      have hzR : z ∈ Metric.ball x R :=
        Metric.mem_ball.mpr (by linarith only [hd, ht, hzρ, hρ₄, hρ])
      refine ⟨hzR, ?_⟩
      have hv : |U (b i) - U x| ≤ ρ :=
        (Metric.dist_le_diam_of_mem hBound (mem_image_of_mem _ (hb i)) (mem_image_of_mem _ hx)).trans hosc
      have htU : |U z - U x| ≤ |U z - U (b i)| + |U (b i) - U x| := by
        simpa only [Real.dist_eq] using dist_triangle (U z) (U (b i)) (U x)
      have hzO := hDO x (hED hx) (Metric.ball_subset_ball (min_le_left _ _) hzR)
      have hzU := (hU z hzO (b i) (hDO' (hED (hb i)))).trans
        (mul_le_mul_of_nonneg_left hzρ.le hL)
      linarith only [htU, hzU, hv, hρ]
    have hpack : (∑ _ : Fin N, ENNReal.ofReal (c * ρ ^ p)) ≤ μ S := calc
      _ ≤ ∑ i : Fin N, μ (Metric.ball (b i) ρ) :=
        Finset.sum_le_sum (fun i _ ↦ hlower (b i) ρ hρ hρ₁)
      _ = μ (⋃ i ∈ (Finset.univ : Finset (Fin N)), Metric.ball (b i) ρ) :=
        (measure_biUnion_finset (fun _ _ _ _ hij ↦ hpair hij) fun _ _ ↦
          Metric.isOpen_ball.measurableSet).symm
      _ ≤ _ := measure_mono (iUnion₂_subset fun i _ ↦ hball i)
    have hcap : μ S ≤ ENNReal.ofReal (M * ((L + 2) * ρ) * R ^ (p - 1)) :=
      hslab x (hED hx) R hR (min_le_left _ _) (U x) ((L + 2) * ρ)
        (mul_pos (by linarith only [hL]) hρ)
    have hreal : (N : ℝ) * c * ρ ^ p ≤ M * ((L + 2) * ρ) * R ^ (p - 1) := by
      apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      rw [mul_assoc, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
      have hsum : (N : ℝ≥0∞) * ENNReal.ofReal (c * ρ ^ p) ≤ μ S := by
        simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hpack
      exact hsum.trans hcap
    exact (hcompare R hR).not_ge (by
      rw [mul_assoc M (L + 2)]
      exact hreal)
  have hfinal : R₀ * dist y x ≤ (4 * (N : ℝ)) * Metric.diam (U '' E) := calc
    _ ≤ R := hRd
    _ = (4 * (N : ℝ)) * ρ := hρeq.symm
    _ ≤ _ := mul_le_mul_of_nonneg_left (le_of_not_ge hsmall) hfour.le
  change dist x y ≤ (4 * (N : ℝ) / R₀) * Metric.diam (U '' E)
  rw [dist_comm, div_mul_eq_mul_div]
  exact (le_div_iff₀ hR₀).mpr (by simpa only [mul_comm R₀] using hfinal)

theorem exists_diam_le_mul_voltageImage_diam_of_slab {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    (hdiam : Metric.diam (univ : Set X) = 1) (μ : Measure X) (U : X → ℝ) (D : Set X)
    {p c M L R₀ : ℝ} (hp : p < 2) (hc : 0 < c) (hM : 0 ≤ M) (hL : 0 ≤ L)
    (hR₀ : 0 < R₀) (hR₀₁ : R₀ ≤ 1) (hU : ∀ x y, |U x - U y| ≤ L * dist x y)
    (hlower : ∀ x r, 0 < r → r ≤ 1 → ENNReal.ofReal (c * r ^ p) ≤ μ (Metric.ball x r))
    (hslab : ∀ x ∈ D, ∀ R, 0 < R → R ≤ R₀ → ∀ z r, 0 < r →
      μ {y | y ∈ Metric.ball x R ∧ |U y - z| < r} ≤ ENNReal.ofReal (M * r * R ^ (p - 1))) :
    ∃ C : ℝ, 0 < C ∧ ∀ {E : Set X}, E ⊆ D → IsCompact E → IsPreconnected E →
      Metric.diam E ≤ C * Metric.diam (U '' E) :=
  exists_diam_le_mul_voltageImage_diam_of_local_slab hdiam μ U univ D hp hc hM hL hR₀ hR₀₁
    (fun _ _ ↦ subset_univ _) (fun x _ y _ ↦ hU x y) hlower hslab

end AttainmentCarpet
