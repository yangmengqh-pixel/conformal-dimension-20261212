module

public import AttainmentCarpet.WeightedScales
public import AttainmentCarpet.TwoPowerControl
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Quasisymmetry of the weighted carpet metric

Both distances from a common point use the same nested address.
The address product accumulated between the two separation scales
is bounded by powers of the smallest and largest letter weights.
-/

public section

open Set
open scoped NNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "nndistIn[" θ "]" => @nndist Carpet (@PseudoMetricSpace.toNNDist Carpet pMetric[θ])

private theorem blockSide_ratio_add (n j l : ℕ) :
    blockSide n (j+l) / blockSide n j = (blockBase n)⁻¹ ^ l := by
  have h := (blockBase_pos n).ne'
  simp only [blockSide,pow_add,mul_inv_rev,inv_pow]
  rw [mul_div_cancel_right₀ _ (inv_ne_zero (pow_ne_zero _ h))]

private theorem blockSide_ratio_sub (n j l : ℕ) :
    blockSide n j / blockSide n (j+l) = blockBase n ^ l := by
  have h : (blockSide n (j+l) / blockSide n j)⁻¹ = blockBase n ^ l := by
    rw [blockSide_ratio_add,inv_pow,inv_inv]
  simpa only [inv_div] using h

private theorem rpow_log_div_log_eq {x y : ℝ} (hx : 1 < x) (hy : 0 < y) :
    x ^ (Real.log y / Real.log x) = y := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hx),mul_div_left_comm,
    div_self (Real.log_pos hx).ne',mul_one,Real.exp_log hy]

private theorem addressWeight_le_twoPowers_canonical {n : ℕ} (hn : 0 < n) {r : Vertex n → ℝ}
    {a b : ℝ} (ha : 0 < a) (hr : ∀ i, a ≤ r i ∧ r i ≤ b)
    {x : Carpet} (A : BlockPointAddress n x) :
    let α := -(Real.log b / Real.log (blockBase n))
    let β := Real.log a⁻¹ / Real.log (blockBase n)
    ∀ k j : ℕ,
      blockWeight r k (A.cell k) ≤
        ((blockSide n k / blockSide n j)^α + (blockSide n k / blockSide n j)^β) *
          blockWeight r j (A.cell j) := by
  have hL₁ := one_lt_blockBase hn
  have hL₀ := blockBase_pos n
  have hab := (hr (cornerVertex n)).1.trans (hr (cornerVertex n)).2
  have hb₀ := ha.trans_le hab
  let α := -(Real.log b / Real.log (blockBase n))
  let β := Real.log a⁻¹ / Real.log (blockBase n)
  have hα' : (blockBase n)⁻¹ ^ α = b := by
    rw [Real.inv_rpow hL₀.le,← Real.rpow_neg hL₀.le]
    exact (by simpa only [α,neg_neg] using rpow_log_div_log_eq hL₁ hb₀)
  have hβ' : blockBase n ^ β = a⁻¹ := rpow_log_div_log_eq hL₁ (inv_pos.mpr ha)
  have hp (k : ℕ) : 0 < blockWeight r k (A.cell k) :=
    (pow_pos ha _).trans_le (blockWeight_bounds ha hr k (A.cell k)).1
  dsimp only
  intro k j
  rcases le_total j k with h | h
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    have hW := (blockPointAddress_weight_bounds ha hr A j l).2
    have hB : (blockSide n (j+l) / blockSide n j)^α = b^l := by
      rw [blockSide_ratio_add,← Real.rpow_natCast_mul (inv_nonneg.mpr hL₀.le),mul_comm,
        Real.rpow_mul_natCast (inv_nonneg.mpr hL₀.le),hα']
    rw [hB]
    exact hW.trans (by
      rw [mul_comm (blockWeight r j (A.cell j))]
      exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
        (Real.rpow_nonneg (div_nonneg (blockSide_pos _ _).le (blockSide_pos _ _).le) _)) (hp _).le)
  · obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
    have hW := (blockPointAddress_weight_bounds ha hr A k l).1
    have hB : (blockSide n k / blockSide n (k+l))^β = a⁻¹ ^ l := by
      rw [blockSide_ratio_sub,← Real.rpow_natCast_mul hL₀.le,mul_comm,Real.rpow_mul_natCast hL₀.le,hβ']
    rw [hB]
    have hW' : blockWeight r k (A.cell k) ≤ a⁻¹ ^ l * blockWeight r (k+l) (A.cell (k+l)) := by
      rw [inv_pow]
      exact (le_inv_mul_iff₀ (pow_pos ha _)).mpr (by simpa only [mul_comm] using hW)
    exact hW'.trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left
        (Real.rpow_nonneg (div_nonneg (blockSide_pos _ _).le (blockSide_pos _ _).le) _)) (hp _).le)

theorem weightedCarpetMetric_isQuasisymmetricIdentity {n : ℕ} (hn : 0 < n)
    {r : Vertex n → ℝ} (F : BlockBumpSystem r) (hr : ∀ i, 0 < r i ∧ r i < 1)
    (hH : ∀ i, r (horizontalMirror i) = r i) (hV : ∀ i, r (verticalMirror i) = r i) :
    IsQuasisymmetricIdentity dCarpet (weightedCarpetMetric hn F hr) := by
  let θ := weightedCarpetMetric hn F hr
  obtain ⟨a,b,ha,hab,hb,hrab⟩ := exists_cellWeight_bounds r hr
  let M := (b/a)^2
  have hM : 0 ≤ M := sq_nonneg _
  let C := max 1 (M*(1+M)/a)
  have hC : 0 < C := zero_lt_one.trans_le (le_max_left _ _)
  let K : ℝ≥0 := ⟨C/a,(div_pos hC ha).le⟩
  let D : ℝ≥0 := ⟨2 * blockBase n,(mul_pos zero_lt_two (blockBase_pos n)).le⟩
  have hK : 0 < K := div_pos hC ha
  have hD : 0 < D := mul_pos zero_lt_two (blockBase_pos n)
  have hclose (j : ℕ) (u v : BlockVertex n j) (h : (gridCellInCarpet u ∩ gridCellInCarpet v).Nonempty) :
      blockWeight r j u ≤ M * blockWeight r j v := blockWeight_le_of_overlap ha hrab hab hH hV h
  classical
  let A (x : Carpet) : BlockPointAddress n x := Classical.choice (nonempty_blockPointAddress n x)
  let α := -(Real.log b / Real.log (blockBase n))
  let β := Real.log a⁻¹ / Real.log (blockBase n)
  have hL₁ := one_lt_blockBase hn
  have hb₀ := ha.trans_le hab
  have hα : 0 < α := neg_pos.mpr (div_neg_of_neg_of_pos (Real.log_neg hb₀ hb) (Real.log_pos hL₁))
  have hβ : 0 < β :=
    div_pos (Real.log_pos ((one_lt_inv₀ ha).mpr (hab.trans_lt hb))) (Real.log_pos hL₁)
  obtain ⟨η,hη,hηeq⟩ := exists_twoPowerControl hK hD hα hβ
  have hη₀ : η 0 = 0 := by rw [hηeq]; simp [hα.ne',hβ.ne']
  have hdQ (x y z : Carpet) (hxz : x ≠ z) :
      weightedDistance F x y ≤ (η (nndistIn[dCarpet] x y / nndistIn[dCarpet] x z) : ℝ) *
        weightedDistance F x z := by
    by_cases hxy : x = y
    · subst y
      simp only [weightedDistance_self, nndist_self, zero_div,hη₀,NNReal.coe_zero,zero_mul,le_refl]
    obtain ⟨k,hk,hk'⟩ := exists_block_scale hn (gridSupDistance_pos hxy) (gridSupDistance_le_one x y)
    obtain ⟨j,hj,hj'⟩ := exists_block_scale hn (gridSupDistance_pos hxz) (gridSupDistance_le_one x z)
    let t := nndistIn[dCarpet] x y / nndistIn[dCarpet] x z
    let R := blockSide n k / blockSide n j
    have hxz' : 0 < distIn[dCarpet] x z := (@dist_pos Carpet dCarpet x z).mpr hxz
    have ht : (t : ℝ) * distIn[dCarpet] x z = distIn[dCarpet] x y := by
      change ((nndistIn[dCarpet] x y / nndistIn[dCarpet] x z : ℝ≥0) : ℝ) * dist x z = dist x y
      rw [NNReal.coe_div,coe_nndist,coe_nndist,div_mul_cancel₀ _ hxz'.ne']
    have hR : R ≤ (D*t : ℝ≥0) := by
      apply (div_le_iff₀ (blockSide_pos n j)).mpr
      calc
        _ ≤ gridSupDistance x y := hk
        _ ≤ dist x y := gridSupDistance_le_dist x y
        _ = (t : ℝ) * dist x z := ht.symm
        _ ≤ (t : ℝ) * (2 * (blockBase n * blockSide n j)) :=
          mul_le_mul_of_nonneg_left ((dist_le_two_gridSupDistance x z).trans
            (mul_le_mul_of_nonneg_left hj'.le zero_le_two)) t.coe_nonneg
        _ = _ := by change _ = (2 * blockBase n * (t : ℝ)) * _; ring
    have hR₀ : 0 ≤ R := div_nonneg (blockSide_pos n k).le (blockSide_pos n j).le
    have hpow : blockWeight r k ((A x).cell k) ≤
        (R^α + R^β) * blockWeight r j ((A x).cell j) := by
      exact addressWeight_le_twoPowers_canonical hn ha hrab (A x) k j
    have hlow := weightedDistance_ge_of_scale hn F hr (fun i ↦ (hrab i).1) ((A x).contains j) hj
    have hu := weightedDistance_le_of_scale F hr ha (fun i ↦ (hrab i).1) hM hclose (A x) k hk'
    have hPowLe := add_le_add (Real.rpow_le_rpow hR₀ hR hα.le) (Real.rpow_le_rpow hR₀ hR hβ.le)
    have hRj : 0 ≤ blockWeight r j ((A x).cell j) := (blockWeight_pos_le_one hr _ _).1.le
    have hη' : (η t : ℝ) = (C/a) * (((D*t : ℝ≥0) : ℝ)^α + ((D*t : ℝ≥0) : ℝ)^β) := by
      rw [hηeq,NNReal.coe_mul,NNReal.coe_add,NNReal.coe_rpow,NNReal.coe_rpow]
      rfl
    rw [hη']
    calc
      _ ≤ C * blockWeight r k ((A x).cell k) := hu
      _ ≤ C * ((((D*t : ℝ≥0) : ℝ)^α + ((D*t : ℝ≥0) : ℝ)^β) * blockWeight r j ((A x).cell j)) :=
        mul_le_mul_of_nonneg_left (hpow.trans (mul_le_mul_of_nonneg_right hPowLe hRj)) hC.le
      _ = (C/a) * ((((D*t : ℝ≥0) : ℝ)^α + ((D*t : ℝ≥0) : ℝ)^β)) *
          (a * blockWeight r j ((A x).cell j)) := by field_simp [ha.ne']
      _ ≤ _ := mul_le_mul_of_nonneg_left hlow (by positivity)
  have hcont : @Continuous Carpet Carpet topIn[dCarpet] topIn[θ] id := by
    apply (@Metric.continuous_iff Carpet Carpet pMetric[dCarpet] pMetric[θ] id).mpr
    intro x ε hε
    by_cases hx : ∃ z : Carpet, x ≠ z
    · obtain ⟨z,hxz⟩ := hx
      let g (v : ℝ≥0) : ℝ := η v
      have hg : Continuous g := NNReal.continuous_coe.comp η.continuous
      obtain ⟨ρ,hρ,hgρ⟩ := Metric.continuousAt_iff.mp (hg.continuousAt (x := 0)) ε hε
      have hd : 0 < dist x z := (@dist_pos Carpet dCarpet x z).mpr hxz
      refine ⟨ρ * dist x z,mul_pos hρ hd,fun y hy ↦ ?_⟩
      let t := nndistIn[dCarpet] x y / nndistIn[dCarpet] x z
      have ht : dist t 0 < ρ := by
        change |(t : ℝ) - 0| < ρ
        rw [sub_zero,abs_of_nonneg t.coe_nonneg]
        change ((nndist x y / nndist x z : ℝ≥0) : ℝ) < ρ
        rw [NNReal.coe_div,coe_nndist,coe_nndist]
        apply (div_lt_iff₀ hd).mpr
        simpa only [dist_comm x y] using hy
      have hηt : (η t : ℝ) < ε := by
        simpa only [Real.dist_eq,g,hη₀,NNReal.coe_zero,sub_zero,abs_of_nonneg (η t).coe_nonneg] using hgρ ht
      change weightedDistance F y x < ε
      rw [weightedDistance_comm F y x]
      exact ((hdQ x y z hxz).trans (mul_le_of_le_one_right (η t).coe_nonneg
        (weightedDistance_le_one F hr x z))).trans_lt hηt
    · refine ⟨1,zero_lt_one,fun y _ ↦ ?_⟩
      have he : x = y := by by_contra h; exact hx ⟨y,h⟩
      subst y
      change weightedDistance F x x < ε
      rw [weightedDistance_self]
      exact hε
  have hc : @CompactSpace Carpet topIn[dCarpet] := isCompact_iff_compactSpace.mp isCompact_carpet
  have ht₂ : @T2Space Carpet topIn[θ] := by
    let : UniformSpace Carpet := pMetric[θ].toUniformSpace
    let : @T0Space Carpet topIn[θ] := @MetricSpace.instT0Space Carpet θ
    infer_instance
  have hback : @Continuous Carpet Carpet topIn[θ] topIn[dCarpet] id :=
    @Continuous.continuous_symm_of_equiv_compact_to_t2 Carpet Carpet topIn[dCarpet] topIn[θ] hc ht₂
      (Equiv.refl Carpet) hcont
  refine ⟨hcont,hback,η,hη,fun x y z hxz ↦ ?_⟩
  apply NNReal.coe_le_coe.mp
  rw [NNReal.coe_div,@coe_nndist Carpet pMetric[θ] x y,@coe_nndist Carpet pMetric[θ] x z]
  change weightedDistance F x y / weightedDistance F x z ≤ _
  have hp : 0 < weightedDistance F x z := @dist_pos Carpet θ x z |>.mpr hxz
  exact (div_le_iff₀ hp).mpr (hdQ x y z hxz)

end AttainmentCarpet
