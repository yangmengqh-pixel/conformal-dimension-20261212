module

public import AttainmentCarpet.CriticalCellExpansion
public import AttainmentCarpet.RegularExponentUpper

/-!
# Ordinary conformal dimension and its fixed-control gap

Expansion of critical cut content gives additional decay in the block
generation. The lower diameter ratio converts that decay to a positive
gain in the Hausdorff dimension bound.
-/

public section

open Set
open scoped ENNReal NNReal BigOperators

namespace AttainmentCarpet

local notation "dCarpet" => euclideanCarpetMetric
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "pCrit" => conformalDimension

theorem exists_fixedControl_hausdorffDimension_gap (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : StrictMono η) :
    ∃ ε > (0:ℝ), ∀ θ : MetricSpace Carpet, HasQuasisymmetryControl η θ →
      ENNReal.ofReal (pCrit+ε) ≤ carpetHausdorffDimension θ := by
  obtain ⟨N,b,hN,hb,hex⟩ := exists_uniform_critical_cellExpansion η hη
  obtain ⟨a,ha,ha₁,hchild⟩ := exists_fixedControl_blockChild_diameter_lower η hη N
  obtain ⟨c,hc,hcW⟩ := exists_fixedControl_criticalCellCutContent_lower η hη
  have hp := zero_lt_one.trans one_lt_ahlforsRegularConformalDimension
  have hb₀ := zero_lt_one.trans hb
  have hlog := Real.log_neg ha ha₁
  let ε := Real.log b / (-Real.log a)
  have hε : 0 < ε := div_pos (Real.log_pos hb) (neg_pos.mpr hlog)
  have he : a ^ ε = b⁻¹ := by
    rw [Real.rpow_def_of_pos ha]
    have hh : Real.log a * ε = -Real.log b := by
      dsimp only [ε]
      rw [div_neg, mul_neg, ← mul_div_assoc, mul_comm (Real.log a),
        mul_div_cancel_right₀ _ hlog.ne]
    rw [hh,Real.exp_neg,Real.exp_log hb₀]
  refine ⟨ε,hε,fun θ hθ ↦ ?_⟩
  let D (k : ℕ) (u : BlockVertex N k) := carpetCellDiameter θ u
  let W (k : ℕ) (u : BlockVertex N k) := cellCutContent θ pCrit (k*N) u
  have hD (k : ℕ) (u : BlockVertex N k) : 0 < D k u := carpetCellDiameter_pos (hθ.quasisymmetric hη) u
  have hc' : 0 < c := hc.1
  have hWlo (k : ℕ) (u : BlockVertex N k) : c * D k u ^ pCrit ≤ W k u := hcW θ hθ _ _
  have hW (k : ℕ) (u : BlockVertex N k) : 0 < W k u :=
    (mul_pos hc' (Real.rpow_pos_of_pos (hD k u) _)).trans_le (hWlo k u)
  have hWup (k : ℕ) (u : BlockVertex N k) : W k u ≤ D k u ^ pCrit :=
    cellCutContent_le_cellPower θ pCrit _ _
  have hWsum (k : ℕ) (u : BlockVertex N k) :
      b * W k u ≤ ∑ v : Vertex N, W (k+1) (blockChildEquiv N k (u,v)) := by
    simpa only [W,blockChildEquiv,Equiv.trans_apply,subcellVertexEquiv_apply,
      cellCutContent_vertexDepthEquiv] using hex θ hθ (k*N) u
  let root : BlockVertex N 0 := vertexDepthEquiv (Nat.zero_mul N).symm (cornerVertex 0)
  let Mass := AdditiveCellMasses.ofPositiveWeights W hW
  have hmass (k : ℕ) (u : BlockVertex N k) :
      Mass.mass k u ≤ (b⁻¹)^k * (W k u / W 0 root) :=
    FiniteTree.splitMass_le_weight_div _ hW root (fun v ↦ blockVertex_zero_unique N v root) hb₀ hWsum k u
  have hgen : ∀ k (u : BlockVertex N k), a^k * D 0 root ≤ D k u := by
    intro k
    induction k with
    | zero =>
      intro u
      rw [blockVertex_zero_unique N u root,pow_zero,one_mul]
    | succ k ih =>
      intro u
      obtain ⟨⟨v,e⟩,rfl⟩ := (blockChildEquiv N k).surjective u
      rw [pow_succ]
      exact (by
        calc
          a^k*a*D 0 root = a*(a^k*D 0 root) := by ring
          _ ≤ a*D k v := mul_le_mul_of_nonneg_left (ih v) ha.le
          _ ≤ _ := hchild θ hθ k v e)
  let D₀ := D 0 root
  let C := (W 0 root * D₀^ε)⁻¹
  have hC : 0 < C := inv_pos.mpr (mul_pos (hW _ _) (Real.rpow_pos_of_pos (hD _ _) _))
  refine Mass.le_carpetHausdorffDimension hN hη hθ (add_pos hp hε) hC (fun k u ↦ ?_)
  have haD : a^k ≤ D k u / D₀ := (le_div_iff₀ (hD _ _)).mpr (hgen k u)
  have hdecay : (b⁻¹)^k ≤ (D k u / D₀)^ε := by
    have hh := Real.rpow_le_rpow (pow_nonneg ha.le _) haD hε.le
    rw [← Real.rpow_natCast a k,← Real.rpow_mul ha.le,mul_comm (k:ℝ),
      Real.rpow_mul_natCast ha.le ε k,he] at hh
    exact hh
  refine (hmass k u).trans ?_
  calc
    _ ≤ (D k u / D₀)^ε * (D k u ^ pCrit / W 0 root) :=
      mul_le_mul hdecay (div_le_div_of_nonneg_right (hWup k u) (hW _ _).le)
        (div_nonneg (hW _ _).le (hW _ _).le) (Real.rpow_nonneg (div_nonneg (hD _ _).le (hD _ _).le) _)
    _ = C * carpetCellDiameter θ u ^ (pCrit+ε) := by
      change (D k u / D₀)^ε * (D k u ^ pCrit / W 0 root) = C * D k u ^ (pCrit+ε)
      rw [Real.div_rpow (hD _ _).le (hD _ _).le,Real.rpow_add (hD _ _)]
      dsimp only [C]
      rw [mul_inv]
      ring

theorem conformalHausdorffDimension_le_ahlforsRegular :
    conformalHausdorffDimension ≤ ENNReal.ofReal pCrit := by
  have he : gridExponent ∈ admissibleExponents :=
    ⟨gridExponent_pos,dCarpet,⟨continuous_id,continuous_id,Homeomorph.refl ℝ≥0,strictMono_id,
      fun _ _ _ _ ↦ le_rfl⟩,exists_euclideanCarpet_regularMeasure⟩
  have hfin : conformalHausdorffDimension ≠ ⊤ :=
    ((conformalHausdorffDimension_le_regularExponent he).trans_lt ENNReal.ofReal_lt_top).ne
  have hh : conformalHausdorffDimension.toReal ≤ pCrit := by
    apply le_csInf ⟨gridExponent,he⟩
    intro s hs
    have hl := (ENNReal.toReal_le_toReal hfin ENNReal.ofReal_ne_top).mpr
      (conformalHausdorffDimension_le_regularExponent hs)
    rwa [ENNReal.toReal_ofReal hs.1.le] at hl
  simpa only [ENNReal.ofReal_toReal hfin] using ENNReal.ofReal_le_ofReal hh

theorem conformalHausdorffDimension_eq_ahlforsRegular :
    conformalHausdorffDimension = ENNReal.ofReal pCrit := by
  refine conformalHausdorffDimension_le_ahlforsRegular.antisymm ?_
  apply le_iInf₂
  intro θ hθ
  obtain ⟨η,hη,hcontrol⟩ := (hasQuasisymmetryControl_iff θ).mp hθ
  obtain ⟨ε,hε,hgap⟩ := exists_fixedControl_hausdorffDimension_gap η hη
  exact (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right hε.le)).trans (hgap θ hcontrol)

/-- The full Theorem 1.1 of the standalone manuscript dated 2026-12-12. -/
theorem conformal_dimension_theorem : conformalDimensionTheorem := by
  have hp := zero_lt_one.trans one_lt_ahlforsRegularConformalDimension
  have hq := conformalHausdorffDimension_eq_ahlforsRegular
  have hgap (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : StrictMono η) :
      ∃ ε : ℝ, 0 < ε ∧ ∀ θ : MetricSpace Carpet, HasQuasisymmetryControl η θ →
        conformalHausdorffDimension + ENNReal.ofReal ε ≤ carpetHausdorffDimension θ := by
    obtain ⟨ε,hε,he⟩ := exists_fixedControl_hausdorffDimension_gap η hη
    refine ⟨ε,hε,fun θ hθ ↦ ?_⟩
    rw [hq,← ENNReal.ofReal_add hp.le hε.le]
    exact he θ hθ
  refine ⟨?_,hq,?_,hgap,?_,nonattainment_theorem⟩
  · rw [hq,← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff hp).mpr one_lt_ahlforsRegularConformalDimension
  · rw [hq,← ENNReal.ofReal_ofNat 2]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_two).mpr conformalDimension_lt_two
  · intro θ hθ
    obtain ⟨η,hη,hh⟩ := (hasQuasisymmetryControl_iff θ).mp hθ
    obtain ⟨ε,hε,he⟩ := exists_fixedControl_hausdorffDimension_gap η hη
    rw [hq]
    exact ((ENNReal.ofReal_lt_ofReal_iff (add_pos hp hε)).mpr
      (lt_add_of_pos_right _ hε)).trans_le (he θ hh)

end AttainmentCarpet
