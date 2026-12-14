module

public import AttainmentCarpet.MixedCoverCapacity
public import AttainmentCarpet.FullRowCapacity
public import AttainmentCarpet.CriticalCapacity

/-!
# Critical cut content of each subtree

Normalized restrictions transport the weights on every finite horizon.
Consequently the uniform bound at the root supplies both diameter
bounds for the infimum of finite-horizon cut costs.
-/

public section

open Set Filter
open scoped NNReal BigOperators

namespace AttainmentCarpet

local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ

theorem eq_cornerVertex_zero (u : Vertex 0) : u = cornerVertex 0 := by
  apply eq_of_all_gridIndex_eq
  intro j
  have h := gridIndex_lt_pow u j
  rw [pow_zero] at h
  have h₀ : gridIndex (cornerVertex 0) j = 0 := by fin_cases j <;> rfl
  omega

theorem subcellVertex_zero {k : ℕ} (a : Vertex k) (v : Vertex 0) : subcellVertex a v = a := by
  apply eq_of_all_gridIndex_eq
  intro j
  have h := gridIndex_lt_pow v j
  rw [pow_zero] at h
  rw [gridIndex_subcellVertex,pow_zero,one_mul,show gridIndex v j = 0 by omega,add_zero]

/-- Diameter to the chosen power, the cost of stopping at a single cell. -/
@[expose] noncomputable def cellPower (θ : MetricSpace Carpet) (p : ℝ)
    (k : ℕ) (u : Vertex k) : ℝ := carpetCellDiameter θ u ^ p

theorem cellPower_nonneg (θ : MetricSpace Carpet) (p : ℝ) (k : ℕ) (u : Vertex k) :
    0 ≤ cellPower θ p k u := Real.rpow_nonneg (@Metric.diam_nonneg Carpet _ pMetric[θ]) _

/-- Infimum of the finite-horizon critical costs in the descendants of a cell. -/
@[expose] noncomputable def cellCutContent (θ : MetricSpace Carpet) (p : ℝ)
    (k : ℕ) (a : Vertex k) : ℝ :=
  FiniteTree.cutCost (fun j ↦ subcellVertexEquiv j 1) (cellPower θ p) k a

theorem cellCutContent_le_cellPower (θ : MetricSpace Carpet) (p : ℝ) (k : ℕ) (a : Vertex k) :
    cellCutContent θ p k a ≤ cellPower θ p k a :=
  FiniteTree.cutCost_le_cost _ (cellPower_nonneg θ p) k a

theorem cellCutContent_le_sum_children (θ : MetricSpace Carpet) (p : ℝ) (k : ℕ) (a : Vertex k) :
    cellCutContent θ p k a ≤ ∑ b : Vertex 1, cellCutContent θ p (k+1) (subcellVertex a b) :=
  FiniteTree.cutCost_le_sum_children _ (cellPower_nonneg θ p) k a

theorem cellCutContent_vertexDepthEquiv {k l : ℕ} (e : k = l) (θ : MetricSpace Carpet) (p : ℝ)
    (a : Vertex k) : cellCutContent θ p l (vertexDepthEquiv e a) = cellCutContent θ p k a := by
  subst l
  rfl

private theorem cutCostAt_vertexDepthEquiv {k l : ℕ} (e : k = l) (θ : MetricSpace Carpet)
    (p : ℝ) (N : ℕ) (a : Vertex k) :
    FiniteTree.cutCostAt (fun j ↦ subcellVertexEquiv j 1) (cellPower θ p) N l
      (vertexDepthEquiv e a) =
      FiniteTree.cutCostAt (fun j ↦ subcellVertexEquiv j 1) (cellPower θ p) N k a := by
  subst l
  rfl

private theorem cutCostAt_normalized {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity euclideanCarpetMetric θ) {k : ℕ} (a : Vertex k)
    (hD : 0 < carpetCellDiameter θ a) (p : ℝ) (N : ℕ) (l : ℕ) (b : Vertex l) :
    FiniteTree.cutCostAt (fun j ↦ subcellVertexEquiv j 1)
        (cellPower (normalizedGridMetric θ a hD) p) N l b =
      FiniteTree.cutCostAt (fun j ↦ subcellVertexEquiv j 1) (cellPower θ p) N
        (k+l) (subcellVertex a b) / cellPower θ p k a := by
  have hpow (l : ℕ) (b : Vertex l) :
      cellPower (normalizedGridMetric θ a hD) p l b =
        cellPower θ p (k+l) (subcellVertex a b) / cellPower θ p k a := by
    unfold cellPower
    rw [carpetCellDiameter_subcell hθ a b hD]
    exact Real.div_rpow (@Metric.diam_nonneg Carpet _ pMetric[θ]) hD.le p
  induction N generalizing l with
  | zero => exact hpow l b
  | succ N ih =>
    simp only [FiniteTree.cutCostAt,subcellVertexEquiv_apply,hpow,ih]
    conv_lhs =>
      arg 2
      enter [2,d]
      rw [← vertexDepthEquiv_subcellVertex_assoc,
        cutCostAt_vertexDepthEquiv]
    rw [← Finset.sum_div,div_eq_mul_inv,div_eq_mul_inv,
      ← min_mul_of_nonneg _ _ (inv_nonneg.mpr (cellPower_nonneg θ p k a)),← div_eq_mul_inv]

theorem cellCutContent_normalized {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity euclideanCarpetMetric θ) {k : ℕ} (a : Vertex k)
    (hD : 0 < carpetCellDiameter θ a) (p : ℝ) (l : ℕ) (b : Vertex l) :
    cellCutContent (normalizedGridMetric θ a hD) p l b =
      cellCutContent θ p (k+l) (subcellVertex a b) / cellPower θ p k a := by
  refine tendsto_nhds_unique
    (FiniteTree.cutCost_tendsto _ (cellPower_nonneg (normalizedGridMetric θ a hD) p) l b) ?_
  simpa only [cutCostAt_normalized hθ a hD p,cellCutContent] using
    (FiniteTree.cutCost_tendsto _ (cellPower_nonneg θ p) (k+l) (subcellVertex a b)).div_const
      (cellPower θ p k a)

theorem exists_fixedControl_cellCutContent_lower (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : StrictMono η)
    {p κ : ℝ} (hp : 1 ≤ p) (hκ : 0 < κ) (hI : ∀ n > 0, κ ≤ oppositeColumnCapacity n p) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ θ : MetricSpace Carpet, HasQuasisymmetryControl η θ →
      ∀ k (a : Vertex k), c * cellPower θ p k a ≤ cellCutContent θ p k a := by
  obtain ⟨c,hc,hcover⟩ := exists_fixedControl_mixedCover_lower η hη hp hκ hI
  refine ⟨c,hc,fun θ hθ k a ↦ ?_⟩
  let hQ := hθ.quasisymmetric hη
  have hD := carpetCellDiameter_pos hQ a
  let θ₀ := normalizedGridMetric θ a hD
  have hθ₀ := hθ.normalizedGridMetric hη a hD
  have hd := diam_normalizedGridMetric hQ a hD
  apply FiniteTree.le_cutCost
  intro N
  obtain ⟨P,hP,hcov,hcost⟩ := exists_gridCut_of_cutCostAt (cellPower_nonneg θ₀ p)
    N 0 (cornerVertex 0)
  have hlo := hcover θ₀ hθ₀ hd N P (by simpa only [Nat.zero_add] using fun w hw ↦ (hP w hw).1)
    (fun n hn v ↦ hcov n (by simpa only [Nat.zero_add] using hn) v (root_gridAncestor v))
  have hh := hlo.trans hcost
  rw [cutCostAt_normalized hQ a hD,subcellVertex_zero] at hh
  exact (le_div_iff₀ (Real.rpow_pos_of_pos hD p)).mp hh

theorem one_lt_ahlforsRegularConformalDimension : 1 < conformalDimension :=
  (by norm_num : (1:ℝ) < 3/2).trans_le three_halves_le_conformalDimension

theorem exists_fixedControl_criticalCellCutContent_lower (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : StrictMono η) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ θ : MetricSpace Carpet, HasQuasisymmetryControl η θ →
      ∀ k (a : Vertex k), c * cellPower θ conformalDimension k a ≤
        cellCutContent θ conformalDimension k a := by
  obtain ⟨κ,hκ,hI⟩ := exists_uniform_positive_capacity_at_conformalDimension
    one_lt_ahlforsRegularConformalDimension
  exact exists_fixedControl_cellCutContent_lower η hη one_lt_ahlforsRegularConformalDimension.le hκ hI

end AttainmentCarpet
