module

public import AttainmentCarpet.CellCutContent
public import AttainmentCarpet.CarpetGenerationSums
public import AttainmentCarpet.CellMassBallBounds
public import AttainmentCarpet.Nonattainment
import Mathlib.Topology.Metrizable.Basic

/-!
# Uniform expansion of critical cut content

A sequence of near-additive root contents would yield an additive
limit under normalized metric compactness. Its cylinder masses
would produce a critical Ahlfors regular measure.
-/

public section

open Set Filter Function
open scoped NNReal BigOperators Topology

namespace AttainmentCarpet

local notation "dCarpet" => euclideanCarpetMetric
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "pCrit" => conformalDimension

private theorem cellDiameter_tendsto_of_uniformMetric {η : ℝ≥0 ≃ₜ ℝ≥0} (hη : StrictMono η)
    (θ : ℕ → MetricSpace Carpet) (θ₀ : MetricSpace Carpet)
    (hθ : ∀ i, HasQuasisymmetryControl η (θ i)) (hθ₀ : HasQuasisymmetryControl η θ₀)
    (hu : TendstoUniformly (fun i (uv : Carpet × Carpet) ↦ distIn[θ i] uv.1 uv.2)
      (fun uv ↦ distIn[θ₀] uv.1 uv.2) atTop) {k : ℕ} (a : Vertex k) :
    Tendsto (fun i ↦ carpetCellDiameter (θ i) a) atTop (𝓝 (carpetCellDiameter θ₀ a)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [Metric.tendstoUniformly_iff.mp hu (ε/2) (half_pos hε)] with i hi
  have hb (m : MetricSpace Carpet) (hm : HasQuasisymmetryControl η m) :
      @Bornology.IsBounded Carpet pMetric[m].toBornology (gridCellInCarpet a) :=
    @IsCompact.isBounded Carpet pMetric[m] _
      ((hm.quasisymmetric hη).isCompact (isCompact_gridCellInCarpet a))
  have hl : carpetCellDiameter (θ i) a ≤ carpetCellDiameter θ₀ a+ε/2 := by
    refine @Metric.diam_le_of_forall_dist_le Carpet _ pMetric[θ i] _
      (add_nonneg (@Metric.diam_nonneg Carpet _ pMetric[θ₀]) (half_pos hε).le) ?_
    intro u hu v hv
    have hh := abs_lt.mp (by simpa only [Real.dist_eq] using hi (u,v))
    have hd := @Metric.dist_le_diam_of_mem Carpet _ u v pMetric[θ₀] (hb θ₀ hθ₀) hu hv
    change distIn[θ₀] u v ≤ carpetCellDiameter θ₀ a at hd
    linarith only [hh.1,hd]
  have hr : carpetCellDiameter θ₀ a ≤ carpetCellDiameter (θ i) a+ε/2 := by
    refine @Metric.diam_le_of_forall_dist_le Carpet _ pMetric[θ₀] _
      (add_nonneg (@Metric.diam_nonneg Carpet _ pMetric[θ i]) (half_pos hε).le) ?_
    intro u hu v hv
    have hh := abs_lt.mp (by simpa only [Real.dist_eq] using hi (u,v))
    have hd := @Metric.dist_le_diam_of_mem Carpet _ u v pMetric[θ i] (hb (θ i) (hθ i)) hu hv
    change distIn[θ i] u v ≤ carpetCellDiameter (θ i) a at hd
    linarith only [hh.2,hd]
  rw [Real.dist_eq]
  exact abs_lt.mpr ⟨by linarith only [hε,hr],by linarith only [hε,hl]⟩

private theorem exists_uniform_critical_rootExpansion
    (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : StrictMono η) :
    ∃ (N : ℕ) (b : ℝ), 0 < N ∧ 1 < b ∧
      ∀ θ : MetricSpace Carpet, HasQuasisymmetryControl η θ →
        diamIn[θ] (univ : Set Carpet) = 1 →
          b * cellCutContent θ pCrit 0 (cornerVertex 0) ≤
            ∑ a : Vertex N, cellCutContent θ pCrit N a := by
  classical
  by_contra! h
  let δ (j : ℕ) : ℝ := 1/((j:ℝ)+1)
  have hp : 0 < pCrit := zero_lt_one.trans one_lt_ahlforsRegularConformalDimension
  obtain ⟨c,hc,hlo⟩ := exists_fixedControl_criticalCellCutContent_lower η hη
  have hc' : 0 < c := hc.1
  have he (j : ℕ) := h (j+1) (1+δ j) (by omega)
    (lt_add_of_pos_right 1 (by dsimp only [δ]; positivity))
  choose θ hθ hd hbad using he
  let m (j : ℕ) := cellCutContent (θ j) pCrit 0 (cornerVertex 0)
  have hmlo (j : ℕ) : c ≤ m j := by
    have hh := hlo (θ j) (hθ j) 0 (cornerVertex 0)
    simpa only [cellPower,carpetCellDiameter_corner_zero,hd j,Real.one_rpow,mul_one] using hh
  have hmup (j : ℕ) : m j ≤ 1 := by
    have hh := cellCutContent_le_cellPower (θ j) pCrit 0 (cornerVertex 0)
    simpa only [cellPower,carpetCellDiameter_corner_zero,hd j,Real.one_rpow] using hh
  have hm (j : ℕ) : 0 < m j := hc'.trans_le (hmlo j)
  let W (j k : ℕ) (a : Vertex k) := cellCutContent (θ j) pCrit k a / m j
  have hWlo (j k : ℕ) (a : Vertex k) : c * cellPower (θ j) pCrit k a ≤ W j k a := by
    have hpos : 0 ≤ c * cellPower (θ j) pCrit k a :=
      mul_nonneg hc'.le (cellPower_nonneg _ _ _ _)
    apply (le_div_iff₀ (hm j)).mpr
    exact (mul_le_of_le_one_right hpos (hmup j)).trans (hlo _ (hθ j) _ _)
  have hWup (j k : ℕ) (a : Vertex k) : W j k a ≤ c⁻¹ * cellPower (θ j) pCrit k a := by
    exact (div_le_div_of_nonneg_right (cellCutContent_le_cellPower _ _ _ _) (hm j).le).trans
      ((div_le_div_of_nonneg_left (cellPower_nonneg _ _ _ _) hc' (hmlo j)).trans_eq (by ring))
  have hroot (j : ℕ) : W j 0 (cornerVertex 0) = 1 := div_self (hm j).ne'
  have hsum (j k : ℕ) (a : Vertex k) : W j k a ≤ ∑ b : Vertex 1, W j (k+1) (subcellVertex a b) := by
    dsimp only [W]
    rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (cellCutContent_le_sum_children _ _ _ _) (hm j).le
  have hdiam (j k : ℕ) (a : Vertex k) : carpetCellDiameter (θ j) a ≤ 1 := by
    rw [← hd j]
    exact @Metric.diam_mono Carpet pMetric[θ j] _ _ (subset_univ _)
      (@IsCompact.isBounded Carpet pMetric[θ j] _ ((hθ j).quasisymmetric hη |>.isCompact
        (isCompact_univ_iff.mpr (isCompact_iff_compactSpace.mp isCompact_carpet))))
  let Seq (j : ℕ) (a : CarpetGridNode) : Icc (0:ℝ) c⁻¹ :=
    ⟨W j a.1 a.2, (mul_nonneg hc'.le (cellPower_nonneg _ _ _ _)).trans (hWlo j a.1 a.2),
      (hWup j a.1 a.2).trans (mul_le_of_le_one_right (inv_nonneg.mpr hc'.le)
        (by rw [cellPower,← Real.one_rpow pCrit]; exact
          Real.rpow_le_rpow (@Metric.diam_nonneg Carpet _ pMetric[θ j]) (hdiam j a.1 a.2) hp.le))⟩
  obtain ⟨θ₀,φ,hφ,hθ₀,_,hmetric⟩ := exists_fixedControl_uniformMetric_subseq η hη θ hθ hd
  let : CompactSpace (Icc (0:ℝ) c⁻¹) := isCompact_iff_compactSpace.mp isCompact_Icc
  obtain ⟨A,ψ,hψ,hA⟩ := CompactSpace.tendsto_subseq (fun i ↦ Seq (φ i))
  let idx (i : ℕ) := φ (ψ i)
  have hidx : StrictMono idx := hφ.comp hψ
  let V (k : ℕ) (a : Vertex k) : ℝ := (A ⟨k,a⟩).val
  have hlim (k : ℕ) (a : Vertex k) : Tendsto (fun i ↦ W (idx i) k a) atTop (𝓝 (V k a)) :=
    (continuous_subtypeVal.tendsto _).comp (tendsto_pi_nhds.mp hA ⟨k,a⟩)
  have hu : TendstoUniformly (fun i (uv : Carpet × Carpet) ↦ distIn[θ (idx i)] uv.1 uv.2)
      (fun uv ↦ distIn[θ₀] uv.1 uv.2) atTop := by
    rw [Metric.tendstoUniformly_iff] at hmetric ⊢
    intro ε hε
    exact hψ.tendsto_atTop.eventually (hmetric ε hε)
  have hpow (k : ℕ) (a : Vertex k) :
      Tendsto (fun i ↦ cellPower (θ (idx i)) pCrit k a) atTop (𝓝 (cellPower θ₀ pCrit k a)) :=
    (cellDiameter_tendsto_of_uniformMetric hη _ θ₀ (fun i ↦ hθ (idx i)) hθ₀ hu a).rpow_const
      (Or.inr hp.le)
  have hVlo (k : ℕ) (a : Vertex k) : c * cellPower θ₀ pCrit k a ≤ V k a :=
    le_of_tendsto_of_tendsto' ((hpow k a).const_mul c) (hlim k a) fun i ↦ hWlo (idx i) k a
  have hVup (k : ℕ) (a : Vertex k) : V k a ≤ c⁻¹ * cellPower θ₀ pCrit k a :=
    le_of_tendsto_of_tendsto' (hlim k a) ((hpow k a).const_mul c⁻¹) fun i ↦ hWup (idx i) k a
  have hVroot (a : Vertex 0) : V 0 a = 1 := by
    rw [eq_cornerVertex_zero a]
    exact tendsto_nhds_unique (hlim _ _) (by simp only [hroot]; exact tendsto_const_nhds)
  have hbad' (j : ℕ) : (∑ a : Vertex (j+1), W j (j+1) a) ≤ 1+δ j := by
    dsimp only [W]
    rw [← Finset.sum_div]
    exact (div_le_iff₀ (hm j)).mpr (hbad j).le
  have hVadd (k : ℕ) (a : Vertex k) : (∑ b : Vertex 1, V (k+1) (subcellVertex a b)) = V k a := by
    have hT : Tendsto (fun i ↦ ∑ b : Vertex 1, W (idx i) (k+1) (subcellVertex a b))
        atTop (𝓝 (∑ b : Vertex 1, V (k+1) (subcellVertex a b))) :=
      tendsto_finsetSum _ (fun b _ ↦ hlim _ _)
    apply le_antisymm _ (le_of_tendsto_of_tendsto' (hlim k a) hT (fun i ↦ hsum (idx i) k a))
    apply sub_nonpos.mp
    have hδ : Tendsto (fun i ↦ δ (idx i)) atTop (𝓝 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hidx.tendsto_atTop
    refine le_of_tendsto_of_tendsto (hT.sub (hlim k a)) hδ ?_
    filter_upwards [hidx.tendsto_atTop.eventually (eventually_ge_atTop k)] with i hi
    have hlocal := grid_localLoss_le_total (W (idx i)) (hsum (idx i)) (idx i+1) k (by omega) a
    rw [hroot] at hlocal
    linarith only [hlocal,hbad' (idx i)]
  let Mass := AdditiveCellMasses.ofGrid V
    (fun k a ↦ (mul_nonneg hc'.le (cellPower_nonneg _ _ _ _)).trans (hVlo k a)) hVroot hVadd
  apply nonattainment_theorem θ₀ (hθ₀.quasisymmetric hη)
  refine Mass.hasAhlforsRegularMeasure Nat.one_pos hη hθ₀ hp (inv_pos.mpr hc') hc' ?_ ?_
  · intro k a
    have hh := hVup k (vertexDepthEquiv (Nat.mul_one k) a)
    simpa only [Mass,AdditiveCellMasses.ofGrid,cellPower,carpetCellDiameter_vertexDepthEquiv] using hh
  · intro k a
    have hh := hVlo k (vertexDepthEquiv (Nat.mul_one k) a)
    simpa only [Mass,AdditiveCellMasses.ofGrid,cellPower,carpetCellDiameter_vertexDepthEquiv] using hh

theorem exists_uniform_critical_cellExpansion (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : StrictMono η) :
    ∃ (N : ℕ) (b : ℝ), 0 < N ∧ 1 < b ∧
      ∀ θ : MetricSpace Carpet, HasQuasisymmetryControl η θ →
        ∀ k (a : Vertex k), b * cellCutContent θ pCrit k a ≤
          ∑ v : Vertex N, cellCutContent θ pCrit (k+N) (subcellVertex a v) := by
  obtain ⟨N,b,hN,hb,hex⟩ := exists_uniform_critical_rootExpansion η hη
  refine ⟨N,b,hN,hb,fun θ hθ k a ↦ ?_⟩
  let hQ := hθ.quasisymmetric hη
  have hD := carpetCellDiameter_pos hQ a
  have hh := hex (normalizedGridMetric θ a hD) (hθ.normalizedGridMetric hη a hD)
    (diam_normalizedGridMetric hQ a hD)
  simp only [cellCutContent_normalized hQ a hD,subcellVertex_zero,← Finset.sum_div,← mul_div_assoc] at hh
  exact (div_le_div_iff_of_pos_right (Real.rpow_pos_of_pos hD pCrit)).mp hh

end AttainmentCarpet
