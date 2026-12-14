module

public import AttainmentCarpet.CellPacking
public import AttainmentCarpet.ContactModulus
public import AttainmentCarpet.FoldedCurrent
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Energy of sampled metric cutoffs

A Lipschitz function sampled once on each fine cell has edge energy
bounded by the sum of the (p)-powers of incident cell diameters.
-/

public section

open Set MeasureTheory
open scoped BigOperators NNReal ENNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "distIn[" θ "]" =>
  @dist Carpet (@PseudoMetricSpace.toDist Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ))
local notation "diamIn[" θ "]" => @Metric.diam Carpet (@MetricSpace.toPseudoMetricSpace Carpet θ)

/-- The sampled energy on any set of edges is bounded by the (p)-power
diameter sum over any family containing their two endpoint cells. -/
theorem sampled_energy_le_diam_sum {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {n : ℕ} {p L : ℝ} (hp : 1 ≤ p) (hL : 0 ≤ L)
    (f : Carpet → ℝ) (hf : ∀ x y, |f y - f x| ≤ L * distIn[θ] x y)
    (x : Vertex n → Carpet) (hx : ∀ a, x a ∈ gridCellInCarpet a)
    (t : Finset (Vertex n × Vertex n)) (ht : t ⊆ edges n) (s : Finset (Vertex n))
    (hs : ∀ e ∈ t, e.1 ∈ s ∧ e.2 ∈ s) :
    (∑ e ∈ t, |f (x e.2) - f (x e.1)| ^ p) ≤
      (L ^ p * (2 : ℝ) ^ (p - 1) * 18) * ∑ a ∈ s, (diamIn[θ] (gridCellInCarpet a)) ^ p := by
  let D (a : Vertex n) : ℝ := diamIn[θ] (gridCellInCarpet a)
  have hD (a : Vertex n) : 0 ≤ D a := @Metric.diam_nonneg Carpet _ θ.toPseudoMetricSpace
  have hdist {a : Vertex n} {u v : Carpet} (hu : u ∈ gridCellInCarpet a)
      (hv : v ∈ gridCellInCarpet a) : distIn[θ] u v ≤ D a := by
    have hC := @IsQuasisymmetricIdentity.isCompact Carpet dCarpet θ hθ
      (gridCellInCarpet a) (isCompact_gridCellInCarpet a)
    have hbdd := @IsCompact.isBounded Carpet θ.toPseudoMetricSpace _ hC
    exact @Metric.dist_le_diam_of_mem Carpet _ u v θ.toPseudoMetricSpace hbdd hu hv
  have hstep (e : Vertex n × Vertex n) (he : e ∈ t) :
      distIn[θ] (x e.1) (x e.2) ≤ D e.1 + D e.2 := by
    have ha : (sideGraph n).Adj e.1 e.2 := Or.inl (Finset.mem_filter.mp (ht he)).2
    obtain ⟨z, hz, _⟩ := (sideGraph_adj_iff_two_common_points ha.ne).mp ha
    have hzK : z ∈ carpet := by
      have h := hz.1
      rw [gridCell_eq_carpet_inter_gridSquare] at h
      exact h.1
    let w : Carpet := ⟨z, hzK⟩
    exact (@dist_triangle Carpet θ.toPseudoMetricSpace (x e.1) w (x e.2)).trans
      (add_le_add (hdist (hx e.1) hz.1) (hdist hz.2 (hx e.2)))
  have he (e : Vertex n × Vertex n) (he : e ∈ t) :
      |f (x e.2) - f (x e.1)| ^ p ≤
        L ^ p * (2 : ℝ) ^ (p - 1) * (D e.1 ^ p + D e.2 ^ p) := by
    calc
      _ ≤ (L * (D e.1 + D e.2)) ^ p := by
        apply Real.rpow_le_rpow (abs_nonneg _) _ (zero_le_one.trans hp)
        exact (hf (x e.1) (x e.2)).trans (mul_le_mul_of_nonneg_left (hstep e he) hL)
      _ = L ^ p * (D e.1 + D e.2) ^ p := Real.mul_rpow hL (add_nonneg (hD _) (hD _))
      _ ≤ L ^ p * ((2 : ℝ) ^ (p - 1) * (D e.1 ^ p + D e.2 ^ p)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg hL _)
        simpa only [abs_of_nonneg (hD e.1), abs_of_nonneg (hD e.2),
          abs_of_nonneg (add_nonneg (hD e.1) (hD e.2))] using abs_add_rpow_le hp (D e.1) (D e.2)
      _ = _ := by rw [mul_assoc]
  calc
    _ ≤ ∑ e ∈ t, (L ^ p * (2 : ℝ) ^ (p - 1)) * (D e.1 ^ p + D e.2 ^ p) :=
      Finset.sum_le_sum he
    _ = (L ^ p * (2 : ℝ) ^ (p - 1)) * ∑ e ∈ t, (D e.1 ^ p + D e.2 ^ p) := by rw [Finset.mul_sum]
    _ ≤ (L ^ p * (2 : ℝ) ^ (p - 1)) * (18 * ∑ a ∈ s, D a ^ p) :=
      mul_le_mul_of_nonneg_left (sum_edge_endpoints_le t ht s hs _ (fun a _ ↦
        Real.rpow_nonneg (hD a) _))
        (mul_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg zero_le_two _))
    _ = _ := by
      change (L ^ p * (2 : ℝ) ^ (p - 1)) * (18 * ∑ a ∈ s, D a ^ p) =
        (L ^ p * (2 : ℝ) ^ (p - 1) * 18) * ∑ a ∈ s, D a ^ p
      ring

theorem exists_lipschitz_cutoff_between_compact_sets {X : Type*} [MetricSpace X]
    {A B : Set X} (hA : IsClosed A) (hnA : A.Nonempty) (hB : IsCompact B) (hnB : B.Nonempty)
    (hAB : Disjoint A B) :
    ∃ (δ L : ℝ) (f : X → ℝ), 0 < δ ∧ 0 ≤ L ∧
      (∀ x y, |f y - f x| ≤ L * dist x y) ∧
      (∀ x, Metric.infDist x A ≤ δ → f x = 0) ∧
      (∀ x, Metric.infDist x B ≤ δ → f x = 1) := by
  obtain ⟨b, hb, hmin⟩ := hB.exists_isMinOn hnB (Metric.continuous_infDist_pt A).continuousOn
  have hb' : b ∉ A := fun ha ↦ (Set.disjoint_left.mp hAB) ha hb
  have hm : 0 < Metric.infDist b A := (hA.notMem_iff_infDist_pos hnA).mp hb'
  let δ : ℝ := Metric.infDist b A / 3
  have hδ : 0 < δ := div_pos hm (by norm_num)
  let g (x : X) := (Metric.infDist x A - δ) / δ
  let clip (t : ℝ) := min (max t 0) 1
  let f (x : X) := clip (g x)
  have hlip : LipschitzWith 1 clip := (LipschitzWith.id.max_const 0).min_const 1
  refine ⟨δ, δ⁻¹, f, hδ, inv_nonneg.mpr hδ.le, ?_, ?_, ?_⟩
  · intro x y
    have hclip := hlip.dist_le_mul (g y) (g x)
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_one, one_mul] at hclip
    change |clip (g y) - clip (g x)| ≤ δ⁻¹ * dist x y
    refine hclip.trans ?_
    have hdist := (Metric.lipschitz_infDist_pt A).dist_le_mul y x
    rw [dist_comm y x, Real.dist_eq, NNReal.coe_one, one_mul] at hdist
    have hg : g y - g x = (Metric.infDist y A - Metric.infDist x A) / δ := by
      dsimp [g]
      ring
    rw [hg, abs_div, abs_of_pos hδ, div_eq_mul_inv, mul_comm δ⁻¹]
    exact mul_le_mul_of_nonneg_right hdist (inv_nonneg.mpr hδ.le)
  · intro x hx
    have hg : g x ≤ 0 := div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hx) hδ.le
    simp [f, clip, max_eq_right hg]
  · intro x hx
    have hfar : 3 * δ - Metric.infDist x A ≤ Metric.infDist x B := by
      refine (Metric.le_infDist hnB).mpr (fun y hy ↦ ?_)
      have h := hmin hy
      change Metric.infDist b A ≤ Metric.infDist y A at h
      have htri := Metric.infDist_le_infDist_add_dist (x := y) (y := x) (s := A)
      rw [dist_comm y x] at htri
      dsimp [δ]
      linarith only [h, htri]
    have hg : 1 ≤ g x := (le_div_iff₀ hδ).mpr (by linarith)
    have hg₀ : 0 ≤ g x := zero_le_one.trans hg
    simp [f, clip, max_eq_left hg₀, min_eq_right hg]

/-- The left boundary line of the unit square, in the carpet carrier. -/
@[expose] def leftSide : Set Carpet := {x | x.val 0 = 0}

/-- The right boundary line of the unit square, in the carpet carrier. -/
@[expose] def rightSide : Set Carpet := {x | x.val 0 = 1}

private theorem exists_electrode_cutoff_in_metric {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) :
    let metric := θ
    ∃ (δ L : ℝ) (f : Carpet → ℝ), 0 < δ ∧ 0 ≤ L ∧
      (∀ x y, |f y - f x| ≤ L * distIn[metric] x y) ∧
      (∀ x, @Metric.infDist Carpet metric.toPseudoMetricSpace x leftSide ≤ δ → f x = 0) ∧
      (∀ x, @Metric.infDist Carpet metric.toPseudoMetricSpace x rightSide ≤ δ → f x = 1) := by
  have hcont : Continuous (fun x : Carpet ↦ x.val 0) :=
    (PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  have hA : IsClosed leftSide := isClosed_eq hcont continuous_const
  have hB := (isClosed_eq hcont continuous_const : IsClosed rightSide).isCompact
  have hInv : @Continuous Carpet Carpet θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
      (dCarpet).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace id := hθ.2.1
  have hA' : @IsClosed Carpet θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace leftSide := by
    simpa only [preimage_id] using
      (@IsClosed.preimage Carpet Carpet θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (dCarpet).toPseudoMetricSpace.toUniformSpace.toTopologicalSpace id hInv leftSide hA)
  have hB' := @IsQuasisymmetricIdentity.isCompact Carpet dCarpet θ hθ rightSide hB
  have hbase (t : ℝ) (ht : t = 0 ∨ t = 1) :
      (WithLp.toLp 2 (fun _ : Fin 2 ↦ t) : Plane) ∈ carpet := by
    apply outerPerimeter_subset_carpet
    refine ⟨fun _ ↦ ?_, 0, ht⟩
    exact ht.elim (fun h ↦ h.symm ▸ ⟨le_rfl, zero_le_one⟩)
      (fun h ↦ h.symm ▸ ⟨zero_le_one, le_rfl⟩)
  have hnA : leftSide.Nonempty := ⟨⟨_, hbase 0 (Or.inl rfl)⟩, rfl⟩
  have hnB : rightSide.Nonempty := ⟨⟨_, hbase 1 (Or.inr rfl)⟩, rfl⟩
  have hd : Disjoint leftSide rightSide := Set.disjoint_left.mpr
    (fun _ (ha : _ = (0 : ℝ)) (hb : _ = (1 : ℝ)) ↦ zero_ne_one (ha.symm.trans hb))
  exact @exists_lipschitz_cutoff_between_compact_sets Carpet θ leftSide rightSide
    hA' hnA hB' hnB hd

/-- A single Lipschitz cutoff has the electrode values when sampled
anywhere in each sufficiently fine cell. -/
theorem exists_uniform_lipschitz_electrode_samples {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) :
    ∃ (L : ℝ) (k : ℕ) (f : Carpet → ℝ), 0 ≤ L ∧
      (∀ x y, |f y - f x| ≤ L * distIn[θ] x y) ∧
      ∀ {n : ℕ}, k ≤ n → ∀ x : Vertex n → Carpet, (∀ a, x a ∈ gridCellInCarpet a) →
        HasElectrodeValues (fun a ↦ f (x a)) := by
  obtain ⟨δ, L, f, hδ, hL, hf, hA, hB⟩ := exists_electrode_cutoff_in_metric hθ
  obtain ⟨k, hd⟩ := exists_uniform_gridCell_diam_lt hθ δ hδ
  refine ⟨L, k, f, hL, hf, ?_⟩
  intro n hn x hx
  have hdist (a : Vertex n) (y : Carpet) (hy : y ∈ gridCellInCarpet a) :
      distIn[θ] (x a) y ≤ δ := by
    have hC := @IsQuasisymmetricIdentity.isCompact Carpet dCarpet θ hθ
      (gridCellInCarpet a) (isCompact_gridCellInCarpet a)
    have hbdd := @IsCompact.isBounded Carpet θ.toPseudoMetricSpace _ hC
    exact (@Metric.dist_le_diam_of_mem Carpet _ (x a) y θ.toPseudoMetricSpace hbdd (hx a) hy).trans
      (hd n hn a).le
  constructor
  · intro a ha
    obtain ⟨z, hz, hz₀⟩ := (gridCell_meets_left_iff a).mpr ha
    have hzK := hz
    rw [gridCell_eq_carpet_inter_gridSquare] at hzK
    let y : Carpet := ⟨z, hzK.1⟩
    have h := @Metric.infDist_le_dist_of_mem Carpet θ.toPseudoMetricSpace
      leftSide (x a) y (show y ∈ leftSide from hz₀)
    exact hA (x a) (h.trans (hdist a y hz))
  · intro a ha
    obtain ⟨z, hz, hz₀⟩ := (gridCell_meets_right_iff a).mpr ha
    have hzK := hz
    rw [gridCell_eq_carpet_inter_gridSquare] at hzK
    let y : Carpet := ⟨z, hzK.1⟩
    have h := @Metric.infDist_le_dist_of_mem Carpet θ.toPseudoMetricSpace
      rightSide (x a) y (show y ∈ rightSide from hz₀)
    exact hB (x a) (h.trans (hdist a y hz))

theorem exists_sampled_energy_uniformly_bounded {θ : MetricSpace Carpet} {p L : ℝ}
    (hp : 1 ≤ p) (hL : 0 ≤ L) (hθ : IsQuasisymmetricIdentity dCarpet θ)
    (hreg : HasAhlforsRegularMeasure θ p) :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ) (f : Carpet → ℝ) (x : Vertex n → Carpet),
      (∀ a, x a ∈ gridCellInCarpet a) → (∀ a b, |f b - f a| ≤ L * distIn[θ] a b) →
      voltageEnergy p (fun a ↦ f (x a)) ≤ C := by
  obtain ⟨K, hK, hpack⟩ := exists_ahlfors_gridCell_packing (zero_lt_one.trans_le hp) hθ hreg
  let D : ℝ := diamIn[θ] (univ : Set Carpet)
  let R : ℝ := D + 1
  let A : ℝ := L ^ p * (2 : ℝ) ^ (p - 1) * 18
  have hD : 0 ≤ D := @Metric.diam_nonneg Carpet _ θ.toPseudoMetricSpace
  have hR : 0 < R := by dsimp [R]; linarith
  have hA : 0 ≤ A := by
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg zero_le_two _))
      (by norm_num)
  have hCompact := @IsQuasisymmetricIdentity.isCompact Carpet dCarpet θ hθ univ
    (@isCompact_univ Carpet _ (isCompact_iff_compactSpace.mp isCompact_carpet))
  have hbdd := @IsCompact.isBounded Carpet θ.toPseudoMetricSpace _ hCompact
  refine ⟨1 + A * (K * R ^ p), add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg hA (mul_nonneg hK.le (Real.rpow_nonneg hR.le _))), fun n f x hx hf ↦ ?_⟩
  let y := x (cornerVertex n)
  have hcontained (a : Vertex n) : gridCellInCarpet a ⊆ @Metric.ball Carpet θ.toPseudoMetricSpace y R := by
    intro z _
    have h := @Metric.dist_le_diam_of_mem Carpet _ z y θ.toPseudoMetricSpace hbdd
      (mem_univ _) (mem_univ _)
    exact h.trans_lt (lt_add_one D)
  have hsum : (∑ a : Vertex n, (diamIn[θ] (gridCellInCarpet a)) ^ p) ≤ K * R ^ p :=
    hpack n Finset.univ y R hR (fun a _ ↦ hcontained a)
  calc
    voltageEnergy p (fun a ↦ f (x a)) ≤
        A * ∑ a : Vertex n, (diamIn[θ] (gridCellInCarpet a)) ^ p :=
      sampled_energy_le_diam_sum hθ hp hL f hf x hx
        (edges n) Subset.rfl Finset.univ (fun _ _ ↦ ⟨Finset.mem_univ _, Finset.mem_univ _⟩)
    _ ≤ A * (K * R ^ p) := mul_le_mul_of_nonneg_left hsum hA
    _ ≤ _ := le_add_of_nonneg_left zero_le_one

/-- Ahlfors regularity in a quasisymmetric metric gives a uniform upper
bound on the opposite-column capacities at all sufficiently fine depths. -/
theorem exists_uniform_capacity_upper_of_ahlfors {θ : MetricSpace Carpet} {p : ℝ} (hp : 1 ≤ p)
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (hreg : HasAhlforsRegularMeasure θ p) :
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧ ∀ n : ℕ, k ≤ n → oppositeColumnCapacity n p ≤ C := by
  classical
  obtain ⟨L, k, f, hL, hf, helec⟩ := exists_uniform_lipschitz_electrode_samples hθ
  obtain ⟨C, hC, henergy⟩ := exists_sampled_energy_uniformly_bounded hp hL hθ hreg
  refine ⟨C, k, hC, fun n hn ↦ ?_⟩
  have hpoints (a : Vertex n) : ∃ x, x ∈ gridCellInCarpet a := by
    obtain ⟨x, _, hx, _⟩ := euclidean_cell_interior_ball a
    exact ⟨x, hx⟩
  choose x hx using hpoints
  exact (oppositeColumnCapacity_le_energy (helec hn x hx)).trans (henergy n f x hx hf)

/-- The sampled energy of edges whose endpoint cells lie in a prescribed
set is controlled by the regular measure of that set. -/
theorem exists_sampled_energy_measure_bound {θ : MetricSpace Carpet} {p L C : ℝ}
    (hp : 1 ≤ p) (hL : 0 ≤ L) (hC : 0 < C) (hθ : IsQuasisymmetricIdentity dCarpet θ)
    (μ : @Measure Carpet (@borel Carpet θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace))
    (hreg : ∀ x : Carpet, ∀ r : ℝ, 0 < r → r ≤ diamIn[θ] (univ : Set Carpet) →
      ENNReal.ofReal (C⁻¹ * r ^ p) ≤ μ (@Metric.ball Carpet θ.toPseudoMetricSpace x r)) :
    ∃ K : ℝ, 0 < K ∧ ∀ (n : ℕ) (f : Carpet → ℝ) (x : Vertex n → Carpet),
      (∀ a, x a ∈ gridCellInCarpet a) → (∀ a b, |f b - f a| ≤ L * distIn[θ] a b) →
      ∀ (t : Finset (Vertex n × Vertex n)), t ⊆ edges n → ∀ V : Set Carpet,
      (∀ e ∈ t, gridCellInCarpet e.1 ⊆ V ∧ gridCellInCarpet e.2 ⊆ V) →
      ENNReal.ofReal (∑ e ∈ t, |f (x e.2) - f (x e.1)| ^ p) ≤ ENNReal.ofReal K * μ V := by
  classical
  obtain ⟨b, hb, hpack⟩ := exists_gridCell_weight_bound_by_measure hθ μ hC hreg
  let A : ℝ := L ^ p * (2 : ℝ) ^ (p - 1) * 18
  have hA : 0 ≤ A := mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg zero_le_two _)) (by norm_num)
  let K : ℝ := 1 + A / b
  have hK : 0 < K := add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hA hb.le)
  refine ⟨K, hK, fun n f x hx hf t ht V hV ↦ ?_⟩
  let s := t.image Prod.fst ∪ t.image Prod.snd
  have hs (e : Vertex n × Vertex n) (he : e ∈ t) : e.1 ∈ s ∧ e.2 ∈ s :=
    ⟨Finset.mem_union.mpr (Or.inl (Finset.mem_image_of_mem _ he)),
      Finset.mem_union.mpr (Or.inr (Finset.mem_image_of_mem _ he))⟩
  have hc (a : Vertex n) (ha : a ∈ s) : gridCellInCarpet a ⊆ V := by
    rcases Finset.mem_union.mp ha with h | h
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact (hV e he).1
    · obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp h
      exact (hV e he).2
  let W := ∑ a ∈ s, (diamIn[θ] (gridCellInCarpet a)) ^ p
  have hAw : A * W = (A / b) * (W * b) := by
    rw [mul_comm W b, ← mul_assoc, div_mul_cancel₀ _ hb.ne']
  calc
    _ ≤ ENNReal.ofReal (A * W) :=
      ENNReal.ofReal_le_ofReal (sampled_energy_le_diam_sum hθ hp hL f hf x hx t ht s hs)
    _ = ENNReal.ofReal (A / b) * ENNReal.ofReal (W * b) := by
      rw [hAw, ENNReal.ofReal_mul (div_nonneg hA hb.le)]
    _ ≤ ENNReal.ofReal K * μ V := mul_le_mul'
      (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one))
      (hpack n s V hc)

/-- On sufficiently fine networks, control of the measure on a buffered
neighborhood bounds the sampled energy of edges whose midpoints are inside. -/
theorem exists_local_sampled_energy_measure_bound {θ : MetricSpace Carpet} {p L C : ℝ}
    (hp : 1 ≤ p) (hL : 0 ≤ L) (hC : 0 < C) (hθ : IsQuasisymmetricIdentity dCarpet θ)
    (μ : @Measure Carpet (@borel Carpet θ.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace))
    (hreg : ∀ x : Carpet, ∀ r : ℝ, 0 < r → r ≤ diamIn[θ] (univ : Set Carpet) →
      ENNReal.ofReal (C⁻¹ * r ^ p) ≤ μ (@Metric.ball Carpet θ.toPseudoMetricSpace x r)) :
    ∃ K : ℝ, 0 < K ∧ ∀ δ : ℝ, 0 < δ → ∃ k : ℕ,
      ∀ (n : ℕ), k ≤ n → ∀ (f : Carpet → ℝ) (x : Vertex n → Carpet),
      (∀ a, x a ∈ gridCellInCarpet a) → (∀ a b, |f b - f a| ≤ L * distIn[θ] a b) →
      ∀ (t : Finset (Vertex n × Vertex n)) (ht : t ⊆ edges n) (V W : Set Carpet),
      (∀ y ∈ V, @Metric.ball Carpet θ.toPseudoMetricSpace y δ ⊆ W) →
      (∀ e (he : e ∈ t), edgeMidpointInCarpet ⟨e, ht he⟩ ∈ V) →
      ENNReal.ofReal (∑ e ∈ t, |f (x e.2) - f (x e.1)| ^ p) ≤ ENNReal.ofReal K * μ W := by
  obtain ⟨K, hK, henergy⟩ := exists_sampled_energy_measure_bound hp hL hC hθ μ hreg
  refine ⟨K, hK, fun δ hδ ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_uniform_gridCell_diam_lt hθ δ hδ
  refine ⟨k, fun n hn f x hx hf t ht V W hbuf hmid ↦ ?_⟩
  apply henergy n f x hx hf t ht W
  intro e he
  let w := edgeMidpointInCarpet ⟨e, ht he⟩
  have hmem := edgeMidpointInCarpet_mem_cells (⟨e, ht he⟩ : ↥(edges n))
  have hcell (a : Vertex n) (ha : w ∈ gridCellInCarpet a) : gridCellInCarpet a ⊆ W := by
    intro y hy
    have hC := @IsQuasisymmetricIdentity.isCompact Carpet dCarpet θ hθ
      (gridCellInCarpet a) (isCompact_gridCellInCarpet a)
    have hbdd := @IsCompact.isBounded Carpet θ.toPseudoMetricSpace _ hC
    have hDist := @Metric.dist_le_diam_of_mem Carpet _ y w θ.toPseudoMetricSpace hbdd hy ha
    exact hbuf w (hmid e he) (hDist.trans_lt (hk n hn a))
  exact ⟨hcell e.1 hmem.1, hcell e.2 hmem.2⟩

end AttainmentCarpet
