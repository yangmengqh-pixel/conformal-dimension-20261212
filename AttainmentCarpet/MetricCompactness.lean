module

public import AttainmentCarpet.CellMetric
import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
import Mathlib.Tactic.Linarith

/-!
# Uniform limits of normalized distances

Uniform small-distance control gives equicontinuity on the product. Uniform
separation of distant pairs prevents the resulting limit from collapsing.
-/

public section

open Filter Set
open scoped BoundedContinuousFunction NNReal Topology

namespace AttainmentCarpet

local notation "distIn[" θ "]" =>
  @dist _ (@PseudoMetricSpace.toDist _ (@MetricSpace.toPseudoMetricSpace _ θ))
local notation "nndistIn[" θ "]" =>
  @nndist _ (@PseudoMetricSpace.toNNDist _ (@MetricSpace.toPseudoMetricSpace _ θ))
local notation "diamIn[" θ "]" => @Metric.diam _ (@MetricSpace.toPseudoMetricSpace _ θ)

private theorem dist_le_one_of_diam_eq_one {X : Type*} (θ : MetricSpace X)
    (hdiam : diamIn[θ] (univ : Set X) = 1) (x y : X) : distIn[θ] x y ≤ 1 := by
  let m := θ.toPseudoMetricSpace
  have hb : @Bornology.IsBounded X m.toBornology univ := by
    by_contra hb
    have h := @Metric.diam_eq_zero_of_unbounded X univ m hb
    rw [hdiam] at h
    exact one_ne_zero h
  have h := @Metric.dist_le_diam_of_mem X _ x y m hb (mem_univ _) (mem_univ _)
  rwa [hdiam] at h

/-- A sequence of diameter-one metrics on a compact metric space has a
uniformly convergent subsequence if it has uniform small-distance control
and uniform separation of pairs at each positive base distance. The limit
is a diameter-one metric inducing the base topology. -/
theorem exists_uniformMetric_subseq {X : Type*} [d : MetricSpace X] [CompactSpace X]
    (θ : ℕ → MetricSpace X) (hdiam : ∀ i, diamIn[θ i] (univ : Set X) = 1)
    (hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ i x y, dist x y < δ → distIn[θ i] x y < ε)
    (hsep : ∀ δ : ℝ, 0 < δ → ∃ ε > 0, ∀ i x y, δ ≤ dist x y → ε ≤ distIn[θ i] x y) :
    ∃ (θ₀ : MetricSpace X) (φ : ℕ → ℕ), StrictMono φ ∧
      θ₀.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ∧
      diamIn[θ₀] (univ : Set X) = 1 ∧
      TendstoUniformly (fun i (u : X × X) ↦ distIn[θ (φ i)] u.1 u.2)
        (fun u ↦ distIn[θ₀] u.1 u.2) atTop := by
  let D (i : ℕ) (u : X × X) := distIn[θ i] u.1 u.2
  have hD (i : ℕ) (x y : X) : D i (x, y) ∈ Icc 0 1 :=
    ⟨@dist_nonneg X (θ i).toPseudoMetricSpace x y, dist_le_one_of_diam_eq_one (θ i) (hdiam i) x y⟩
  have hdiff (i : ℕ) (u v : X × X) :
      dist (D i u) (D i v) ≤ distIn[θ i] u.1 v.1 + distIn[θ i] u.2 v.2 := by
    let m := (θ i).toPseudoMetricSpace
    refine (dist_triangle (D i u) (D i (v.1, u.2)) (D i v)).trans (add_le_add ?_ ?_)
    · exact @abs_dist_sub_le X m u.1 v.1 u.2
    · change |distIn[θ i] v.1 u.2 - distIn[θ i] v.1 v.2| ≤ _
      rw [@dist_comm X m v.1 u.2, @dist_comm X m v.1 v.2]
      exact @abs_dist_sub_le X m u.2 v.2 v.1
  have hU : UniformEquicontinuous D := by
    rw [Metric.uniformEquicontinuous_iff]
    intro ε hε
    obtain ⟨δ, hδ, hmod⟩ := hsmall (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun u v huv i ↦ ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at huv
    have h₁ := hmod i u.1 v.1 huv.1
    have h₂ := hmod i u.2 v.2 huv.2
    exact (hdiff i u v).trans_lt (by linarith only [h₁, h₂])
  let F (i : ℕ) : (X × X) →ᵇ ℝ :=
    ⟨⟨D i, hU.equicontinuous.continuous i⟩, ⟨1, fun u v ↦ by
      have hu := hD i u.1 u.2
      have hv := hD i v.1 v.2
      rw [Real.dist_eq, abs_le]
      exact ⟨by linarith only [hu.1, hv.2], by linarith only [hu.2, hv.1]⟩⟩⟩
  have hEqui : Equicontinuous (fun f : range F ↦ (f.val : (X × X) → ℝ)) := by
    choose k hk using (fun f : range F ↦ f.property)
    convert hU.equicontinuous.comp k using 1
    funext f u
    exact congrArg (fun g : (X × X) →ᵇ ℝ ↦ g u) (hk f).symm
  have hF : IsCompact (closure (range F)) :=
    BoundedContinuousFunction.arzela_ascoli (Icc 0 1) isCompact_Icc (range F)
      (by rintro _ u ⟨i, rfl⟩; exact hD i u.1 u.2) hEqui
  obtain ⟨g, _, φ, hφ, hlim⟩ := hF.isSeqCompact
    (fun i ↦ subset_closure (mem_range_self i))
  let r (x y : X) := g (x, y)
  have hr (x y : X) : Tendsto (fun j ↦ D (φ j) (x, y)) atTop (𝓝 (r x y)) :=
    ((continuous_eval_const (F := (X × X) →ᵇ ℝ) (x, y)).tendsto g).comp hlim
  have hrange (x y : X) : r x y ∈ Icc 0 1 :=
    isClosed_Icc.mem_of_tendsto (hr x y) (Eventually.of_forall fun j ↦ hD (φ j) x y)
  have hrself (x : X) : r x x = 0 := by
    apply tendsto_nhds_unique (hr x x)
    have h : (fun j ↦ D (φ j) (x, x)) = (fun _ : ℕ ↦ (0 : ℝ)) := by
      funext j
      exact @dist_self X (θ (φ j)).toPseudoMetricSpace x
    rw [h]
    exact tendsto_const_nhds
  have hrcomm (x y : X) : r x y = r y x := by
    apply tendsto_nhds_unique (hr x y)
    have h : (fun j ↦ D (φ j) (x, y)) = (fun j ↦ D (φ j) (y, x)) := by
      funext j
      exact @dist_comm X (θ (φ j)).toPseudoMetricSpace x y
    rw [h]
    exact hr y x
  have hrtri (x y z : X) : r x z ≤ r x y + r y z :=
    le_of_tendsto_of_tendsto (hr x z) ((hr x y).add (hr y z))
      (Eventually.of_forall fun j ↦ @dist_triangle X (θ (φ j)).toPseudoMetricSpace x y z)
  have hrsep {δ ε : ℝ} (h : ∀ i x y, δ ≤ dist x y → ε ≤ D i (x, y))
      {x y : X} (hxy : δ ≤ dist x y) : ε ≤ r x y :=
    le_of_tendsto_of_tendsto tendsto_const_nhds (hr x y)
      (Eventually.of_forall (fun j ↦ h (φ j) x y hxy))
  have hrzero {x y : X} (hxy : r x y = 0) : x = y := by
    by_contra hne
    obtain ⟨ε, hε, h⟩ := hsep (dist x y) (dist_pos.mpr hne)
    exact hε.not_ge (hxy ▸ hrsep h le_rfl)
  have htop (S : Set X) : IsOpen S ↔ ∀ x ∈ S, ∃ ε > 0, ∀ y, r x y < ε → y ∈ S := by
    rw [Metric.isOpen_iff]
    constructor
    · intro h x hx
      obtain ⟨δ, hδ, hball⟩ := h x hx
      obtain ⟨ε, hε, h⟩ := hsep δ hδ
      refine ⟨ε, hε, fun y hy ↦ hball ?_⟩
      exact Metric.mem_ball.mpr (by rw [dist_comm]; exact lt_of_not_ge (fun hh ↦ hy.not_ge (hrsep h hh)))
    · intro h x hx
      obtain ⟨ε, hε, hball⟩ := h x hx
      obtain ⟨δ, hδ, h⟩ := hsmall (ε / 2) (half_pos hε)
      refine ⟨δ, hδ, fun y hy ↦ hball y ?_⟩
      have hyx : dist x y < δ := by rw [dist_comm]; exact Metric.mem_ball.mp hy
      exact (le_of_tendsto (hr x y)
        (Eventually.of_forall (fun j ↦ (h (φ j) x y hyx).le))).trans_lt (half_lt_self hε)
  let θ₀ : MetricSpace X := MetricSpace.ofDistTopology r hrself hrcomm hrtri htop (fun _ _ ↦ hrzero)
  have huniform : TendstoUniformly (fun j ↦ D (φ j)) (fun u ↦ g u) atTop :=
    BoundedContinuousFunction.tendsto_iff_tendstoUniformly.mp hlim
  have hupper : diamIn[θ₀] (univ : Set X) ≤ 1 :=
    @Metric.diam_le_of_forall_dist_le X univ θ₀.toPseudoMetricSpace 1 zero_le_one
      (fun x _ y _ ↦ (hrange x y).2)
  have hdiam₀ : diamIn[θ₀] (univ : Set X) = 1 := by
    apply hupper.antisymm
    by_contra! hlt
    let M := diamIn[θ₀] (univ : Set X)
    let ε := (1 - M) / 2
    have hε : 0 < ε := half_pos (sub_pos.mpr hlt)
    obtain ⟨j, hj⟩ := ((Metric.tendstoUniformly_iff.mp huniform) ε hε).exists
    have hb : @Bornology.IsBounded X θ₀.toPseudoMetricSpace.toBornology (univ : Set X) :=
      @IsCompact.isBounded X θ₀.toPseudoMetricSpace _ isCompact_univ
    have hbnd (x y : X) : D (φ j) (x, y) ≤ M + ε := by
      have h := hj (x, y)
      rw [Real.dist_eq, abs_lt] at h
      have hxy : r x y ≤ M :=
        @Metric.dist_le_diam_of_mem X _ x y θ₀.toPseudoMetricSpace hb (mem_univ _) (mem_univ _)
      have h' : -ε < r x y - D (φ j) (x, y) := h.1
      linarith only [h', hxy]
    have hM : 0 ≤ M := @Metric.diam_nonneg X _ θ₀.toPseudoMetricSpace
    have hle := @Metric.diam_le_of_forall_dist_le X univ (θ (φ j)).toPseudoMetricSpace
      (M + ε) (add_nonneg hM hε.le) (fun x _ y _ ↦ hbnd x y)
    rw [hdiam (φ j)] at hle
    dsimp only [ε] at hle
    linarith only [hle, hlt]
  exact ⟨θ₀, φ, hφ, rfl, hdiam₀, huniform⟩

/-- Diameter-one metrics with a common quasisymmetry control have a uniform
subsequential metric limit with the same control and diameter. The ratio
hypothesis is written without division in the target metric. -/
theorem exists_quasisymmetric_uniformMetric_subseq {X : Type*} [d : MetricSpace X]
    [CompactSpace X] [Nontrivial X] (θ : ℕ → MetricSpace X) (η : ℝ≥0 ≃ₜ ℝ≥0)
    (hη : StrictMono η) (hdiam : ∀ i, diamIn[θ i] (univ : Set X) = 1)
    (hRatio : ∀ i (x y z : X) (t : ℝ≥0), x ≠ z → dist x y ≤ t * dist x z →
      distIn[θ i] x y ≤ η t * distIn[θ i] x z) :
    ∃ (θ₀ : MetricSpace X) (φ : ℕ → ℕ), StrictMono φ ∧
      θ₀.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace =
        d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace ∧
      diamIn[θ₀] (univ : Set X) = 1 ∧
      IsQuasisymmetricIdentity d θ₀ ∧
      (∀ (x y z : X) (t : ℝ≥0), x ≠ z → distIn[d] x y ≤ t * distIn[d] x z →
        distIn[θ₀] x y ≤ η t * distIn[θ₀] x z) ∧
      TendstoUniformly (fun i (u : X × X) ↦ distIn[θ (φ i)] u.1 u.2)
        (fun u ↦ distIn[θ₀] u.1 u.2) atTop := by
  have hη₀ : η 0 = 0 := by
    obtain ⟨t, ht⟩ := η.surjective 0
    exact le_antisymm ((hη.monotone (show 0 ≤ t from zero_le)).trans_eq ht) zero_le
  have hsmall : ∀ ε : ℝ, 0 < ε → ∃ δ > 0, ∀ i x y, dist x y < δ → distIn[θ i] x y < ε := by
    obtain ⟨a, b, hab⟩ := exists_pair_ne X
    let c := dist a b / 2
    have hc : 0 < c := half_pos (dist_pos.mpr hab)
    have hfar (x : X) : ∃ z, c ≤ dist x z := by
      by_cases h : c ≤ dist x a
      · exact ⟨a, h⟩
      · refine ⟨b, ?_⟩
        have htri := dist_triangle a x b
        rw [dist_comm a x] at htri
        dsimp only [c] at h ⊢
        linarith only [htri, lt_of_not_ge h]
    intro ε hε
    obtain ⟨t, ht⟩ := η.surjective ⟨ε / 2, (half_pos hε).le⟩
    have hte : (η t : ℝ) = ε / 2 := congrArg NNReal.toReal ht
    have htpos : 0 < (t : ℝ) := by
      by_contra! h
      have ht₀ : t = 0 := NNReal.eq <| le_antisymm h t.coe_nonneg
      rw [ht₀, hη₀, NNReal.coe_zero] at hte
      linarith only [hte, hε]
    refine ⟨(t : ℝ) * c, mul_pos htpos hc, fun i x y hxy ↦ ?_⟩
    obtain ⟨z, hz⟩ := hfar x
    have hxz : x ≠ z := by
      intro he
      subst z
      rw [dist_self] at hz
      exact hc.not_ge hz
    have hbound := hRatio i x y z t hxz
      (hxy.le.trans (mul_le_mul_of_nonneg_left hz t.coe_nonneg))
    calc
      _ ≤ (η t : ℝ) * distIn[θ i] x z := hbound
      _ ≤ (η t : ℝ) * 1 := mul_le_mul_of_nonneg_left
        (dist_le_one_of_diam_eq_one (θ i) (hdiam i) x z) (η t).coe_nonneg
      _ < ε := by rw [mul_one, hte]; exact half_lt_self hε
  have hsep : ∀ δ : ℝ, 0 < δ → ∃ ε > 0, ∀ i x y, δ ≤ dist x y → ε ≤ distIn[θ i] x y := by
    intro δ hδ
    let R := Metric.diam (univ : Set X)
    let t : ℝ≥0 := ⟨R / δ, div_nonneg Metric.diam_nonneg hδ.le⟩
    have hR (x y : X) : dist x y ≤ R :=
      Metric.dist_le_diam_of_mem isCompact_univ.isBounded (mem_univ _) (mem_univ _)
    have hfactor : 0 < (η t : ℝ) + 1 := add_pos_of_nonneg_of_pos (η t).coe_nonneg zero_lt_one
    refine ⟨(1 / 4) / ((η t : ℝ) + 1), div_pos (by linarith) hfactor, fun i x y hxy ↦ ?_⟩
    have hfar : ∃ z, (1 / 4 : ℝ) < distIn[θ i] x z := by
      by_contra! h
      have h' := @Metric.diam_le_of_forall_dist_le X univ (θ i).toPseudoMetricSpace
        (1 / 2) (by linarith) (fun u _ v _ ↦ by
          have htri := @dist_triangle X (θ i).toPseudoMetricSpace u x v
          rw [@dist_comm X (θ i).toPseudoMetricSpace u x] at htri
          linarith only [htri, h u, h v])
      rw [hdiam i] at h'
      linarith only [h']
    obtain ⟨z, hz⟩ := hfar
    have hxyne := ne_of_gt (hδ.trans_le hxy)
    have hbase : dist x z ≤ (t : ℝ) * dist x y := by
      change dist x z ≤ R / δ * dist x y
      have h := mul_le_mul_of_nonneg_left hxy (show 0 ≤ R / δ from t.coe_nonneg)
      rw [div_mul_cancel₀ _ hδ.ne'] at h
      exact (hR x z).trans h
    have htarget := hRatio i x z y t (dist_ne_zero.mp hxyne) hbase
    apply (div_le_iff₀ hfactor).mpr
    have hn := @dist_nonneg X (θ i).toPseudoMetricSpace x y
    nlinarith only [hz, htarget, hn]
  obtain ⟨θ₀, φ, hφ, htop, hd, hu⟩ := exists_uniformMetric_subseq θ hdiam hsmall hsep
  have hr (x y z : X) (t : ℝ≥0) (hxz : x ≠ z) (hbase : distIn[d] x y ≤ t * distIn[d] x z) :
      distIn[θ₀] x y ≤ η t * distIn[θ₀] x z :=
    le_of_tendsto_of_tendsto (hu.tendsto_at (x, y))
      ((hu.tendsto_at (x, z)).const_mul (η t : ℝ))
      (Eventually.of_forall (fun j ↦ hRatio (φ j) x y z t hxz hbase))
  refine ⟨θ₀, φ, hφ, htop, hd, ⟨?_, ?_, η, hη, ?_⟩, hr, hu⟩
  · rw [htop]
    exact @continuous_id X d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  · rw [htop]
    exact @continuous_id X d.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
  · intro x y z hxz
    let t := nndistIn[d] x y / nndistIn[d] x z
    have hden : 0 < nndistIn[d] x z := NNReal.coe_pos.mp ((@dist_pos X d x z).mpr hxz)
    have hbase : distIn[d] x y ≤ (t : ℝ) * distIn[d] x z := by
      have h := (div_le_iff₀ hden).mp (le_rfl : nndistIn[d] x y / nndistIn[d] x z ≤ t)
      exact_mod_cast h
    have hden₀ : 0 < nndistIn[θ₀] x z := NNReal.coe_pos.mp ((@dist_pos X θ₀ x z).mpr hxz)
    apply (div_le_iff₀ hden₀).mpr
    have h := hr x y z t hxz hbase
    change (↑(nndistIn[θ₀] x y) : ℝ) ≤ ↑(η t) * ↑(nndistIn[θ₀] x z) at h
    exact_mod_cast h

end AttainmentCarpet
