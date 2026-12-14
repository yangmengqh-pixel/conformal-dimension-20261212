module

public import AttainmentCarpet.SlabOscillation
public import AttainmentCarpet.EdgeTiles
import Mathlib.Data.Set.Finite.Basic

/-!
# Finite fibres of a voltage–stream map with an area bound

Disjoint balls about points in one fibre map into one rectangle. The
two side lengths contribute the powers one and p minus one, so the
number of balls is bounded uniformly in their common radius.
-/

public section

open MeasureTheory Set
open scoped ENNReal BigOperators

namespace AttainmentCarpet

theorem exists_small_radius_separating_finset {X : Type*} [MetricSpace X]
    (s : Finset X) {R : ℝ} (hR : 0 < R) :
    ∃ r : ℝ, 0 < r ∧ r ≤ R ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → 2 * r ≤ dist x y := by
  classical
  let t := (s ×ˢ s).filter fun z : X × X ↦ z.1 ≠ z.2
  let v := insert R (t.image (fun z ↦ dist z.1 z.2 / 2))
  have hv : v.Nonempty := Finset.insert_nonempty _ _
  let r := v.inf' hv id
  have hr : 0 < r := (Finset.lt_inf'_iff hv).mpr fun a ha ↦ by
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact hR
    · obtain ⟨⟨x,y⟩, hxy, rfl⟩ := Finset.mem_image.mp ha
      exact half_pos (dist_pos.mpr (Finset.mem_filter.mp hxy).2)
  refine ⟨r, hr, Finset.inf'_le id (Finset.mem_insert_self _ _), ?_⟩
  intro x hx y hy hne
  have hmem : (x,y) ∈ t := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx,hy⟩, hne⟩
  have h : r ≤ dist x y / 2 := Finset.inf'_le id
    (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨(x,y), hmem, rfl⟩))
  linarith

private theorem card_finset_fibre_le_of_ball_area {X : Type*} [MetricSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {p c R L D : ℝ} (hp : 1 < p) (hc : 0 < c) (hR : 0 < R) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (μ : Measure X) (hreg : ∀ x r, 0 < r → r ≤ R →
      ENNReal.ofReal (c * r ^ p) ≤ μ (Metric.ball x r))
    (U S : X → ℝ) (O : Set X)
    (hU : ∀ x ∈ O, ∀ y ∈ O, |U y - U x| ≤ L * dist y x)
    (hS : ∀ x ∈ O, ∀ y ∈ O, |S y - S x| ≤ D * dist y x ^ (p - 1))
    (s : Finset X) (hs : ∀ x ∈ s, Metric.closedBall x R ⊆ O)
    (harea : ∀ r ≤ R, ∀ a b c d : ℝ,
      (∀ x ∈ ⋃ y ∈ s, Metric.closedBall y r, (U x,S x) ∈ Icc a b ×ˢ Icc c d) →
        μ (⋃ y ∈ s, Metric.closedBall y r) ≤ volume (Icc a b ×ˢ Icc c d))
    (z : ℝ × ℝ) (hz : ∀ x ∈ s, (U x,S x) = z) :
    (s.card : ℝ) ≤ 4 * L * D / c := by
  obtain ⟨r, hr, hRr, hsep⟩ := exists_small_radius_separating_finset s hR
  let A := Icc (z.1 - L*r) (z.1 + L*r) ×ˢ
    Icc (z.2 - D*r^(p-1)) (z.2 + D*r^(p-1))
  have hballs : PairwiseDisjoint (↑s : Set X) (fun x ↦ Metric.ball x r) := by
    intro x hx y hy hne
    apply Set.disjoint_left.mpr
    intro w hw₁ hw₂
    have h₁ := Metric.mem_ball.mp hw₁
    have h₂ := Metric.mem_ball.mp hw₂
    have ht := dist_triangle x w y
    rw [dist_comm x w] at ht
    linarith only [hsep x hx y hy hne, h₁, h₂, ht]
  have hmap (x : X) (hx : x ∈ s) : Metric.closedBall x r ⊆ (fun w ↦ (U w,S w)) ⁻¹' A := by
    intro w hw
    have hxO := hs x hx (Metric.mem_closedBall_self hR.le)
    have hwO := hs x hx (Metric.closedBall_subset_closedBall hRr hw)
    have hu := (hU x hxO w hwO).trans (mul_le_mul_of_nonneg_left (Metric.mem_closedBall.mp hw) hL)
    have hv := (hS x hxO w hwO).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg (Metric.mem_closedBall.mp hw) (sub_nonneg.mpr hp.le)) hD)
    have hx₀ : U x = z.1 := congrArg Prod.fst (hz x hx)
    have hx₁ : S x = z.2 := congrArg Prod.snd (hz x hx)
    rw [hx₀, abs_le] at hu
    rw [hx₁, abs_le] at hv
    exact ⟨⟨by linarith only [hu.1], by linarith only [hu.2]⟩,
      ⟨by linarith only [hv.1], by linarith only [hv.2]⟩⟩
  let K := ⋃ x ∈ s, Metric.closedBall x r
  have hKA : ∀ x ∈ K, (U x,S x) ∈ A := iUnion₂_subset hmap
  have hvol : volume A = ENNReal.ofReal (4 * L * D * r ^ p) := by
    change ((volume : Measure ℝ).prod volume) A = _
    dsimp only [A]
    rw [Measure.prod_prod, Real.volume_Icc, Real.volume_Icc, ← ENNReal.ofReal_mul (by nlinarith only [mul_nonneg hL hr.le])]
    congr 1
    have he : r * r ^ (p-1) = r ^ p := by
      calc
        _ = r ^ (1 : ℝ) * r ^ (p - 1) := by rw [Real.rpow_one]
        _ = r ^ (1 + (p - 1)) := (Real.rpow_add hr _ _).symm
        _ = _ := by congr 1; ring
    calc
      _ = 4 * L * D * (r * r ^ (p-1)) := by ring
      _ = _ := by rw [he]
  have hm : ENNReal.ofReal ((s.card : ℝ) * (c * r ^ p)) ≤ ENNReal.ofReal (4 * L * D * r ^ p) := calc
    _ = ∑ _x ∈ s, ENNReal.ofReal (c * r ^ p) := by
      rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∑ x ∈ s, μ (Metric.ball x r) := Finset.sum_le_sum fun x _ ↦ hreg x r hr hRr
    _ = μ (⋃ x ∈ s, Metric.ball x r) := (measure_biUnion_finset hballs fun _ _ ↦ Metric.isOpen_ball.measurableSet).symm
    _ ≤ μ K := measure_mono (iUnion₂_mono fun _ _ ↦ Metric.ball_subset_closedBall)
    _ ≤ _ := (harea r hRr _ _ _ _ hKA).trans_eq hvol
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hm
  apply (le_div_iff₀ hc).mpr
  apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hr p)).mp
  nlinarith only [hreal]

theorem card_finset_fibre_le {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {p c R L D : ℝ} (hp : 1 < p) (hc : 0 < c) (hR : 0 < R) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (μ : Measure X) (hreg : ∀ x r, 0 < r → r ≤ R →
      ENNReal.ofReal (c * r ^ p) ≤ μ (Metric.ball x r))
    (U S : X → ℝ)
    (hU : ∀ x y, |U y - U x| ≤ L * dist y x)
    (hS : ∀ x y, |S y - S x| ≤ D * dist y x ^ (p - 1))
    (harea : ∀ a b c d : ℝ,
      μ ((fun x ↦ (U x,S x)) ⁻¹' (Icc a b ×ˢ Icc c d)) ≤ volume (Icc a b ×ˢ Icc c d))
    (s : Finset X) (z : ℝ × ℝ) (hz : ∀ x ∈ s, (U x,S x) = z) :
    (s.card : ℝ) ≤ 4 * L * D / c :=
  card_finset_fibre_le_of_ball_area hp hc hR hL hD μ hreg U S univ
    (fun x _ y _ ↦ hU x y) (fun x _ y _ ↦ hS x y) s (fun _ _ ↦ subset_univ _)
    (fun r _ a b c d h ↦
      (measure_mono (show (⋃ y ∈ s, Metric.closedBall y r) ⊆
        (fun x ↦ (U x,S x)) ⁻¹' (Icc a b ×ˢ Icc c d) from h)).trans (harea a b c d)) z hz

theorem finite_fibre_of_regular_area {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    {p c R L D : ℝ} (hp : 1 < p) (hc : 0 < c) (hR : 0 < R) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (μ : Measure X) (hreg : ∀ x r, 0 < r → r ≤ R →
      ENNReal.ofReal (c * r ^ p) ≤ μ (Metric.ball x r))
    (U S : X → ℝ)
    (hU : ∀ x y, |U y - U x| ≤ L * dist y x)
    (hS : ∀ x y, |S y - S x| ≤ D * dist y x ^ (p - 1))
    (harea : ∀ a b c d : ℝ,
      μ ((fun x ↦ (U x,S x)) ⁻¹' (Icc a b ×ˢ Icc c d)) ≤ volume (Icc a b ×ˢ Icc c d))
    (z : ℝ × ℝ) : {x : X | (U x,S x) = z}.Finite := by
  classical
  by_contra hn
  obtain ⟨n, hn'⟩ := exists_nat_gt (4 * L * D / c)
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hn n
  exact hn'.not_ge (hcard ▸ card_finset_fibre_le hp hc hR hL hD μ hreg U S hU hS harea s z hs)

theorem finite_fibre_of_local_regular_area {X : Type*} [MetricSpace X]
    [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    {p c R L D : ℝ} (hp : 1 < p) (hc : 0 < c) (hR : 0 < R) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (μ : Measure X) (hreg : ∀ x r, 0 < r → r ≤ R →
      ENNReal.ofReal (c * r ^ p) ≤ μ (Metric.ball x r))
    (U S : X → ℝ) (O V : Set X) (hV : ∀ x ∈ V, Metric.closedBall x R ⊆ O)
    (hU : ∀ x ∈ O, ∀ y ∈ O, |U y - U x| ≤ L * dist y x)
    (hS : ∀ x ∈ O, ∀ y ∈ O, |S y - S x| ≤ D * dist y x ^ (p - 1))
    (harea : ∀ (K : Set X), IsCompact K → K ⊆ O → ∀ a b c d : ℝ,
      (∀ x ∈ K, (U x,S x) ∈ Icc a b ×ˢ Icc c d) → μ K ≤ volume (Icc a b ×ˢ Icc c d))
    (z : ℝ × ℝ) : {x : X | x ∈ V ∧ (U x,S x) = z}.Finite := by
  classical
  by_contra hn
  obtain ⟨n, hn'⟩ := exists_nat_gt (4 * L * D / c)
  obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hn n
  apply hn'.not_ge
  rw [← hcard]
  refine card_finset_fibre_le_of_ball_area hp hc hR hL hD μ hreg U S O hU hS s
    (fun x hx ↦ hV x (hs hx).1) ?_ z (fun x hx ↦ (hs hx).2)
  intro r hr a b c d h
  let K := ⋃ x ∈ s, Metric.closedBall x r
  have hK : IsCompact K := s.finite_toSet.isCompact_biUnion fun x _ ↦ isCompact_closedBall x r
  have hKO : K ⊆ O := iUnion₂_subset fun x hx ↦
    (Metric.closedBall_subset_closedBall hr).trans (hV x (hs hx).1)
  exact harea K hK hKO a b c d h

end AttainmentCarpet
