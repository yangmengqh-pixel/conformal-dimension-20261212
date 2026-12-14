module

public import AttainmentCarpet.FiniteFibres
import Mathlib.Data.Nat.Find
import Mathlib.Tactic.LinearCombination

/-!
# A uniform packing bound above a short vertical segment

When the segment has height at most r^(p-1), the image of the
disjoint half-radius balls has area of order r^p.
-/

public section

open Set MeasureTheory
open scoped ENNReal BigOperators

namespace AttainmentCarpet

theorem card_vertical_fibre_packing_le {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {p c R L D r t b e : ℝ} (hp : 1 < p) (hc : 0 < c) (hL : 0 ≤ L) (hD : 0 ≤ D)
    (hr : 0 < r) (hrR : r ≤ R) (hheight : e-b ≤ r^(p-1))
    (μ : Measure X) (hreg : ∀ x s, 0 < s → s ≤ R → ENNReal.ofReal (c*s^p) ≤ μ (Metric.ball x s))
    (U S : X → ℝ) (O : Set X)
    (hU : ∀ x ∈ O, ∀ y ∈ O, |U y-U x| ≤ L*dist y x)
    (hS : ∀ x ∈ O, ∀ y ∈ O, |S y-S x| ≤ D*dist y x ^ (p-1))
    (harea : ∀ (K : Set X), IsCompact K → K ⊆ O → ∀ u v l h : ℝ,
      (∀ x ∈ K, (U x,S x) ∈ Icc u v ×ˢ Icc l h) → μ K ≤ volume (Icc u v ×ˢ Icc l h))
    (s : Finset X) (hs : ∀ x ∈ s, Metric.closedBall x r ⊆ O)
    (hvert : ∀ x ∈ s, U x = t ∧ S x ∈ Icc b e)
    (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y) :
    (s.card : ℝ) ≤ 2*L*(1+2*D)*(2:ℝ)^p/c := by
  let R₀ := r/2
  have hR₀ : 0 < R₀ := half_pos hr
  have hRr : R₀ ≤ r := half_le_self hr.le
  let K := ⋃ x ∈ s, Metric.closedBall x R₀
  have hK : IsCompact K := s.finite_toSet.isCompact_biUnion (fun x _ ↦ isCompact_closedBall x R₀)
  have hKO : K ⊆ O := iUnion₂_subset fun x hx ↦ (Metric.closedBall_subset_closedBall hRr).trans (hs x hx)
  let A := Icc (t-L*r) (t+L*r) ×ˢ Icc (b-D*r^(p-1)) (e+D*r^(p-1))
  have hmap (x : X) (hx : x ∈ s) : Metric.closedBall x R₀ ⊆ (fun w ↦ (U w,S w)) ⁻¹' A := by
    intro w hw
    have hxO := hs x hx (Metric.mem_closedBall_self hr.le)
    have hwO := hs x hx (Metric.closedBall_subset_closedBall hRr hw)
    have hdist := (Metric.mem_closedBall.mp hw).trans hRr
    have h₀ := (hU x hxO w hwO).trans (mul_le_mul_of_nonneg_left hdist hL)
    have h₁ := (hS x hxO w hwO).trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow dist_nonneg hdist (sub_nonneg.mpr hp.le)) hD)
    rw [(hvert x hx).1,abs_le] at h₀
    rw [abs_le] at h₁
    exact ⟨⟨by linarith only [h₀.1],by linarith only [h₀.2]⟩,
      ⟨by linarith only [h₁.1,(hvert x hx).2.1],by linarith only [h₁.2,(hvert x hx).2.2]⟩⟩
  have hA : μ K ≤ volume A := harea K hK hKO _ _ _ _ (iUnion₂_subset hmap)
  have hballs : PairwiseDisjoint (↑s : Set X) (fun x ↦ Metric.ball x R₀) := by
    intro x hx y hy hne
    apply Set.disjoint_left.mpr
    intro w hw₁ hw₂
    have hu := Metric.mem_ball.mp hw₁
    have hv := Metric.mem_ball.mp hw₂
    have ht := dist_triangle x w y
    rw [dist_comm x w] at ht
    dsimp only [R₀] at hu hv
    linarith only [hsep x hx y hy hne,hu,hv,ht]
  have hmul : r * r^(p-1) = r^p := by
    calc
      r * r^(p-1) = r^(1:ℝ) * r^(p-1) := by rw [Real.rpow_one]
      _ = r^p := by rw [← Real.rpow_add hr,show (1:ℝ)+(p-1)=p by ring]
  have hvol : volume A ≤ ENNReal.ofReal (2*L*(1+2*D)*r^p) := by
    change ((volume : Measure ℝ).prod volume) A ≤ _
    dsimp only [A]
    rw [Measure.prod_prod,Real.volume_Icc,Real.volume_Icc,
      ← ENNReal.ofReal_mul (by nlinarith only [mul_nonneg hL hr.le])]
    apply ENNReal.ofReal_le_ofReal
    have h₀ : (t+L*r)-(t-L*r) = 2*L*r := by ring
    have h₁ : (e+D*r^(p-1))-(b-D*r^(p-1)) ≤ (1+2*D)*r^(p-1) := by
      linarith only [hheight]
    rw [h₀]
    refine (mul_le_mul_of_nonneg_left h₁ (by positivity)).trans_eq ?_
    rw [← hmul]
    ring
  have hmass : ENNReal.ofReal ((s.card : ℝ)*(c*R₀^p)) ≤ ENNReal.ofReal (2*L*(1+2*D)*r^p) := calc
    _ = ∑ _x ∈ s, ENNReal.ofReal (c*R₀^p) := by
      rw [Finset.sum_const,nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity)]
    _ ≤ ∑ x ∈ s, μ (Metric.ball x R₀) := Finset.sum_le_sum fun x _ ↦ hreg x _ hR₀ (hRr.trans hrR)
    _ = μ (⋃ x ∈ s, Metric.ball x R₀) :=
      (measure_biUnion_finset hballs (fun _ _ ↦ Metric.isOpen_ball.measurableSet)).symm
    _ ≤ μ K := measure_mono (iUnion₂_mono fun _ _ ↦ Metric.ball_subset_closedBall)
    _ ≤ _ := hA.trans hvol
  have hreal := (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hmass
  dsimp only [R₀] at hreal
  rw [Real.div_rpow hr.le zero_le_two] at hreal
  have hpos := Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) p
  have hrp := Real.rpow_pos_of_pos hr p
  rw [← mul_div_assoc,← mul_div_assoc,div_le_iff₀ hpos] at hreal
  apply (le_div_iff₀ hc).mpr
  apply (mul_le_mul_iff_right₀ hrp).mp
  linear_combination hreal

theorem exists_closedBall_cover_of_separated_card_bound {X : Type*} [MetricSpace X]
    (E : Set X) {r C : ℝ} (hr : 0 ≤ r)
    (hcard : ∀ s : Finset X, (↑s : Set X) ⊆ E →
      (∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y) → (s.card : ℝ) ≤ C) :
    ∃ s : Finset X, (↑s : Set X) ⊆ E ∧ (s.card : ℝ) ≤ C ∧
      E ⊆ ⋃ x ∈ s, Metric.closedBall x r := by
  classical
  obtain ⟨N,hN⟩ := exists_nat_gt C
  let good (s : Finset X) : Prop := (↑s : Set X) ⊆ E ∧ ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y
  let P (n : ℕ) := ∃ s : Finset X, good s ∧ s.card = n
  have hzero : P 0 := ⟨∅,by simp [good],Finset.card_empty⟩
  let n := Nat.findGreatest P N
  obtain ⟨s,hg,hns⟩ := Nat.findGreatest_spec (P := P) (Nat.zero_le N) hzero
  have hsc := hcard s hg.1 hg.2
  refine ⟨s,hg.1,hsc,?_⟩
  intro x hx
  by_contra hn
  have hFar (y : X) (hy : y ∈ s) : r < dist x y := by
    apply lt_of_not_ge
    intro h
    exact hn (mem_iUnion₂.mpr ⟨y,hy,h⟩)
  have hxnot : x ∉ s := by
    intro h
    exact (hFar x h).not_ge (by simpa only [dist_self] using hr)
  have hins : good (insert x s) := by
    refine ⟨?_,?_⟩
    · intro y hy
      rcases Finset.mem_insert.mp hy with rfl | hy
      · exact hx
      · exact hg.1 hy
    · intro u hu v hv hne
      rcases Finset.mem_insert.mp hu with hu' | hu'
      · rcases Finset.mem_insert.mp hv with hv' | hv'
        · exact (hne (hu'.trans hv'.symm)).elim
        · exact hu'.symm ▸ (hFar v hv').le
      · rcases Finset.mem_insert.mp hv with hv' | hv'
        · rw [hv',dist_comm]
          exact (hFar u hu').le
        · exact hg.2 _ hu' _ hv' hne
  have hNear : (insert x s).card ≤ N := by
    exact_mod_cast ((hcard (insert x s) hins.1 hins.2).trans hN.le)
  have hmax := Nat.le_findGreatest (P := P) hNear ⟨_,hins,rfl⟩
  rw [← hns,Finset.card_insert_of_notMem hxnot] at hmax
  omega

end AttainmentCarpet
