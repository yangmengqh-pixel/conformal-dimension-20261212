module

public import AttainmentCarpet.BankCover

/-!
# A stream-height bound controls distance to a peripheral circle

The local chart supplies a compact preimage of the vertical segment.
A finite half-radius packing bounds the size of its ball cover. The
distance to the distinguished circle propagates through the cover.
-/

public section

open Set MeasureTheory
open scoped ENNReal

namespace AttainmentCarpet

theorem bank_distance_le_of_vertical_preimages {X : Type*} [MetricSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X]
    {p c R L D A : ℝ} (hp : 1 < p) (hc : 0 < c) (hL : 0 ≤ L) (hD : 0 ≤ D) (hA : 1 ≤ A)
    (μ : Measure X) (hreg : ∀ x r, 0 < r → r ≤ R → ENNReal.ofReal (c*r^p) ≤ μ (Metric.ball x r))
    (U S : X → ℝ) (O : Set X)
    (hU : ∀ x ∈ O, ∀ y ∈ O, |U y-U x| ≤ L*dist y x)
    (hS : ∀ x ∈ O, ∀ y ∈ O, |S y-S x| ≤ D*dist y x^(p-1))
    (harea : ∀ (K : Set X), IsCompact K → K ⊆ O → ∀ u v l h : ℝ,
      (∀ x ∈ K, (U x,S x) ∈ Icc u v ×ˢ Icc l h) → μ K ≤ volume (Icc u v ×ˢ Icc l h))
    (P : Set X) :
    ∃ B > (0:ℝ), ∀ (r t l h : ℝ), 0 < r → r ≤ R → h-l ≤ r^(p-1) →
      ∀ (K : Set X), IsCompact K → ContinuousOn (fun x ↦ (U x,S x)) K →
      (∀ x ∈ K, Metric.closedBall x r ⊆ O) →
      ((fun x ↦ (U x,S x)) '' K = {t} ×ˢ Icc l h) →
      (∀ x ∈ K, ∀ y ∈ K, U x = U y → S x = S y →
        Metric.infDist y P ≤ A*Metric.infDist x P) →
      (K ∩ P).Nonempty → ∀ x ∈ K, Metric.infDist x P ≤ B*r := by
  let C := 2*L*(1+2*D)*(2:ℝ)^p/c
  obtain ⟨M,hM⟩ := exists_nat_gt C
  let B := (A+2)^M*2
  have hbase : 1 ≤ A+2 := by linarith only [hA]
  refine ⟨B,mul_pos (pow_pos (zero_lt_one.trans_le hbase) _) zero_lt_two,?_⟩
  intro r t l h hr hrR hheight K hK hFK hball himage hlink hmeet x hx
  let F (z : X) := (U z,S z)
  have hcard (s : Finset X) (hs : (↑s : Set X) ⊆ K)
      (hsep : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → r ≤ dist x y) : (s.card : ℝ) ≤ C := by
    refine card_vertical_fibre_packing_le (t := t) hp hc hL hD hr hrR hheight μ hreg U S O hU hS harea s
      (fun z hz ↦ hball z (hs hz)) ?_ hsep
    intro z hz
    have hz' : F z ∈ F '' K := mem_image_of_mem F (hs hz)
    rw [himage] at hz'
    exact hz'
  obtain ⟨s,_,hsC,hs⟩ := exists_closedBall_cover_of_separated_card_bound K hr.le hcard
  obtain ⟨z,hz,hzP⟩ := hmeet
  have hconn : IsPreconnected (F '' K) := by
    rw [himage]
    exact isPreconnected_singleton.prod isPreconnected_Icc
  have hδz : Metric.infDist z P = 0 := Metric.infDist_zero_of_mem hzP
  have hKlink (x : X) (hx : x ∈ K) (y : X) (hy : y ∈ K) (h : F x = F y) :
      Metric.infDist y P ≤ A*Metric.infDist x P := hlink x hx y hy (congrArg Prod.fst h) (congrArg Prod.snd h)
  have hd := distance_le_of_connected_image_ball_cover F K hK hFK s hr.le hA hs hconn
    (fun z ↦ Metric.infDist z P) (fun _ ↦ Metric.infDist_nonneg) (Metric.lipschitz_infDist_pt P)
    hKlink hz hδz hx
  have hsM : s.card ≤ M := by exact_mod_cast hsC.trans hM.le
  calc
    _ ≤ _ := hd
    _ ≤ (A+2)^M*(2*r) := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hbase hsM) (by positivity)
    _ = _ := by dsimp [B]; ring

end AttainmentCarpet
