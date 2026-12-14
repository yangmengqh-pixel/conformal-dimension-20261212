module

public import AttainmentCarpet.HorizontalSlices
public import AttainmentCarpet.EnergyPairing
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Local variation estimate for a stream

Apply the Green identity to a stream threshold paired with the product of
a voltage threshold and a cutoff. Each stream level occurring across an
edge where the cutoff is one consumes at least one unit of cutoff
variation. Integrating gives the local estimate.
-/

public section

open Relation Set MeasureTheory
open scoped BigOperators ENNReal

namespace AttainmentCarpet

theorem IsGridStream.pairing_eq_zero {n : ℕ} {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S) {g : Vertex n → ℝ}
    (hg₀ : ∀ a : Vertex n, a.val.1.val = 0 → g a = 0)
    (hg₁ : ∀ a : Vertex n, a.val.1.val + 1 = 3 ^ n → g a = 0) :
    (∑ e ∈ edges n, J e * (g e.2 - g e.1)) = 0 := by
  let D : FaceGraph (Vertex n × Vertex n) (Vertex n) := ⟨edges n, Prod.snd, Prod.fst⟩
  change (∑ e ∈ D.edges, J e * D.increment g e) = _
  rw [D.sum_increment_mul_eq_sum_faceSum]
  apply Finset.sum_eq_zero
  intro a _
  change vertexCharge J a * g a = 0
  by_cases hl : a.val.1.val = 0
  · rw [hg₀ a hl, mul_zero]
  by_cases hr : a.val.1.val + 1 = 3 ^ n
  · rw [hg₁ a hr, mul_zero]
  rw [hS.charge_eq_zero a hl hr, zero_mul]

/-- The set of levels crossed by the dual segment of an edge. -/
@[expose] def streamInterval {n : ℕ} (S : ℕ → ℕ → ℝ)
    (e : Vertex n × Vertex n) : Set ℝ :=
  let x := S (rightCorner e).val.1 (rightCorner e).val.2
  let y := S (leftCorner e).val.1 (leftCorner e).val.2
  Ico (min x y) (max x y)

theorem abs_sliceCurrent_eq_indicator {n : ℕ} (S : ℕ → ℕ → ℝ) (v : ℝ)
    (e : Vertex n × Vertex n) :
    |sliceCurrent S v e| = (streamInterval S e).indicator (fun _ ↦ (1 : ℝ)) v := by
  let x := S (rightCorner e).val.1 (rightCorner e).val.2
  let y := S (leftCorner e).val.1 (leftCorner e).val.2
  change |levelStep v y - levelStep v x| = (Ico (min x y) (max x y)).indicator _ v
  rcases le_total x y with hxy | hyx
  · rw [levelStep_sub_of_le hxy, min_eq_left hxy, max_eq_right hxy]
    by_cases h : v ∈ Ico x y <;> simp [h]
  · rw [abs_sub_comm, levelStep_sub_of_le hyx, min_eq_right hyx, max_eq_left hyx]
    by_cases h : v ∈ Ico y x <;> simp [h]

theorem one_le_streamThreshold_cutoff_variation {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h φ : Vertex n → ℝ} {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hφ : ∀ a, 0 ≤ φ a)
    (hφ₀ : ∀ a : Vertex n, a.val.1.val = 0 → φ a = 0)
    (hφ₁ : ∀ a : Vertex n, a.val.1.val + 1 = 3 ^ n → φ a = 0)
    {v : ℝ} {e₀ : Vertex n × Vertex n} (he₀ : e₀ ∈ edges n)
    (hφa : φ e₀.1 = 1) (hφb : φ e₀.2 = 1) (hv : v ∈ streamInterval S e₀) :
    1 ≤ ∑ e ∈ edges n, |φ e.2 - φ e.1| * |sliceCurrent S v e| := by
  let u := min (h e₀.1) (h e₀.2)
  let T (a : Vertex n) := levelStep u (h a)
  let J := sliceCurrent (n := n) S v
  let P (e : Vertex n × Vertex n) := ((φ e.1 + φ e.2) / 2) * (J e * (T e.2 - T e.1))
  let R (e : Vertex n × Vertex n) := J e * ((T e.1 + T e.2) / 2) * (φ e.2 - φ e.1)
  have hT (a : Vertex n) : T a ∈ Icc (0 : ℝ) 1 := by
    change (ite (u < h a) (1 : ℝ) 0) ∈ _
    split_ifs <;> simp
  have hzero : (∑ e ∈ edges n, P e) + (∑ e ∈ edges n, R e) = 0 := by
    have hJ : IsGridStream J (fun i j ↦ levelStep v (S i j)) := hS.comp (levelStep v)
    rw [← Finset.sum_add_distrib, ← hJ.pairing_eq_zero
      (g := fun a ↦ φ a * T a) (fun a ha ↦ by rw [hφ₀ a ha, zero_mul])
      (fun a ha ↦ by rw [hφ₁ a ha, zero_mul])]
    apply Finset.sum_congr rfl
    intro e _
    dsimp only [P, R]
    ring
  have htile {e : Vertex n × Vertex n} (he : e ∈ edges n) :
      J e * (T e.2 - T e.1) = if (u, v) ∈ halfOpenEdgeTile h S e then 1 else 0 :=
    threshold_product_eq_tile hp hS he u v
  have hP (e : Vertex n × Vertex n) (he : e ∈ edges n) : 0 ≤ P e := by
    dsimp only [P]
    rw [htile he]
    exact mul_nonneg (div_nonneg (add_nonneg (hφ e.1) (hφ e.2)) zero_le_two)
      (by split_ifs <;> norm_num)
  have hune : h e₀.1 ≠ h e₀.2 := by
    intro hh
    have hR := hS.rotatedCurrent_eq he₀
    rw [hh, sub_self, signedPower_zero, rotatedCurrent, sub_eq_zero] at hR
    have : v ∈ Ico (S (rightCorner e₀).val.1 (rightCorner e₀).val.2)
        (S (rightCorner e₀).val.1 (rightCorner e₀).val.2) := by
      simpa only [streamInterval, hR, min_self, max_self] using hv
    exact this.2.not_ge this.1
  have he₀tile : (u, v) ∈ halfOpenEdgeTile h S e₀ :=
    ⟨⟨le_rfl, min_lt_max.mpr hune⟩, hv⟩
  have hPe₀ : P e₀ = 1 := by
    dsimp only [P]
    rw [htile he₀, ite_eq_left he₀tile, hφa, hφb]
    norm_num
  have hR (e : Vertex n × Vertex n) : -R e ≤ |φ e.2 - φ e.1| * |J e| := by
    have havg : 0 ≤ (T e.1 + T e.2) / 2 := by linarith [(hT e.1).1, (hT e.2).1]
    have havg' : (T e.1 + T e.2) / 2 ≤ 1 := by linarith [(hT e.1).2, (hT e.2).2]
    calc
      -R e ≤ |R e| := neg_le_abs _
      _ = ((T e.1 + T e.2) / 2) * (|φ e.2 - φ e.1| * |J e|) := by
        simp only [R, abs_mul, abs_of_nonneg havg]; ring
      _ ≤ _ := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right havg' (mul_nonneg (abs_nonneg _) (abs_nonneg _))
  calc
    1 = P e₀ := hPe₀.symm
    _ ≤ ∑ e ∈ edges n, P e := Finset.single_le_sum hP he₀
    _ = ∑ e ∈ edges n, -R e := by rw [Finset.sum_neg_distrib]; linarith only [hzero]
    _ ≤ _ := Finset.sum_le_sum (fun e _ ↦ hR e)

/-- Connect stream values through dual steps at edges with both endpoints
in the region where the cutoff is one. -/
@[expose] def StreamStepInCore {n : ℕ} (S : ℕ → ℕ → ℝ) (φ : Vertex n → ℝ)
    (x y : ℝ) : Prop :=
  ∃ e ∈ edges n, φ e.1 = 1 ∧ φ e.2 = 1 ∧ streamInterval S e = Ico (min x y) (max x y)

theorem exists_streamInterval_of_streamSteps {n : ℕ} {S : ℕ → ℕ → ℝ} {φ : Vertex n → ℝ}
    {x y : ℝ} (hxy : ReflTransGen (StreamStepInCore S φ) x y)
    {v : ℝ} (hv : v ∈ Ico (min x y) (max x y)) :
    ∃ e ∈ edges n, φ e.1 = 1 ∧ φ e.2 = 1 ∧ v ∈ streamInterval S e := by
  by_contra! h
  have hstep {a b : ℝ} (hab : StreamStepInCore S φ a b) : a ≤ v ↔ b ≤ v := by
    obtain ⟨e, he, h₁, h₂, hI⟩ := hab
    have hne := h e he h₁ h₂
    rw [hI] at hne
    constructor <;> intro ha <;> by_contra! hb
    · exact hne ⟨(min_le_left _ _).trans ha, hb.trans_le (le_max_right _ _)⟩
    · exact hne ⟨(min_le_right _ _).trans ha, hb.trans_le (le_max_left _ _)⟩
  have hsame : x ≤ v ↔ y ≤ v := by
    clear hv
    induction hxy with
    | refl => rfl
    | tail _ hab ih => exact ih.trans (hstep hab)
  rcases le_total x y with hxy | hyx
  · rw [min_eq_left hxy, max_eq_right hxy] at hv
    exact hv.2.not_ge (hsame.mp hv.1)
  · rw [min_eq_right hyx, max_eq_left hyx] at hv
    exact hv.2.not_ge (hsame.mpr hv.1)

private theorem lintegral_cutoffVariation {n : ℕ} (S : ℕ → ℕ → ℝ) (φ : Vertex n → ℝ)
    (e : Vertex n × Vertex n) :
    (∫⁻ v : ℝ, (streamInterval S e).indicator
      (fun _ ↦ ENNReal.ofReal |φ e.2 - φ e.1|) v) =
    ENNReal.ofReal (|φ e.2 - φ e.1| * |rotatedCurrent S e|) := by
  rw [lintegral_indicator_const (by exact measurableSet_Ico), ENNReal.ofReal_mul (abs_nonneg _)]
  unfold streamInterval rotatedCurrent
  rw [Real.volume_Ico, max_sub_min_eq_abs]

theorem abs_stream_sub_le_cutoffVariation {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h φ : Vertex n → ℝ} {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hφ : ∀ a, 0 ≤ φ a)
    (hφ₀ : ∀ a : Vertex n, a.val.1.val = 0 → φ a = 0)
    (hφ₁ : ∀ a : Vertex n, a.val.1.val + 1 = 3 ^ n → φ a = 0)
    {x y : ℝ} (hxy : ReflTransGen (StreamStepInCore S φ) x y) :
    |x - y| ≤ ∑ e ∈ edges n, |φ e.2 - φ e.1| * |rotatedCurrent S e| := by
  let F (e : Vertex n × Vertex n) :=
    (streamInterval S e).indicator (fun _ ↦ ENNReal.ofReal |φ e.2 - φ e.1|)
  let I := Ico (min x y) (max x y)
  have hmon (v : ℝ) : I.indicator (fun _ ↦ (1 : ℝ≥0∞)) v ≤ ∑ e ∈ edges n, F e v := by
    by_cases hv : v ∈ I
    · obtain ⟨e, he, ha, hb, hv'⟩ := exists_streamInterval_of_streamSteps hxy hv
      have h := one_le_streamThreshold_cutoff_variation hp hS hφ hφ₀ hφ₁ he ha hb hv'
      simp only [indicator_of_mem hv]
      have hF (e : Vertex n × Vertex n) :
          F e v = ENNReal.ofReal (|φ e.2 - φ e.1| * |sliceCurrent S v e|) := by
        rw [abs_sliceCurrent_eq_indicator]
        by_cases he : v ∈ streamInterval S e <;> simp [F, he]
      simp only [hF, ← ENNReal.ofReal_sum_of_nonneg
        (fun e (_ : e ∈ edges n) ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))]
      exact ENNReal.ofReal_one ▸ ENNReal.ofReal_le_ofReal h
    · simp [hv]
  have h := lintegral_mono (μ := volume) hmon
  rw [lintegral_indicator_const (by exact measurableSet_Ico), one_mul, lintegral_finsetSum
    _ (fun e _ ↦ measurable_const.indicator (by exact measurableSet_Ico))] at h
  simp only [lintegral_cutoffVariation, ← ENNReal.ofReal_sum_of_nonneg
    (fun e (_ : e ∈ edges n) ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)),
    I, Real.volume_Ico, max_sub_min_eq_abs'] at h
  exact (ENNReal.ofReal_le_ofReal_iff (Finset.sum_nonneg
    fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))).mp h

theorem abs_stream_sub_le_localEnergy {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h φ : Vertex n → ℝ} {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hφ : ∀ a, 0 ≤ φ a)
    (hφ₀ : ∀ a : Vertex n, a.val.1.val = 0 → φ a = 0)
    (hφ₁ : ∀ a : Vertex n, a.val.1.val + 1 = 3 ^ n → φ a = 0)
    {s : Finset (Vertex n × Vertex n)} (hs : s ⊆ edges n)
    (hsupport : ∀ e ∈ edges n \ s, φ e.2 = φ e.1)
    {x y : ℝ} (hxy : ReflTransGen (StreamStepInCore S φ) x y) :
    |x - y| ≤ edgeEnergyOn p φ s ^ (1 / p) *
      edgeEnergyOn p h s ^ (1 / (p / (p - 1))) := by
  let W (e : Vertex n × Vertex n) := |φ e.2 - φ e.1| * |rotatedCurrent S e|
  have hW : (∑ e ∈ edges n \ s, W e) = 0 := Finset.sum_eq_zero fun e he ↦ by
    simp only [W, hsupport e he, sub_self, abs_zero, zero_mul]
  have hsum : (∑ e ∈ edges n, W e) = ∑ e ∈ s, W e := by
    have he := Finset.sum_sdiff hs (f := W)
    rwa [hW, zero_add, eq_comm] at he
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  calc
    _ ≤ ∑ e ∈ edges n, W e := abs_stream_sub_le_cutoffVariation hp hS hφ hφ₀ hφ₁ hxy
    _ = ∑ e ∈ s, |φ e.2 - φ e.1| * |signedPower p (h e.2 - h e.1)| := by
      rw [hsum]
      exact Finset.sum_congr rfl fun e he ↦ by
        dsimp only [W]
        rw [hS.rotatedCurrent_eq (hs he)]
    _ ≤ _ := by
      simpa only [edgeEnergyOn, q, abs_abs, abs_signedPower_rpow_conjugate hp] using
        Real.inner_le_Lp_mul_Lq s (fun e ↦ |φ e.2 - φ e.1|)
          (fun e ↦ |signedPower p (h e.2 - h e.1)|) hpq

end AttainmentCarpet
