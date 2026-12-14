module

public import AttainmentCarpet.CycleVoltageBound
public import AttainmentCarpet.CirculationDecomposition
public import AttainmentCarpet.EnergyPairing
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The voltage bound from a closed enclosing current

The signed vertical-ray flux at the core is the weighted sum of the
cycle streams there. Each nonzero cycle stream costs a voltage variation
across the cycle. The decomposition adds these costs without cancellation.
-/

public section

open Relation Set
open scoped BigOperators

namespace AttainmentCarpet

/-- Sum of the horizontal currents below the specified corner. -/
@[expose] noncomputable def lowerRayFlux {n : ℕ} (J : Vertex n × Vertex n → ℝ)
    (i j : ℕ) : ℝ := ∑ y ∈ Finset.range j, horizontalCurrent J i y

theorem stream_eq_lowerRayFlux {n : ℕ} {J : Vertex n × Vertex n → ℝ} {S : ℕ → ℕ → ℝ}
    (hbot : ∀ i ≤ 3 ^ n, S i 0 = 0)
    (hup : ∀ i ≤ 3 ^ n, ∀ j < 3 ^ n, S i (j + 1) - S i j = horizontalCurrent J i j)
    (i : ℕ) (hi : i ≤ 3 ^ n) (j : ℕ) (hj : j ≤ 3 ^ n) : S i j = lowerRayFlux J i j := by
  induction j with
  | zero => simpa only [lowerRayFlux, Finset.range_zero, Finset.sum_empty] using hbot i hi
  | succ j ih =>
    have h := hup i hi j hj
    rw [lowerRayFlux, Finset.sum_range_succ, ← lowerRayFlux, ← ih (Nat.le_of_succ_le hj), ← h]
    ring

theorem sum_list_map_comm {α β : Type*} (s : Finset α) (L : List β) (F : α → β → ℝ) :
    (∑ a ∈ s, (L.map (F a)).sum) = (L.map (fun b ↦ ∑ a ∈ s, F a b)).sum := by
  induction L with
  | nil => simp
  | cons b L ih => simp only [List.map_cons, List.sum_cons, Finset.sum_add_distrib, ih]

theorem sum_map_le_sum_map {α : Type*} (L : List α) {f g : α → ℝ}
    (h : ∀ a ∈ L, f a ≤ g a) : (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a List.mem_cons_self) (ih (fun b hb ↦ h b (List.mem_cons_of_mem _ hb)))

theorem lowerRayFlux_eq_sum_of_decomposition {n : ℕ} (J : Vertex n × Vertex n → ℝ)
    {L : List (ℝ × (primalFaceGraph n).CycleOnEdges)}
    (hJ : ∀ e ∈ edges n, (L.map (fun w ↦ w.1 * w.2.current e)).sum = J e)
    (i j : ℕ) : lowerRayFlux J i j =
      (L.map (fun w ↦ w.1 * lowerRayFlux w.2.current i j)).sum := by
  classical
  unfold lowerRayFlux horizontalCurrent
  calc
    _ = ∑ y ∈ Finset.range j, ∑ e ∈ edges n,
        (L.map (fun w ↦ if CrossesUpward e i y then w.1 * w.2.current e else 0)).sum := by
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro e he
      by_cases h : CrossesUpward e i y
      · simpa only [h, ite_true] using (hJ e he).symm
      · simp [h]
    _ = _ := by
      simp_rw [sum_list_map_comm]
      apply congrArg List.sum
      apply List.map_congr_left
      intro w _
      simp only [Finset.mul_sum, mul_ite, mul_zero]

theorem voltage_sub_le_currentVariation_of_enclosing_flux {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    (J : Vertex n × Vertex n → ℝ) (hJ : ∀ x, vertexCharge J x = 0)
    {a b : Vertex n}
    (hab : ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ OffCurrent J u ∧ OffCurrent J v) a b)
    (hflux : 1 ≤ lowerRayFlux J a.val.1.val a.val.2.val) :
    h b - h a ≤ ∑ e ∈ edges n, |h e.2 - h e.1| * |J e| := by
  by_cases hv : h b ≤ h a
  · exact (sub_nonpos.mpr hv).trans (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hv' : 0 ≤ h b - h a := sub_nonneg.mpr (le_of_lt (lt_of_not_ge hv))
  obtain ⟨L, hpos, hL⟩ := (primalFaceGraph n).exists_positive_cycle_decomposition J hJ
  let F (e : Vertex n × Vertex n) := |h e.2 - h e.1|
  let V (K : Vertex n × Vertex n → ℝ) := ∑ e ∈ edges n, F e * |K e|
  have hvar : V J = (L.map (fun w ↦ w.1 * V w.2.current)).sum := by
    unfold V
    calc
      _ = ∑ e ∈ edges n, (L.map (fun w ↦ F e * (w.1 * |w.2.current e|))).sum := by
        apply Finset.sum_congr rfl
        intro e he
        rw [List.sum_map_mul_left, (hL e he).2]
      _ = _ := by
        rw [sum_list_map_comm]
        apply congrArg List.sum
        apply List.map_congr_left
        intro w _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro e _
        ring
  have hpoint (w : ℝ × (primalFaceGraph n).CycleOnEdges) (hw : w ∈ L) :
      lowerRayFlux w.2.current a.val.1.val a.val.2.val * (h b - h a) ≤ V w.2.current := by
    obtain ⟨S, hS, hrows, hsides, hup⟩ := exists_stream_of_conservative_current w.2.current w.2.faceSum_current
    have hf := stream_eq_lowerRayFlux (fun i hi ↦ (hrows i hi).1) hup
      _ a.val.1.isLt.le _ a.val.2.isLt.le
    rw [← hf]
    by_cases hz : S a.val.1.val a.val.2.val = 0
    · rw [hz, zero_mul]
      exact Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hcycleOff {x : Vertex n} (hx : OffCurrent J x) : OffCurrent w.2.current x := by
      intro e he hinc
      have heJ := hx e he hinc
      have hs := (hL e he).2
      rw [heJ, abs_zero] at hs
      have hnon : ∀ z ∈ L, 0 ≤ z.1 * |z.2.current e| := fun z hz ↦
        mul_nonneg (hpos z hz).le (abs_nonneg _)
      have hterm : w.1 * |w.2.current e| = 0 := by
        have he' : w.1 * |w.2.current e| ∈ L.map (fun z ↦ z.1 * |z.2.current e|) := List.mem_map.mpr ⟨w, hw, rfl⟩
        exact List.all_zero_of_le_zero_le_of_sum_eq_zero (fun r hr ↦ by
          obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hr
          exact hnon z hz) hs he'
      exact abs_eq_zero.mp ((mul_eq_zero.mp hterm).resolve_left (hpos w hw).ne')
    have hsame := stream_eq_along_path_offCurrent hS hup (P := OffCurrent J)
      (fun _ hx ↦ hcycleOff hx) hab
    have hb : S b.val.1.val b.val.2.val ≠ 0 := fun h ↦ hz (hsame.trans h)
    have hbound := abs_le_one_of_cycleStream w.2 hS (hrows 0 (Nat.zero_le _)).1
      (fun j hj ↦ (hsides j hj).1) (fun j hj ↦ (hsides j hj).2)
      _ a.val.1.isLt.le _ a.val.2.isLt.le
    have hvar := voltage_sub_le_cycleVariation_of_nonzero_stream w.2 hp hh hrange hmin hS
      (fun j hj ↦ (hsides j hj).1) (fun j hj ↦ (hsides j hj).2) hz hb
    exact (mul_le_of_le_one_left hv' ((le_abs_self _).trans hbound)).trans hvar
  calc
    h b - h a ≤ lowerRayFlux J a.val.1.val a.val.2.val * (h b - h a) :=
      le_mul_of_one_le_left hv' hflux
    _ = (L.map (fun w ↦ w.1 * (lowerRayFlux w.2.current a.val.1.val a.val.2.val * (h b - h a)))).sum := by
      rw [lowerRayFlux_eq_sum_of_decomposition J (fun e he ↦ (hL e he).1), ← List.sum_map_mul_right]
      apply congrArg List.sum
      apply List.map_congr_left
      intro w _
      ring
    _ ≤ (L.map (fun w ↦ w.1 * V w.2.current)).sum :=
      sum_map_le_sum_map L (fun w hw ↦ mul_le_mul_of_nonneg_left (hpoint w hw) (hpos w hw).le)
    _ = _ := hvar.symm

theorem currentVariation_le_localEnergy {n : ℕ} {p : ℝ} (hp : 1 < p)
    (h : Vertex n → ℝ) (J : Vertex n × Vertex n → ℝ)
    {s : Finset (Vertex n × Vertex n)} (hs : s ⊆ edges n)
    (hsupport : ∀ e ∈ edges n \ s, J e = 0) :
    (∑ e ∈ edges n, |h e.2 - h e.1| * |J e|) ≤ edgeEnergyOn p h s ^ (1 / p) *
      (∑ e ∈ s, |J e| ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) := by
  let F (e : Vertex n × Vertex n) := |h e.2 - h e.1| * |J e|
  have hzero : (∑ e ∈ edges n \ s, F e) = 0 :=
    Finset.sum_eq_zero fun e he ↦ by simp only [F, hsupport e he, abs_zero, mul_zero]
  have hsum : (∑ e ∈ edges n, F e) = ∑ e ∈ s, F e := by
    have h := Finset.sum_sdiff hs (f := F)
    rwa [hzero, zero_add, eq_comm] at h
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  calc
    _ = ∑ e ∈ s, F e := hsum
    _ ≤ _ := by
      simpa only [F, edgeEnergyOn, q, abs_abs] using
        Real.inner_le_Lp_mul_Lq s (fun e ↦ |h e.2 - h e.1|) (fun e ↦ |J e|) hpq

theorem voltage_sub_le_localEnergy_of_enclosing_flux {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    (J : Vertex n × Vertex n → ℝ) (hJ : ∀ x, vertexCharge J x = 0)
    {a b : Vertex n}
    (hab : ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ OffCurrent J u ∧ OffCurrent J v) a b)
    (hflux : 1 ≤ lowerRayFlux J a.val.1.val a.val.2.val)
    {s : Finset (Vertex n × Vertex n)} (hs : s ⊆ edges n)
    (hsupport : ∀ e ∈ edges n \ s, J e = 0) :
    h b - h a ≤ edgeEnergyOn p h s ^ (1 / p) *
      (∑ e ∈ s, |J e| ^ (p / (p - 1))) ^ (1 / (p / (p - 1))) := by
  exact (voltage_sub_le_currentVariation_of_enclosing_flux hp hh hrange hmin J hJ hab hflux).trans
    (currentVariation_le_localEnergy hp h J hs hsupport)

end AttainmentCarpet
