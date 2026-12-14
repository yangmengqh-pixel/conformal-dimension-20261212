module

public import AttainmentCarpet.ClosedRingVoltage
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# A closed stream is constant across a rectangle with zero current steps
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet

private theorem value_eq_on_interval_of_zero_steps (f : ℕ → ℝ) {a b : ℕ}
    (hab : a ≤ b) (h : ∀ j ∈ Ico a b, f (j + 1) - f j = 0) : f b = f a := by
  have hsum : (∑ j ∈ Finset.Ico a b, (f (j + 1) - f j)) = 0 :=
    Finset.sum_eq_zero fun j hj ↦ h j (Finset.mem_Ico.mp hj)
  rw [Finset.sum_Ico_eq_sub _ hab, Finset.sum_range_sub, Finset.sum_range_sub] at hsum
  exact sub_eq_zero.mp (by linarith only [hsum] : f b - f a = 0)

theorem stream_eq_on_rectangle_of_zero_steps (S : ℕ → ℕ → ℝ) {l r b t : ℕ}
    (hx : ∀ i ∈ Ico l r, ∀ j ∈ Icc b t, S (i + 1) j - S i j = 0)
    (hy : ∀ i ∈ Icc l r, ∀ j ∈ Ico b t, S i (j + 1) - S i j = 0)
    {i j i' j' : ℕ} (hi : i ∈ Icc l r) (hj : j ∈ Icc b t)
    (hi' : i' ∈ Icc l r) (hj' : j' ∈ Icc b t) : S i j = S i' j' := by
  have hvalue (x y : ℕ) (h₁ : x ∈ Icc l r) (h₂ : y ∈ Icc b t) : S x y = S l b := by
    have hhor : S x y = S l y := by
      apply value_eq_on_interval_of_zero_steps (fun z ↦ S z y) h₁.1
      intro z hz
      exact hx z ⟨hz.1, hz.2.trans_le h₁.2⟩ y h₂
    have hver : S l y = S l b := by
      apply value_eq_on_interval_of_zero_steps (S l) h₂.1
      intro z hz
      exact hy l ⟨le_rfl, h₁.1.trans h₁.2⟩ z ⟨hz.1, hz.2.trans_le h₂.2⟩
    exact hhor.trans hver
  exact (hvalue i j hi hj).trans (hvalue i' j' hi' hj').symm

theorem lowerRayFlux_eq_on_rectangle {n : ℕ} (J : Vertex n × Vertex n → ℝ)
    (hJ : ∀ a, vertexCharge J a = 0) {l r b t : ℕ} (hr : r ≤ 3 ^ n) (ht : t ≤ 3 ^ n)
    (hx : ∀ i ∈ Ico l r, ∀ j ∈ Icc b t, verticalCurrent J i j = 0)
    (hy : ∀ i ∈ Icc l r, ∀ j ∈ Ico b t, horizontalCurrent J i j = 0)
    {i j i' j' : ℕ} (hi : i ∈ Icc l r) (hj : j ∈ Icc b t)
    (hi' : i' ∈ Icc l r) (hj' : j' ∈ Icc b t) :
    lowerRayFlux J i j = lowerRayFlux J i' j' := by
  obtain ⟨S, hS, hrows, _, hup⟩ := exists_stream_of_conservative_current J hJ
  have hbot (x : ℕ) (hx : x ≤ 3 ^ n) : S x 0 = 0 := (hrows x hx).1
  rw [← stream_eq_lowerRayFlux hbot hup i (hi.2.trans hr) j (hj.2.trans ht),
    ← stream_eq_lowerRayFlux hbot hup i' (hi'.2.trans hr) j' (hj'.2.trans ht)]
  apply stream_eq_on_rectangle_of_zero_steps S _ _ hi hj hi' hj'
  · intro u hu v hv
    have h := hS.rightStep u (hu.2.trans_le hr) v (hv.2.trans ht)
    rwa [hx u hu v hv, neg_zero] at h
  · intro u hu v hv
    have h := hup u (hu.2.trans hr) v (hv.2.trans_le ht)
    rwa [hy u hu v hv] at h

end AttainmentCarpet
