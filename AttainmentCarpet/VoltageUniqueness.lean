module

public import AttainmentCarpet.ConjugatePower
public import AttainmentCarpet.VertexModulus
public import AttainmentCarpet.SideGraphConnectivity
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Uniqueness of the minimizing voltage

The strict convexity in edge increments used at the start of Section 2.
-/

public section

open Set SimpleGraph
open scoped BigOperators

namespace AttainmentCarpet

private theorem strictConvexOn_abs_rpow {p : ℝ} (hp : 1 < p) :
    StrictConvexOn ℝ univ (fun t : ℝ ↦ |t| ^ p) := by
  have hd (t : ℝ) :
      HasDerivAt (fun x : ℝ ↦ |x| ^ p) (p * signedPower p t) t := by
    simpa only [signedPower, mul_assoc] using hasDerivAt_abs_rpow t hp
  refine StrictMono.strictConvexOn_univ_of_deriv
    (show Continuous (fun t : ℝ ↦ |t| ^ p) from
      (show Differentiable ℝ (fun t : ℝ ↦ |t| ^ p) from
        fun t ↦ (hd t).differentiableAt).continuous) ?_
  intro x y hxy
  rw [(hd x).deriv, (hd y).deriv]
  exact mul_lt_mul_of_pos_left (strictMono_signedPower hp hxy) (zero_lt_one.trans hp)

private theorem abs_rpow_midpoint_lt {p x y : ℝ} (hp : 1 < p) (hxy : x ≠ y) :
    |(x + y) / 2| ^ p < (|x| ^ p + |y| ^ p) / 2 := by
  have h := (strictConvexOn_abs_rpow hp).2 (mem_univ x) (mem_univ y) hxy
    (show (0 : ℝ) < 1 / 2 by norm_num) (show (0 : ℝ) < 1 / 2 by norm_num)
    (show (1 / 2 : ℝ) + 1 / 2 = 1 by norm_num)
  simpa only [smul_eq_mul, ← mul_add, one_div, mul_comm (2⁻¹ : ℝ), ← div_eq_mul_inv,
    ← add_div] using h

/-- Two minimizing voltages have the same increment on every original edge. -/
theorem edge_increments_eq_of_minimizers {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h f : Vertex n → ℝ} (hh : HasElectrodeValues h) (hf : HasElectrodeValues f)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    (fmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p f ≤ voltageEnergy p g)
    {e : Vertex n × Vertex n} (he : e ∈ edges n) :
    h e.2 - h e.1 = f e.2 - f e.1 := by
  by_contra hdiff
  let g (a : Vertex n) := (h a + f a) / 2
  have hg : HasElectrodeValues g := by
    constructor
    · intro a ha
      simp [g, hh.1 a ha, hf.1 a ha]
    · intro a ha
      norm_num [g, hh.2 a ha, hf.2 a ha]
  have hmid (u : Vertex n × Vertex n) :
      |g u.2 - g u.1| ^ p = |((h u.2 - h u.1) + (f u.2 - f u.1)) / 2| ^ p := by
    congr 2
    dsimp [g]
    ring
  have hlt : voltageEnergy p g < (voltageEnergy p h + voltageEnergy p f) / 2 := by
    unfold voltageEnergy
    rw [← Finset.sum_add_distrib, Finset.sum_div]
    apply Finset.sum_lt_sum
    · intro u _
      rw [hmid]
      by_cases h₀ : h u.2 - h u.1 = f u.2 - f u.1
      · rw [h₀, add_self_div_two, add_self_div_two]
      · exact (abs_rpow_midpoint_lt hp h₀).le
    · exact ⟨e, he, by rw [hmid]; exact abs_rpow_midpoint_lt hp hdiff⟩
  linarith only [hlt, hmin g hg, fmin h hh]

/-- On a connected side graph the minimizing voltage is unique. -/
theorem voltage_eq_of_minimizers_of_connected {n : ℕ} {p : ℝ} (hp : 1 < p)
    (hconn : (sideGraph n).Connected)
    {h f : Vertex n → ℝ} (hh : HasElectrodeValues h) (hf : HasElectrodeValues f)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    (fmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p f ≤ voltageEnergy p g) :
    h = f := by
  have hwidth : 0 < (3 : ℕ) ^ n := pow_pos (by decide) _
  let a : Vertex n := ⟨(⟨0, hwidth⟩, ⟨0, hwidth⟩), fun _ h ↦ by
    simpa only [Nat.zero_div, Nat.zero_mod, Nat.zero_ne_one] using h.2⟩
  have ha : h a = f a := (hh.1 a rfl).trans (hf.1 a rfl).symm
  have along {u v : Vertex n} (w : (sideGraph n).Walk u v) : h v - f v = h u - f u := by
    induction w with
    | nil => rfl
    | @cons u z v huz _ ih =>
      have hadj : IsSideEdge u z ∨ IsSideEdge z u := huz
      have step : h z - f z = h u - f u := by
        rcases hadj with h₀ | h₁
        · have he : (u, z) ∈ edges n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₀⟩
          linarith only [edge_increments_eq_of_minimizers hp hh hf hmin fmin he]
        · have he : (z, u) ∈ edges n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩
          linarith only [edge_increments_eq_of_minimizers hp hh hf hmin fmin he]
      exact ih.trans step
  funext b
  obtain ⟨w⟩ := hconn a b
  linarith only [along w, ha]

/-- On the retained-square graph the two-column minimizing voltage is unique. -/
theorem voltage_eq_of_minimizers {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h f : Vertex n → ℝ} (hh : HasElectrodeValues h) (hf : HasElectrodeValues f)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    (fmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p f ≤ voltageEnergy p g) :
    h = f := voltage_eq_of_minimizers_of_connected hp (sideGraph_connected n) hh hf hmin fmin

end AttainmentCarpet
