module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# Positive cell weights at a smaller exponent

A small sum of positive powers persists at a slightly smaller exponent.
Adding a common positive number gives a normalized weight family and
preserves each symmetry of the original bounds.
-/

public section

open Filter Set
open scoped BigOperators Topology

namespace AttainmentCarpet

theorem exists_positive_cell_weights {ι : Type*} [Fintype ι] [Nontrivial ι]
    {p : ℝ} (hp : 1 < p) (b : ι → ℝ) (hb : ∀ i, 0 ≤ b i)
    (hsmall : (∑ i, b i ^ p) < 1) :
    ∃ (q δ : ℝ), 1 < q ∧ q < p ∧ 0 < δ ∧
      (∀ i, 0 < b i + δ ∧ b i + δ < 1) ∧ (∑ i, (b i + δ) ^ q) = 1 := by
  classical
  let F (t : ℝ) := ∑ i, b i ^ t
  have hF : ContinuousAt F p := by
    let f (s : Finset ι) (t : ℝ) := ∑ i ∈ s, b i ^ t
    change ContinuousAt (f Finset.univ) p
    have h (s : Finset ι) : ContinuousAt (f s) p := by
      induction s using Finset.induction_on with
      | empty => simpa [f] using (continuousAt_const : ContinuousAt (fun _ : ℝ ↦ (0 : ℝ)) p)
      | insert i s hi ih =>
        have he : f (insert i s) = fun t ↦ b i ^ t + f s t := by
          funext t
          simp [f, hi]
        rw [he]
        exact (Real.continuousAt_const_rpow' (zero_lt_one.trans hp).ne').add ih
    exact h _
  have hfSmall : ∀ᶠ t in 𝓝[<] p, F t < 1 :=
    (hF.eventually_lt continuousAt_const hsmall).filter_mono nhdsWithin_le_nhds
  have hfOne : ∀ᶠ t in 𝓝[<] p, 1 < t :=
    (continuousAt_const.eventually_lt continuousAt_id hp).filter_mono nhdsWithin_le_nhds
  have hfBelow : ∀ᶠ t in 𝓝[<] p, t < p := self_mem_nhdsWithin
  obtain ⟨q, hqF, hq₁, hqp⟩ := (hfSmall.and (hfOne.and hfBelow)).exists
  have hq : 0 < q := zero_lt_one.trans hq₁
  let G (d : ℝ) := ∑ i, (b i + d) ^ q
  have hG : Continuous G := by
    let g (s : Finset ι) (d : ℝ) := ∑ i ∈ s, (b i + d) ^ q
    change Continuous (g Finset.univ)
    have h (s : Finset ι) : Continuous (g s) := by
      induction s using Finset.induction_on with
      | empty => simpa [g] using (continuous_const : Continuous fun _ : ℝ ↦ (0 : ℝ))
      | insert i s hi ih =>
        have he : g (insert i s) = fun d ↦ (b i + d) ^ q + g s d := by
          funext d
          simp [g, hi]
        rw [he]
        exact ((Real.continuous_rpow_const hq.le).comp (continuous_const.add continuous_id)).add ih
    exact h _
  have hG₀ : G 0 < 1 := by simpa only [G, add_zero, F] using hqF
  have hG₁ : 1 ≤ G 1 := by
    obtain ⟨i⟩ := (inferInstance : Nonempty ι)
    refine (Real.one_le_rpow (le_add_of_nonneg_left (hb i)) hq.le).trans ?_
    exact Finset.single_le_sum (fun j _ ↦ Real.rpow_nonneg (add_nonneg (hb j) zero_le_one) _) (Finset.mem_univ i)
  obtain ⟨δ, hδ, hsum⟩ := intermediate_value_Icc zero_le_one hG.continuousOn ⟨hG₀.le, hG₁⟩
  have hδ₀ : 0 < δ := lt_of_le_of_ne hδ.1 (fun he ↦ hG₀.ne (he.symm ▸ hsum))
  have hpos (i : ι) : 0 < b i + δ := add_pos_of_nonneg_of_pos (hb i) hδ₀
  refine ⟨q, δ, hq₁, hqp, hδ₀, fun i ↦ ⟨hpos i, ?_⟩, hsum⟩
  by_contra! hge
  obtain ⟨j, hji⟩ := exists_ne i
  have hj : j ∈ (Finset.univ : Finset ι).erase i := Finset.mem_erase.mpr ⟨hji, Finset.mem_univ _⟩
  have hj' : 0 < (b j + δ) ^ q := Real.rpow_pos_of_pos (hpos j) _
  have hg : (b j + δ) ^ q ≤ ∑ j ∈ (Finset.univ : Finset ι).erase i, (b j + δ) ^ q :=
    Finset.single_le_sum (fun l _ ↦ Real.rpow_nonneg (hpos l).le _) hj
  have he : (∑ j ∈ (Finset.univ : Finset ι).erase i, (b j + δ) ^ q) + (b i + δ) ^ q = 1 := by
    rw [Finset.sum_erase_add _ _ (Finset.mem_univ _)]
    exact hsum
  linarith only [hj', hg, he, Real.one_le_rpow hge hq.le]

end AttainmentCarpet
