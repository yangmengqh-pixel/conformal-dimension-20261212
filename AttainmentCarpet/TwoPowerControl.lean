module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity

/-!
# A two-power quasisymmetry control

The sum of two positive powers with positive scale factors gives an
increasing homeomorphism of the nonnegative half-line.
-/

public section

open scoped NNReal

namespace AttainmentCarpet

theorem exists_twoPowerControl {K D : ℝ≥0} (hK : 0 < K) (hD : 0 < D)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    ∃ η : ℝ≥0 ≃ₜ ℝ≥0, StrictMono η ∧ ∀ t, η t = K * ((D*t)^α + (D*t)^β) := by
  let f (t : ℝ≥0) := K * ((D*t)^α + (D*t)^β)
  have hmono : StrictMono f := by
    intro x y hxy
    have hh := mul_lt_mul_of_pos_left hxy hD
    exact mul_lt_mul_of_pos_left (add_lt_add (NNReal.rpow_lt_rpow hh hα) (NNReal.rpow_lt_rpow hh hβ)) hK
  have hc : Continuous f :=
    continuous_const.mul (((NNReal.continuous_rpow_const hα.le).comp (continuous_const.mul continuous_id)).add
      ((NNReal.continuous_rpow_const hβ.le).comp (continuous_const.mul continuous_id)))
  have hf₀ : f 0 = 0 := by simp [f,hα.ne',hβ.ne']
  have hs : Function.Surjective f := by
    intro z
    let t := (z/K) ^ (1/α) / D
    have ht : (D*t)^α = z/K := by
      dsimp only [t]
      rw [mul_div_left_comm,div_self hD.ne',mul_one,NNReal.rpow_self_rpow_inv hα.ne']
    have hz : z ≤ f t := by
      dsimp only [f]
      calc
        z = K * (z/K) := by rw [mul_div_left_comm,div_self hK.ne',mul_one]
        _ ≤ _ := mul_le_mul_of_nonneg_left (ht ▸ le_add_of_nonneg_right zero_le) hK.le
    exact mem_range_of_exists_le_of_exists_ge hc ⟨0,hf₀.trans_le zero_le⟩ ⟨t,hz⟩
  let e := OrderIso.ofSurjective (OrderEmbedding.ofStrictMono f hmono) hs
  exact ⟨e.toHomeomorph,hmono,fun _ ↦ rfl⟩

end AttainmentCarpet
