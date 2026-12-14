module

public import AttainmentCarpet.BufferedStream

/-!
# Buffered voltage and stream bounds in the same energy window

The stream estimate uses regularity of the metric. The voltage estimate
uses the common positive lower bound of the finite capacities.
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet

theorem exists_uniform_buffered_voltage_bound {p κ : ℝ} (hp : 1 < p) (hκ : 0 < κ)
    (hcap : ∀ m : ℕ, 0 < m → κ ≤ oppositeColumnCapacity m p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {k m : ℕ}, 0 < m →
      ∀ {a b : Vertex (k + 2)}, TouchingNeighborhood a b →
      (∀ j, 25 ≤ gridIndex a j ∧ gridIndex a j + 25 < 3 ^ (k + 2)) →
      ∀ {h : Vertex ((k + 2) + m) → ℝ},
      HasElectrodeValues h → (∀ a, h a ∈ Icc (0 : ℝ) 1) →
      (∀ g : Vertex ((k + 2) + m) → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g) →
      ∀ {u v : Vertex ((k + 2) + m)},
        InFineBlocks (fun c ↦ TouchingNeighborhood a c ∨ TouchingNeighborhood b c) u →
        InFineBlocks (fun c ↦ TouchingNeighborhood a c ∨ TouchingNeighborhood b c) v →
      |h v - h u| ≤ K * edgeEnergyOn p h (gridWindowEdges a m 20) ^ (1 / p) := by
  let q := p / (p - 1)
  let C := (2 : ℝ) ^ (q - 1) * κ ^ (1 - q)
  let K := (68 * (C + 1)) ^ (1 / q)
  have hp₀ := zero_lt_one.trans hp
  have hq : 0 < q := div_pos hp₀ (sub_pos.mpr hp)
  have hq' : 1 ≤ q := (le_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith)
  have hC : 0 < C := mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.rpow_pos_of_pos hκ _)
  have hK : 0 < K := Real.rpow_pos_of_pos (by positivity) _
  refine ⟨K, hK, ?_⟩
  intro k m hm a b hab hboundary h hh hrange hmin u v hu hv
  let s := annulusSquareEdges k m (nearestAnnulusCorner (gridIndex a 0) - 1)
    (nearestAnnulusCorner (gridIndex a 1) - 1)
  let t := gridWindowEdges a m 20
  let D := (2 : ℝ) ^ (q - 1) * oppositeColumnCapacity m p ^ (1 - q)
  have hs : s ⊆ t := annulusSquareEdges_subset_gridWindowEdges a (fun j ↦
    (nearestAnnulusCorner_strictly_inside (hboundary j).1 (hboundary j).2).1)
  have hE : edgeEnergyOn p h s ≤ edgeEnergyOn p h t :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have he : 0 ≤ edgeEnergyOn p h s := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hD₀ : 0 ≤ D := mul_nonneg (Real.rpow_nonneg zero_le_two _)
    (Real.rpow_nonneg (hκ.le.trans (hcap m hm)) _)
  have hD : D ≤ C := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hκ (hcap m hm) (sub_nonpos.mpr hq')) (Real.rpow_nonneg zero_le_two _)
  have hfactor : (68 * (D + 1)) ^ (1 / q) ≤ K := Real.rpow_le_rpow
    (by positivity) (mul_le_mul_of_nonneg_left (add_le_add_left hD 1) (by norm_num))
      (one_div_nonneg.mpr hq.le)
  calc
    _ ≤ edgeEnergyOn p h s ^ (1 / p) * (68 * (D + 1)) ^ (1 / q) :=
      buffered_voltage_sub_le_energy hm hab hboundary hp hh hrange hmin hu hv
    _ ≤ edgeEnergyOn p h t ^ (1 / p) * K :=
      mul_le_mul (Real.rpow_le_rpow he hE (one_div_nonneg.mpr hp₀.le)) hfactor
        (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg (he.trans hE) _)
    _ = _ := mul_comm _ _

end AttainmentCarpet
