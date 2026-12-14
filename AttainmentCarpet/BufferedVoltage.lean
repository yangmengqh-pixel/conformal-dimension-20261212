module

public import AttainmentCarpet.PartialAnnulusVoltage

/-!
# Buffered voltage on all interior configurations of the carpet

Choose the enclosing coarse corner and split according to its retained
quadrants. The cost constant is independent of the pattern.
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet

theorem buffered_voltage_sub_le_energy {k m : ℕ} (hm : 0 < m)
    {a b : Vertex (k + 2)} (hab : TouchingNeighborhood a b)
    (hboundary : ∀ j, 25 ≤ gridIndex a j ∧ gridIndex a j + 25 < 3 ^ (k + 2))
    {p : ℝ} (hp : 1 < p) {h : Vertex ((k + 2) + m) → ℝ}
    (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    (hmin : ∀ g : Vertex ((k + 2) + m) → ℝ, HasElectrodeValues g →
      voltageEnergy p h ≤ voltageEnergy p g)
    {u v : Vertex ((k + 2) + m)}
    (hu : InFineBlocks (fun c ↦ TouchingNeighborhood a c ∨ TouchingNeighborhood b c) u)
    (hv : InFineBlocks (fun c ↦ TouchingNeighborhood a c ∨ TouchingNeighborhood b c) v) :
    let q := p / (p - 1)
    let C := (2 : ℝ) ^ (q - 1) * oppositeColumnCapacity m p ^ (1 - q)
    |h v - h u| ≤ edgeEnergyOn p h
      (annulusSquareEdges k m (nearestAnnulusCorner (gridIndex a 0) - 1)
        (nearestAnnulusCorner (gridIndex a 1) - 1)) ^ (1 / p) * (68 * (C + 1)) ^ (1 / q) := by
  classical
  obtain ⟨hx₀, hx⟩ := nearestAnnulusCorner_strictly_inside (hboundary 0).1 (hboundary 0).2
  obtain ⟨hy₀, hy⟩ := nearestAnnulusCorner_strictly_inside (hboundary 1).1 (hboundary 1).2
  let x := nearestAnnulusCorner (gridIndex a 0)
  let y := nearestAnnulusCorner (gridIndex a 1)
  let P (c : Vertex (k + 2)) := TouchingNeighborhood a c ∨ TouchingNeighborhood b c
  let q := p / (p - 1)
  let C := (2 : ℝ) ^ (q - 1) * oppositeColumnCapacity m p ^ (1 - q)
  let s := annulusSquareEdges k m (x - 1) (y - 1)
  change |h v - h u| ≤ edgeEnergyOn p h s ^ (1 / p) * (68 * (C + 1)) ^ (1 / q)
  have hbound {w z : Vertex ((k + 2) + m)} (hw : InFineBlocks P w) (hz : InFineBlocks P z) :
      h z - h w ≤ edgeEnergyOn p h s ^ (1 / p) * (68 * (C + 1)) ^ (1 / q) := by
    by_cases hfull : ∀ r, IsRetained (quadrantGrid x y hx₀ hx hy₀ hy r)
    · exact buffered_voltage_sub_le_closed_energy hm hab hx₀ hx hy₀ hy hfull hp hh hrange hmin hw hz
    · have hmiss : ∃ r, ¬ IsRetained (quadrantGrid x y hx₀ hx hy₀ hy r) := not_forall.mp hfull
      have hex := exists_retained_nearest_quadrant a hx₀ hx hy₀ hy
      obtain ⟨start, two, hchunk⟩ := exists_partialAnnulus_retained_chunk hx₀ hx hy₀ hy hex hmiss
      have hcore (d : Vertex ((k + 2) + m)) (hd : InFineBlocks P d) :
          AnnulusCore m (x - 1) (y - 1) (gridIndex d 0) (gridIndex d 1) := by
        obtain ⟨c, d, hc, rfl⟩ := hd
        exact annulusCore_of_subcell_of_two_touchingNeighborhoods hab hc hx₀ hy₀ d
      exact voltage_sub_le_partialAnnulus_energy hm hx₀ hx hy₀ hy start two hchunk hp hh hrange hmin
        (hcore w hw) (hcore z hz)
  exact abs_le.mpr ⟨by linarith only [hbound hv hu], hbound hu hv⟩

end AttainmentCarpet
