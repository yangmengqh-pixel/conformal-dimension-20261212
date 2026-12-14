module

public import AttainmentCarpet.EdgeTiles
public import AttainmentCarpet.EdgeEnergyMeasure
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Area control for finite tiles and weak limits of their midpoint energies

The full closed area is the area of the interior even for a point tile.
A continuous limit map inherits the area bound when the tiles at nearby
midpoints eventually fit in every enlargement of a target rectangle.
-/

public section

open Filter MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

theorem volume_interior_closed_rectangle (a b c d : ℝ) :
    volume (interior (Icc a b ×ˢ Icc c d)) = volume (Icc a b ×ˢ Icc c d) := by
  rw [interior_prod_eq, interior_Icc, interior_Icc]
  change ((volume : Measure ℝ).prod volume) (Ioo a b ×ˢ Ioo c d) =
    ((volume : Measure ℝ).prod volume) (Icc a b ×ˢ Icc c d)
  rw [Measure.prod_prod, Measure.prod_prod, Real.volume_Ioo, Real.volume_Ioo,
    Real.volume_Icc, Real.volume_Icc]

theorem volume_interior_edgeTile {n : ℕ} (h : Vertex n → ℝ) (s : GridFace n → ℝ)
    (e : Vertex n × Vertex n) : volume (interior (edgeTile h s e)) = volume (edgeTile h s e) :=
  volume_interior_closed_rectangle _ _ _ _

theorem sum_volume_le_of_disjoint_tile_interiors {ι : Type*} (t : Finset ι)
    (T : ι → Set (ℝ × ℝ)) (hT : ∀ i ∈ t, volume (interior (T i)) = volume (T i))
    (hdisj : PairwiseDisjoint (↑t) (interior ∘ T)) {R : Set (ℝ × ℝ)}
    (hsub : ∀ i ∈ t, T i ⊆ R) : (∑ i ∈ t, volume (T i)) ≤ volume R := by
  calc
    _ = ∑ i ∈ t, volume (interior (T i)) := Finset.sum_congr rfl fun i hi ↦ (hT i hi).symm
    _ = volume (⋃ i ∈ t, interior (T i)) :=
      (measure_biUnion_finset hdisj fun _ _ ↦ isOpen_interior.measurableSet).symm
    _ ≤ _ := measure_mono (iUnion₂_subset fun i hi ↦ interior_subset.trans (hsub i hi))

theorem edgeEnergyOn_le_volume_of_tiles_subset {n : ℕ} {p : ℝ} (hp : 0 < p)
    (h : Vertex n → ℝ) (s : GridFace n → ℝ) (t : Finset (Vertex n × Vertex n))
    (hconj : ∀ e ∈ t, s (leftFace e) - s (rightFace e) = signedPower p (h e.2 - h e.1))
    (hdisj : PairwiseDisjoint (↑t) (interior ∘ edgeTile h s))
    {R : Set (ℝ × ℝ)} (hsub : ∀ e ∈ t, edgeTile h s e ⊆ R) :
    ENNReal.ofReal (edgeEnergyOn p h t) ≤ volume R := by
  rw [edgeEnergyOn, ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  calc
    _ = ∑ e ∈ t, volume (edgeTile h s e) := Finset.sum_congr rfl fun e he ↦
      (volume_edgeTile hp h s e (hconj e he)).symm
    _ ≤ _ := sum_volume_le_of_disjoint_tile_interiors t (edgeTile h s)
      (fun e _ ↦ volume_interior_edgeTile h s e) hdisj hsub

end AttainmentCarpet
