module

public import AttainmentCarpet.ConjugatePower
public import AttainmentCarpet.FiniteFaces
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Individual edge rectangles

Each tile is a closed product of unordered intervals of voltage and stream
values. Its Lebesgue area is the energy of the corresponding edge, also for
a point tile.
-/

public section

open Set MeasureTheory

namespace AttainmentCarpet

/-- The tile of an original edge for the voltage and stream data. -/
@[expose] def edgeTile {n : ℕ} (h : Vertex n → ℝ) (s : GridFace n → ℝ)
    (e : Vertex n × Vertex n) : Set (ℝ × ℝ) :=
  uIcc (h e.1) (h e.2) ×ˢ uIcc (s (rightFace e)) (s (leftFace e))

theorem isCompact_edgeTile {n : ℕ} (h : Vertex n → ℝ) (s : GridFace n → ℝ)
    (e : Vertex n × Vertex n) : IsCompact (edgeTile h s e) :=
  isCompact_Icc.prod isCompact_Icc

/-- Under the conjugate-current equation, the Lebesgue area of the
edge rectangle equals the original edge energy. -/
theorem volume_edgeTile {n : ℕ} {p : ℝ} (hp : 0 < p) (h : Vertex n → ℝ)
    (s : GridFace n → ℝ) (e : Vertex n × Vertex n)
    (hs : s (leftFace e) - s (rightFace e) = signedPower p (h e.2 - h e.1)) :
    volume (edgeTile h s e) = ENNReal.ofReal (|h e.2 - h e.1| ^ p) := by
  change ((volume : Measure ℝ).prod volume)
    (uIcc (h e.1) (h e.2) ×ˢ uIcc (s (rightFace e)) (s (leftFace e))) = _
  rw [Measure.prod_prod, Real.volume_interval, Real.volume_interval, hs,
    ← ENNReal.ofReal_mul (abs_nonneg _), tile_area hp]

end AttainmentCarpet
