module

public import AttainmentCarpet.FiniteFaces
public import AttainmentCarpet.SubcellEmbedding
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Restriction and scaling of the conjugate stream

The local corners retain the original stream values, including the exterior
wedges of a restricted network. Scaling voltage by a reciprocal diameter
scales the associated stream by the corresponding reciprocal power.
-/

public section

namespace AttainmentCarpet

/-- Regard a model grid corner as a corner of the original fine grid. -/
@[expose] def subcellCorner {k m : ℕ} (a : Vertex k) (v : GridCorner m) : GridCorner (k + m) :=
  ⟨(3 ^ m * gridIndex a 0 + v.val.1, 3 ^ m * gridIndex a 1 + v.val.2), by
    have hbound (j : Fin 2) (t : ℕ) (ht : t ≤ 3 ^ m) :
        3 ^ m * gridIndex a j + t ≤ 3 ^ (k + m) := by
      have ha : gridIndex a j + 1 ≤ 3 ^ k := by
        fin_cases j
        · exact a.val.1.isLt
        · exact a.val.2.isLt
      calc
        _ ≤ 3 ^ m * gridIndex a j + 3 ^ m := add_le_add_right ht _
        _ = 3 ^ m * (gridIndex a j + 1) := by rw [Nat.mul_add, Nat.mul_one]
        _ ≤ 3 ^ m * 3 ^ k := Nat.mul_le_mul_left _ ha
        _ = _ := by rw [← pow_add, Nat.add_comm]
    exact ⟨hbound 0 _ v.property.1, hbound 1 _ v.property.2⟩⟩

theorem subcellCorner_leftCorner {k m : ℕ} (a : Vertex k) (e : ↥(edges m)) :
    subcellCorner a (leftCorner e.val) = leftCorner (subcellEdge a e).val := by
  apply Subtype.ext
  apply Prod.ext
  · exact (gridIndex_subcellVertex a e.val.2 0).symm
  · change 3 ^ m * gridIndex a 1 + (gridIndex e.val.1 1 + 1) =
      gridIndex (subcellVertex a e.val.1) 1 + 1
    rw [gridIndex_subcellVertex, Nat.add_assoc]

theorem subcellCorner_rightCorner {k m : ℕ} (a : Vertex k) (e : ↥(edges m)) :
    subcellCorner a (rightCorner e.val) = rightCorner (subcellEdge a e).val := by
  apply Subtype.ext
  apply Prod.ext
  · change 3 ^ m * gridIndex a 0 + (gridIndex e.val.1 0 + 1) =
      gridIndex (subcellVertex a e.val.1) 0 + 1
    rw [gridIndex_subcellVertex, Nat.add_assoc]
  · exact (gridIndex_subcellVertex a e.val.2 1).symm

theorem signedPower_div_pos (p x : ℝ) {t : ℝ} (ht : 0 < t) :
    signedPower p (x / t) = signedPower p x / t ^ (p - 1) := by
  have hv : t ^ (p - 1) = t ^ (p - 2) * t := by
    rw [show p - 1 = (p - 2) + 1 by ring, Real.rpow_add_one ht.ne']
  unfold signedPower
  rw [abs_div, abs_of_pos ht, Real.div_rpow (abs_nonneg x) ht.le, hv]
  exact div_mul_div_comm _ _ _ _

theorem rotatedCurrent_rescale_subcell {k m : ℕ} (a : Vertex k) (p : ℝ)
    {t : ℝ} (ht : 0 < t) (h₀ S₀ : ℝ) (h : Vertex (k + m) → ℝ)
    (S : ℕ → ℕ → ℝ)
    (hS : ∀ e ∈ edges (k + m), rotatedCurrent S e = signedPower p (h e.2 - h e.1))
    (e : ↥(edges m)) :
    let g (b : Vertex m) := (h (subcellVertex a b) - h₀) / t
    rotatedCurrent
      (fun i j ↦ (S (3 ^ m * gridIndex a 0 + i) (3 ^ m * gridIndex a 1 + j) - S₀) / t ^ (p - 1))
      e.val = signedPower p (g e.val.2 - g e.val.1) := by
  let e' := subcellEdge a e
  let s (v : GridCorner m) :=
    S (subcellCorner a v).val.1 (subcellCorner a v).val.2
  let g (b : Vertex m) := (h (subcellVertex a b) - h₀) / t
  change (s (leftCorner e.val) - S₀) / t ^ (p - 1) -
      (s (rightCorner e.val) - S₀) / t ^ (p - 1) = signedPower p (g e.val.2 - g e.val.1)
  have hs : s (leftCorner e.val) - s (rightCorner e.val) = rotatedCurrent S e'.val := by
    dsimp only [s, e', rotatedCurrent]
    rw [subcellCorner_leftCorner, subcellCorner_rightCorner]
  have hg : g e.val.2 - g e.val.1 = (h e'.val.2 - h e'.val.1) / t := by
    change (h (subcellVertex a e.val.2) - h₀) / t -
      (h (subcellVertex a e.val.1) - h₀) / t =
      (h (subcellVertex a e.val.2) - h (subcellVertex a e.val.1)) / t
    rw [← sub_div]
    ring
  rw [hg, signedPower_div_pos p _ ht, ← hS e'.val e'.property, ← hs, ← sub_div]
  congr 1
  ring

end AttainmentCarpet
