module

public import AttainmentCarpet.AnnulusTerminalLoop
public import AttainmentCarpet.ClosedAnnulusOscillation

/-!
# The lattice loop stream throughout the buffered core

Every dart stays on the outer row. Hence the horizontal and vertical
steps vanish on the core rectangle. Its stream is equal to the flux
computed at the center.
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet

theorem not_annulusRank_of_inside {M x y : ℕ} (hM : 0 < M) {start : Fin 4} {s : Fin 68}
    {a : ℕ × ℕ} (ha : M * (x + 1) ≤ a.1 ∧ a.1 < M * (x + 17) ∧
      M * (y + 1) ≤ a.2 ∧ a.2 < M * (y + 17)) :
    ¬ AnnulusRank M x y start s a := by
  intro h
  have hb := (latticeBlock_iff_bounds hM _ _).mp h
  let i := annulusShift start s
  change M * (x + (annulusOffset i).1) ≤ a.1 ∧ a.1 < M * (x + (annulusOffset i).1) + M ∧
    M * (y + (annulusOffset i).2) ≤ a.2 ∧ a.2 < M * (y + (annulusOffset i).2) + M at hb
  rcases annulusOffset_boundary i with h | h | h | h
  · rw [h, add_zero, ← Nat.mul_succ] at hb
    exact hb.2.1.not_ge ha.1
  · rw [h] at hb
    exact ha.2.1.not_ge hb.1
  · rw [h, add_zero, ← Nat.mul_succ] at hb
    exact hb.2.2.2.not_ge ha.2.2.1
  · rw [h] at hb
    exact ha.2.2.2.not_ge hb.2.2.1

theorem LatticeLoop.stream_eq_center_on_annulus_core {width height m x y : ℕ}
    (L : LatticeLoop width height) (start : Fin 4)
    (hwidth : 3 ^ m * (9 * x + 18) ≤ width) (hheight : 3 ^ m * (9 * y + 18) ≤ height)
    (hR : ∀ i ≤ L.length, ∃ j : Fin 68, AnnulusRank (3 ^ m) (9 * x) (9 * y) start j (L.vertex i))
    {S : ℕ → ℕ → ℝ}
    (hx : ∀ i < width, ∀ j ≤ height, S (i + 1) j - S i j = -L.vertical i j)
    (hy : ∀ i ≤ width, ∀ j < height, S i (j + 1) - S i j = L.horizontal i j)
    {i j : ℕ} (h : AnnulusCore m x y i j) :
    S i j = S (3 ^ m * (9 * x + 9)) (3 ^ m * (9 * y + 9)) := by
  let M := 3 ^ m
  let lx := M * (9 * x + 1) + 1
  let rx := M * (9 * x + 17) - 1
  let ly := M * (9 * y + 1) + 1
  let ry := M * (9 * y + 17) - 1
  have hright : rx ≤ width := (Nat.sub_le _ _).trans
    ((Nat.mul_le_mul_left _ (by omega : 9 * x + 17 ≤ 9 * x + 18)).trans hwidth)
  have htop : ry ≤ height := (Nat.sub_le _ _).trans
    ((Nat.mul_le_mul_left _ (by omega : 9 * y + 17 ≤ 9 * y + 18)).trans hheight)
  have hOff (u v : ℕ) (hu : u ∈ Icc lx rx) (hv : v ∈ Icc ly ry) :
      L.OffLoop (u,v) := by
    intro k hk he
    obtain ⟨a, ha⟩ := hR k hk
    rw [he] at ha
    apply not_annulusRank_of_inside (grid_width_pos m) _ ha
    obtain ⟨hul, hur⟩ := hu
    obtain ⟨hvl, hvr⟩ := hv
    dsimp only [lx, rx, ly, ry, M] at *
    have hm := grid_width_pos m
    have hmx : 0 < 3 ^ m * (9 * x + 17) := Nat.mul_pos hm (by omega)
    have hmy : 0 < 3 ^ m * (9 * y + 17) := Nat.mul_pos hm (by omega)
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hctr := annulusCore_center m x y
  refine stream_eq_on_rectangle_of_zero_steps S ?_ ?_ h.1 h.2 hctr.1 hctr.2
  · intro u hu v hv
    have hstep := hx u (hu.2.trans_le hright) v (hv.2.trans htop)
    have hz := (L.incident_steps_zero (hOff u v ⟨hu.1, hu.2.le⟩ hv)).2.2.1
    rwa [hz, neg_zero] at hstep
  · intro u hu v hv
    have hstep := hy u (hu.2.trans hright) v (hv.2.trans_le htop)
    have hz := (L.incident_steps_zero (hOff u v hu ⟨hv.1, hv.2.le⟩)).1
    rwa [hz] at hstep

end AttainmentCarpet
