module

public import AttainmentCarpet.BufferedAnnulusPlacement
public import AttainmentCarpet.ClosedAnnulusOscillation

/-!
# The buffered voltage estimate in the four-retained-quadrant case

The chosen cells and their touching neighbors lift to a connected
interior core. The outer ring sits in the surrounding four-quadrant
square and gives the voltage bound there.
-/

public section

open Function Relation Set
open scoped BigOperators

namespace AttainmentCarpet

/-- The square consisting of the four coarse quadrants. -/
@[expose] def InAnnulusSquare {n : ℕ} (m x y : ℕ) (a : Vertex n) : Prop :=
  3 ^ m * (9 * x) ≤ gridIndex a 0 ∧ gridIndex a 0 < 3 ^ m * (9 * x + 18) ∧
    3 ^ m * (9 * y) ≤ gridIndex a 1 ∧ gridIndex a 1 < 3 ^ m * (9 * y + 18)

/-- Edges with at least one endpoint in the four-quadrant square. -/
@[expose] noncomputable def annulusSquareEdges (k m x y : ℕ) :
    Finset (Vertex ((k + 2) + m) × Vertex ((k + 2) + m)) := by
  classical
  exact (edges ((k + 2) + m)).filter fun e ↦ InAnnulusSquare m x y e.1 ∨ InAnnulusSquare m x y e.2

theorem inAnnulusSquare_of_mem_annulusBlock {k m x y : ℕ} (Q : Fin 2 × Fin 2 → Vertex k)
    (hx : ∀ q, gridIndex (Q q) 0 = x + q.1.val) (hy : ∀ q, gridIndex (Q q) 1 = y + q.2.val)
    {z : Vertex ((k + 2) + m)} {i : Fin 68}
    (hz : z ∈ range (subcellVertex (m := m) (annulusBlock Q i))) :
    InAnnulusSquare m x y z := by
  have h₀ := (mem_range_subcellVertex_iff (annulusBlock Q i) z).mp hz 0
  have h₁ := (mem_range_subcellVertex_iff (annulusBlock Q i) z).mp hz 1
  rw [annulusBlock_index_zero Q hx, ← Nat.mul_succ] at h₀
  rw [annulusBlock_index_one Q hy, ← Nat.mul_succ] at h₁
  exact ⟨(Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans h₀.1,
    h₀.2.trans_le (Nat.mul_le_mul_left _ (by have h := (annulusOffset_lt i).1; omega)),
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans h₁.1,
    h₁.2.trans_le (Nat.mul_le_mul_left _ (by have h := (annulusOffset_lt i).2; omega))⟩

theorem buffered_voltage_sub_le_closed_energy {k m : ℕ} (hm : 0 < m)
    {a b : Vertex (k + 2)} (hab : TouchingNeighborhood a b)
    (hx₀ : 0 < nearestAnnulusCorner (gridIndex a 0))
    (hx : nearestAnnulusCorner (gridIndex a 0) < 3 ^ k)
    (hy₀ : 0 < nearestAnnulusCorner (gridIndex a 1))
    (hy : nearestAnnulusCorner (gridIndex a 1) < 3 ^ k)
    (hfull : ∀ q, IsRetained (quadrantGrid (nearestAnnulusCorner (gridIndex a 0))
      (nearestAnnulusCorner (gridIndex a 1)) hx₀ hx hy₀ hy q))
    {p : ℝ} (hp : 1 < p) {h : Vertex ((k + 2) + m) → ℝ}
    (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    (hmin : ∀ g : Vertex ((k + 2) + m) → ℝ, HasElectrodeValues g →
      voltageEnergy p h ≤ voltageEnergy p g)
    {u v : Vertex ((k + 2) + m)}
    (hu : InFineBlocks (fun c ↦ TouchingNeighborhood a c ∨ TouchingNeighborhood b c) u)
    (hv : InFineBlocks (fun c ↦ TouchingNeighborhood a c ∨ TouchingNeighborhood b c) v) :
    let q := p / (p - 1)
    let C := (2 : ℝ) ^ (q - 1) * oppositeColumnCapacity m p ^ (1 - q)
    h v - h u ≤ edgeEnergyOn p h
      (annulusSquareEdges k m (nearestAnnulusCorner (gridIndex a 0) - 1)
        (nearestAnnulusCorner (gridIndex a 1) - 1)) ^ (1 / p) * (68 * (C + 1)) ^ (1 / q) := by
  classical
  let x := nearestAnnulusCorner (gridIndex a 0) - 1
  let y := nearestAnnulusCorner (gridIndex a 1) - 1
  let Q (q : Fin 2 × Fin 2) : Vertex k :=
    ⟨quadrantGrid (nearestAnnulusCorner (gridIndex a 0)) (nearestAnnulusCorner (gridIndex a 1))
      hx₀ hx hy₀ hy q, hfull q⟩
  have hxQ (q : Fin 2 × Fin 2) : gridIndex (Q q) 0 = x + q.1.val := rfl
  have hyQ (q : Fin 2 × Fin 2) : gridIndex (Q q) 1 = y + q.2.val := rfl
  let P (c : Vertex (k + 2)) := TouchingNeighborhood a c ∨ TouchingNeighborhood b c
  have hcore (z : Vertex ((k + 2) + m)) (hz : InFineBlocks P z) :
      AnnulusCore m x y (gridIndex z 0) (gridIndex z 1) := by
    obtain ⟨c, d, hc, rfl⟩ := hz
    exact annulusCore_of_subcell_of_two_touchingNeighborhoods hab hc hx₀ hy₀ d
  have hins (z : Vertex ((k + 2) + m)) (hz : InFineBlocks P z) : InsideAnnulus m x y z := by
    obtain ⟨⟨hl, hr⟩, ⟨hb, ht⟩⟩ := hcore z hz
    have hpos := grid_width_pos m
    have h₀ : 0 < 3 ^ m * (9 * x + 17) := Nat.mul_pos hpos (by omega)
    have h₁ : 0 < 3 ^ m * (9 * y + 17) := Nat.mul_pos hpos (by omega)
    exact ⟨by omega, by omega, by omega, by omega⟩
  have hpath := sideConnected_fineBlocks (m := m) (sideConnected_union_touchingNeighborhoods hab) u v hu hv
  apply voltage_sub_le_closedAnnulus_energy hm Q hxQ hyQ hp hh hrange hmin (hcore u hu)
    (ReflTransGen.mono (fun a b h ↦ ⟨h.1, hins a h.2.1, hins b h.2.2⟩) u v hpath)
  · exact Finset.filter_subset _ _
  · intro e he h
    obtain ⟨i, hi⟩ := h
    exact Finset.mem_filter.mpr ⟨he, Or.inl (inAnnulusSquare_of_mem_annulusBlock Q hxQ hyQ hi)⟩

end AttainmentCarpet
