module

public import AttainmentCarpet.LatticePaths

/-!
# Rectangular blocks of lattice vertices

These blocks include all integer positions, including positions in an
absent square of the underlying carpet graph.
-/

public section

open Relation

namespace AttainmentCarpet

/-- Fine positions belonging to the block with the given coarse indices. -/
@[expose] def LatticeBlock (m : ℕ) (a z : ℕ × ℕ) : Prop :=
  z.1 / m = a.1 ∧ z.2 / m = a.2

theorem latticeBlock_iff_bounds {m : ℕ} (hm : 0 < m) (a z : ℕ × ℕ) :
    LatticeBlock m a z ↔
      m * a.1 ≤ z.1 ∧ z.1 < m * a.1 + m ∧ m * a.2 ≤ z.2 ∧ z.2 < m * a.2 + m := by
  have hc (x u : ℕ) : x / m = u ↔ m * u ≤ x ∧ x < m * u + m := by
    rw [← Nat.mul_succ, Nat.mul_comm m u, Nat.mul_comm m (u + 1),
      ← Nat.le_div_iff_mul_le hm, ← Nat.div_lt_iff_lt_mul hm]
    omega
  rw [LatticeBlock, hc, hc]
  tauto

theorem LatticeBlock.unique {m : ℕ} {a b z : ℕ × ℕ}
    (ha : LatticeBlock m a z) (hb : LatticeBlock m b z) : a = b :=
  Prod.ext (ha.1.symm.trans hb.1) (ha.2.symm.trans hb.2)

theorem latticeBlock_latticeConnected {m : ℕ} (hm : 0 < m) {a u v : ℕ × ℕ}
    (hu : LatticeBlock m a u) (hv : LatticeBlock m a v) :
    ReflTransGen (fun u v ↦ OffsetNeighbors u v ∧ LatticeBlock m a u ∧ LatticeBlock m a v) u v := by
  obtain ⟨hl, hr, hb, ht⟩ := (latticeBlock_iff_bounds hm _ _).mp hu
  obtain ⟨hl', hr', hb', ht'⟩ := (latticeBlock_iff_bounds hm _ _).mp hv
  have h := rectangle_latticeConnected
    (x₀ := m * a.1) (y₀ := m * a.2) (x₁ := m * a.1 + m - 1) (y₁ := m * a.2 + m - 1)
    (a := u) (b := v) ⟨hl, by omega, hb, by omega⟩ ⟨hl', by omega, hb', by omega⟩
  refine ReflTransGen.mono ?_ _ _ h
  rintro a b ⟨hn, hu, hv⟩
  exact ⟨hn,
    (latticeBlock_iff_bounds hm _ _).mpr ⟨hu.1, by omega, hu.2.2.1, by omega⟩,
    (latticeBlock_iff_bounds hm _ _).mpr ⟨hv.1, by omega, hv.2.2.1, by omega⟩⟩

private theorem div_succ_le_succ_div {m x : ℕ} (hm : 0 < m) : (x + 1) / m ≤ x / m + 1 := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hm]
  have h := (Nat.div_lt_iff_lt_mul hm).mp (Nat.lt_succ_self (x / m))
  change x < (x / m + 1) * m at h
  rw [Nat.succ_mul]
  omega

theorem LatticeBlock.neighbors_or_eq {m : ℕ} (hm : 0 < m) {a b u v : ℕ × ℕ}
    (hu : LatticeBlock m a u) (hv : LatticeBlock m b v) (huv : OffsetNeighbors u v) :
    a = b ∨ OffsetNeighbors a b := by
  rcases hu with ⟨hxu, hyu⟩
  rcases hv with ⟨hxv, hyv⟩
  have hx {i j : ℕ} (h : i = j + 1) : i / m = j / m ∨ i / m = j / m + 1 := by
    rw [h]
    have hl := Nat.div_le_div_right (c := m) (Nat.le_succ j)
    change j / m ≤ (j + 1) / m at hl
    have hh := div_succ_le_succ_div (x := j) hm
    omega
  rcases huv with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have ey := hyu.symm.trans ((congrArg (· / m) h₂).symm.trans hyv)
    rcases hx h₁ with e | e
    · exact Or.inl (Prod.ext (hxu.symm.trans (e.symm.trans hxv)) ey)
    · exact Or.inr (Or.inl ⟨hxv.symm.trans (e.trans (congrArg (· + 1) hxu)), ey.symm⟩)
  · have ex := hxu.symm.trans ((congrArg (· / m) h₂).symm.trans hxv)
    rcases hx h₁ with e | e
    · exact Or.inl (Prod.ext ex (hyu.symm.trans (e.symm.trans hyv)))
    · exact Or.inr (Or.inr (Or.inl ⟨hyv.symm.trans (e.trans (congrArg (· + 1) hyu)), ex.symm⟩))
  · have ey := hyv.symm.trans ((congrArg (· / m) h₂).symm.trans hyu)
    rcases hx h₁ with e | e
    · exact Or.inl (Prod.ext (hxu.symm.trans (e.trans hxv)) ey.symm)
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hxu.symm.trans (e.trans (congrArg (· + 1) hxv)), ey.symm⟩)))
  · have ex := hxv.symm.trans ((congrArg (· / m) h₂).symm.trans hxu)
    rcases hx h₁ with e | e
    · exact Or.inl (Prod.ext ex.symm (hyu.symm.trans (e.trans hyv)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨hyu.symm.trans (e.trans (congrArg (· + 1) hyv)), ex.symm⟩)))

theorem exists_neighbors_in_latticeBlocks {m : ℕ} (hm : 0 < m) {a b : ℕ × ℕ}
    (hab : OffsetNeighbors a b) :
    ∃ u v, LatticeBlock m a u ∧ LatticeBlock m b v ∧ OffsetNeighbors u v := by
  have east {a b : ℕ × ℕ} (hx : b.1 = a.1 + 1) (hy : b.2 = a.2) :
      ∃ u v, LatticeBlock m a u ∧ LatticeBlock m b v ∧ OffsetNeighbors u v := by
    let x := m * a.1
    let y := m * a.2
    have e₁ : m * b.1 = x + m := by rw [hx, Nat.mul_succ]
    have e₂ : m * b.2 = y := by rw [hy]
    refine ⟨(x + m - 1, y), (x + m, y),
      (latticeBlock_iff_bounds hm _ _).mpr ?_, (latticeBlock_iff_bounds hm _ _).mpr ?_,
      Or.inl ⟨by dsimp; omega, rfl⟩⟩
    · change x ≤ x + m - 1 ∧ x + m - 1 < x + m ∧ y ≤ y ∧ y < y + m
      omega
    · dsimp only
      omega
  have north {a b : ℕ × ℕ} (hy : b.2 = a.2 + 1) (hx : b.1 = a.1) :
      ∃ u v, LatticeBlock m a u ∧ LatticeBlock m b v ∧ OffsetNeighbors u v := by
    obtain ⟨u, v, hu, hv, h⟩ := east (a := a.swap) (b := b.swap) hy hx
    refine ⟨u.swap, v.swap, ⟨hu.2, hu.1⟩, ⟨hv.2, hv.1⟩, ?_⟩
    rcases h with h | h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inl h))
  rcases hab with ⟨hx, hy⟩ | ⟨hy, hx⟩ | ⟨hx, hy⟩ | ⟨hy, hx⟩
  · exact east hx hy
  · exact north hy hx
  · obtain ⟨v, u, hv, hu, h⟩ := east hx hy
    exact ⟨u, v, hu, hv, h.symm⟩
  · obtain ⟨v, u, hv, hu, h⟩ := north hy hx
    exact ⟨u, v, hu, hv, h.symm⟩

end AttainmentCarpet
