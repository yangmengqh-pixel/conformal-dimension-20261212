module

public import AttainmentCarpet.CellGeometry

/-!
# Side paths at corner contacts

Consecutive integer coordinates have nested sets of ternary positions carrying
the digit one. This gives a retained intermediate square at each corner contact.
-/

public section

open Set

namespace AttainmentCarpet

private theorem consecutive_ones_nested (x : ℕ) :
    (∀ k : ℕ, x / 3 ^ k % 3 = 1 → (x + 1) / 3 ^ k % 3 = 1) ∨
      (∀ k : ℕ, (x + 1) / 3 ^ k % 3 = 1 → x / 3 ^ k % 3 = 1) := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases hz : x = 0
    · subst x
      exact Or.inl (fun _ h ↦ False.elim (by simp at h))
    have hlt : x / 3 < x := Nat.div_lt_self (Nat.pos_of_ne_zero hz) (by decide)
    by_cases hr : x % 3 = 2
    · have hcarry : (x + 1) / 3 = x / 3 + 1 := by omega
      have hnext : (x + 1) % 3 = 0 := by omega
      rcases ih (x / 3) hlt with h | h
      · left
        intro k hk
        cases k with
        | zero => simp [hr] at hk
        | succ k =>
          simp only [pow_succ', ← Nat.div_div_eq_div_mul, hcarry] at hk ⊢
          exact h k hk
      · right
        intro k hk
        cases k with
        | zero => simp [hnext] at hk
        | succ k =>
          simp only [pow_succ', ← Nat.div_div_eq_div_mul, hcarry] at hk ⊢
          exact h k hk
    · have hnocarry : (x + 1) / 3 = x / 3 := by omega
      by_cases h : x % 3 = 1
      · right
        intro k hk
        cases k with
        | zero => simpa using h
        | succ k => simpa only [pow_succ', ← Nat.div_div_eq_div_mul, hnocarry] using hk
      · left
        intro k hk
        cases k with
        | zero => exact False.elim (h (by simpa using hk))
        | succ k => simpa only [pow_succ', ← Nat.div_div_eq_div_mul, hnocarry] using hk

/-- At least one of the mixed-coordinate squares is retained when the
horizontal indices are consecutive and both original squares are retained. -/
theorem isRetained_mixed_pair {n : ℕ} {a b : Vertex n} (hx : b.val.1.val = a.val.1.val + 1) :
    IsRetained (a.val.1, b.val.2) ∨ IsRetained (b.val.1, a.val.2) := by
  rcases consecutive_ones_nested a.val.1.val with h | h
  · left
    intro k hk
    exact b.property k ⟨by rw [hx]; exact h k.val hk.1, hk.2⟩
  · right
    intro k hk
    exact a.property k ⟨h k.val (by rw [← hx]; exact hk.1), hk.2⟩

private theorem adjacent_horizontal {n : ℕ} {a b : Vertex n}
    (hx : b.val.1.val = a.val.1.val + 1) (hy : a.val.2 = b.val.2) :
    (sideGraph n).Adj a b :=
  Or.inl (Or.inl ⟨hx, hy.symm⟩)

private theorem adjacent_vertical {n : ℕ} {a b : Vertex n} (hx : a.val.1 = b.val.1)
    (hy : a.val.2.val ≤ b.val.2.val + 1) (hy' : b.val.2.val ≤ a.val.2.val + 1)
    (hne : a.val.2.val ≠ b.val.2.val) : (sideGraph n).Adj a b := by
  obtain h | h : b.val.2.val = a.val.2.val + 1 ∨ a.val.2.val = b.val.2.val + 1 := by omega
  · exact Or.inl (Or.inr ⟨h, hx.symm⟩)
  · exact Or.inr (Or.inr ⟨h, hx⟩)

private theorem sideRoute_of_horizontal_step {n : ℕ} {a b : Vertex n}
    (hx : b.val.1.val = a.val.1.val + 1)
    (hy : a.val.2.val ≤ b.val.2.val + 1) (hy' : b.val.2.val ≤ a.val.2.val + 1) :
    (sideGraph n).Adj a b ∨ ∃ c : Vertex n, (sideGraph n).Adj a c ∧ (sideGraph n).Adj c b := by
  by_cases he : a.val.2.val = b.val.2.val
  · exact Or.inl (adjacent_horizontal hx (Fin.ext he))
  rcases isRetained_mixed_pair hx with hret | hret
  · let c : Vertex n := ⟨(a.val.1, b.val.2), hret⟩
    exact Or.inr ⟨c, adjacent_vertical rfl hy hy' he, adjacent_horizontal hx rfl⟩
  · let c : Vertex n := ⟨(b.val.1, a.val.2), hret⟩
    exact Or.inr ⟨c, adjacent_horizontal hx rfl, adjacent_vertical rfl hy hy' he⟩

/-- The graph in which distinct cells are adjacent when they intersect. -/
@[expose] def contactGraph (n : ℕ) : SimpleGraph (Vertex n) where
  Adj a b := a ≠ b ∧ (gridCell a ∩ gridCell b).Nonempty
  symm := by
    constructor
    intro a b hab
    exact ⟨hab.1.symm, by simpa only [inter_comm] using hab.2⟩
  loopless := by
    constructor
    exact fun _ hab ↦ hab.1 rfl

theorem sideGraph_le_contactGraph (n : ℕ) : sideGraph n ≤ contactGraph n := by
  intro a b hab
  obtain ⟨x, hx, _⟩ := (sideGraph_adj_iff_two_common_points hab.ne).mp hab
  exact ⟨hab.ne, x, hx⟩

/-- Distinct cells whose coordinate indices differ by at most one have
a route of at most two side edges. -/
theorem sideRoute_of_closeIndices {n : ℕ} {a b : Vertex n} (hne : a ≠ b)
    (hbounds : ∀ j, gridIndex a j ≤ gridIndex b j + 1 ∧ gridIndex b j ≤ gridIndex a j + 1) :
    (sideGraph n).Adj a b ∨ ∃ c : Vertex n, (sideGraph n).Adj a c ∧ (sideGraph n).Adj c b := by
  have hx : a.val.1.val ≤ b.val.1.val + 1 ∧ b.val.1.val ≤ a.val.1.val + 1 := hbounds 0
  have hy : a.val.2.val ≤ b.val.2.val + 1 ∧ b.val.2.val ≤ a.val.2.val + 1 := hbounds 1
  by_cases he : a.val.1.val = b.val.1.val
  · have hne : a.val.2.val ≠ b.val.2.val :=
      fun h' ↦ hne (Subtype.ext (Prod.ext (Fin.ext he) (Fin.ext h')))
    exact Or.inl (adjacent_vertical (Fin.ext he) hy.1 hy.2 hne)
  obtain hstep | hstep : b.val.1.val = a.val.1.val + 1 ∨
      a.val.1.val = b.val.1.val + 1 := by omega
  · exact sideRoute_of_horizontal_step hstep hy.1 hy.2
  · rcases sideRoute_of_horizontal_step hstep hy.2 hy.1 with h' | ⟨c, hbc, hca⟩
    · exact Or.inl h'.symm
    · exact Or.inr ⟨c, hca.symm, hbc.symm⟩

/-- Every contact edge can be replaced by at most two side edges. -/
theorem sideRoute_of_contact {n : ℕ} {a b : Vertex n} (hab : (contactGraph n).Adj a b) :
    (sideGraph n).Adj a b ∨ ∃ c : Vertex n, (sideGraph n).Adj a c ∧ (sideGraph n).Adj c b := by
  have h := hab.2
  rw [gridCell_inter_eq_gridSquare_inter hab.1] at h
  exact sideRoute_of_closeIndices hab.1 ((gridSquare_inter_nonempty_iff a b).mp h)

end AttainmentCarpet
