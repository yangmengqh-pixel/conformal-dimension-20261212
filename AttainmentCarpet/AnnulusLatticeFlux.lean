module

public import AttainmentCarpet.AnnulusLatticeBlocks
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum

/-!
# Flux in the enclosing ring from its shifted block indices

A lattice dart crosses the lower ray precisely when it goes between the
two bottom blocks incident to that ray. A loop with one forward wrap
has net flux one, even if it backtracks inside either chain.
-/

public section

open scoped BigOperators

namespace AttainmentCarpet

/-- Two consecutive blocks in the bottom row straddle the central vertical ray. -/
@[expose] def LatticeDart.rayContribution (d : LatticeDart) (i j : ℕ) : ℝ :=
  ∑ l ∈ Finset.range j, d.horizontal i l

private theorem LatticeDart.rayContribution_east (a b i j : ℕ) :
    (LatticeDart.east a b).rayContribution i j = if i = a + 1 ∧ b < j then 1 else 0 := by
  by_cases h : i = a + 1
  · simp [LatticeDart.rayContribution, LatticeDart.horizontal, h, ← Finset.mem_range]
  · simp [LatticeDart.rayContribution, LatticeDart.horizontal, h]

private theorem LatticeDart.rayContribution_west (a b i j : ℕ) :
    (LatticeDart.west a b).rayContribution i j = if i = a + 1 ∧ b < j then -1 else 0 := by
  by_cases h : i = a + 1
  · simp [LatticeDart.rayContribution, LatticeDart.horizontal, h, ← Finset.mem_range]
  · simp [LatticeDart.rayContribution, LatticeDart.horizontal, h]

private theorem bottomRay_east_indices : ∀ i j : Fin 68,
    (annulusOffset i).1 + 1 = 9 → (annulusOffset j).1 = 9 →
    (annulusOffset i).2 = (annulusOffset j).2 → (annulusOffset i).2 < 9 →
    i = 8 ∧ j = 9 := by
  decide

private theorem east_dart_crosses_bottomRay_iff {m x y a b : ℕ} (hm : 0 < m)
    {i j : Fin 68} (ha : LatticeBlock m (annulusBlockPosition x y i) (a,b))
    (hb : LatticeBlock m (annulusBlockPosition x y j) (a + 1,b)) :
    m * (x + 9) = a + 1 ∧ b < m * (y + 9) ↔ i = 8 ∧ j = 9 := by
  constructor
  · rintro ⟨hx, hy⟩
    have e₁ : a / m = x + 8 := by
      have h : a = m * (x + 8) + (m - 1) := by
        have hmul : m * (x + 9) = m * (x + 8) + m := Nat.mul_succ _ _
        omega
      rw [h, Nat.mul_add_div hm, Nat.div_eq_of_lt (by omega : m - 1 < m), add_zero]
    have e₂ : (a + 1) / m = x + 9 := by
      rw [← hx, Nat.mul_div_cancel_left _ hm]
    have hx₁ : (annulusOffset i).1 + 1 = 9 := by
      have h := ha.1
      change a / m = x + (annulusOffset i).1 at h
      omega
    have hx₂ : (annulusOffset j).1 = 9 := by
      have h := hb.1
      change (a + 1) / m = x + (annulusOffset j).1 at h
      omega
    have hy₁ : (annulusOffset i).2 = (annulusOffset j).2 :=
      Nat.add_left_cancel (ha.2.symm.trans hb.2)
    have hlt : b / m < y + 9 := by
      exact (Nat.div_lt_iff_lt_mul hm).mpr (by rwa [Nat.mul_comm])
    have hy₂ : (annulusOffset i).2 < 9 := by
      have h := ha.2
      change b / m = y + (annulusOffset i).2 at h
      omega
    exact bottomRay_east_indices i j hx₁ hx₂ hy₁ hy₂
  · rintro ⟨rfl, rfl⟩
    have h₁ := (latticeBlock_iff_bounds hm _ _).mp ha
    have h₂ := (latticeBlock_iff_bounds hm _ _).mp hb
    change m * (x + 8) ≤ a ∧ a < m * (x + 8) + m ∧ m * y ≤ b ∧ b < m * y + m at h₁
    change m * (x + 9) ≤ a + 1 ∧ _ at h₂
    have hmul : m * (x + 9) = m * (x + 8) + m := Nat.mul_succ _ _
    have hyn : m * y + m ≤ m * (y + 9) := by
      rw [← Nat.mul_succ]
      exact Nat.mul_le_mul_left m (by omega)
    exact ⟨by omega, h₁.2.2.2.trans_le hyn⟩

private theorem bottomRay_pairs_ne_same_x {x y : ℕ} {i j : Fin 68}
    (h : (annulusBlockPosition x y i).1 = (annulusBlockPosition x y j).1) :
    ¬ (i = 8 ∧ j = 9) ∧ ¬ (j = 8 ∧ i = 9) := by
  constructor
  · rintro ⟨rfl, rfl⟩
    change x + 8 = x + 9 at h
    omega
  · rintro ⟨rfl, rfl⟩
    change x + 9 = x + 8 at h
    omega

/-- The ray intersection of an oriented dart is determined by its ring blocks. -/
theorem ringDart_rayContribution {m x y : ℕ} (hm : 0 < m) (d : LatticeDart)
    {i j : Fin 68} (h₁ : LatticeBlock m (annulusBlockPosition x y i) d.tail)
    (h₂ : LatticeBlock m (annulusBlockPosition x y j) d.head) :
    d.rayContribution (m * (x + 9)) (m * (y + 9)) =
      (if i = 8 ∧ j = 9 then 1 else 0) - (if j = 8 ∧ i = 9 then 1 else 0) := by
  cases d with
  | east a b =>
    have h : ¬ (j = 8 ∧ i = 9) := by
      rintro ⟨rfl, rfl⟩
      have h₁ := (latticeBlock_iff_bounds hm _ _).mp h₁
      have h₂ := (latticeBlock_iff_bounds hm _ _).mp h₂
      change m * (x + 9) ≤ a ∧ _ at h₁
      change m * (x + 8) ≤ a + 1 ∧ a + 1 < m * (x + 8) + m ∧ _ at h₂
      have hmul : m * (x + 9) = m * (x + 8) + m := Nat.mul_succ _ _
      omega
    simp only [LatticeDart.rayContribution_east, east_dart_crosses_bottomRay_iff hm h₁ h₂,
      ite_eq_right h, sub_zero]
  | west a b =>
    have h : ¬ (i = 8 ∧ j = 9) := by
      rintro ⟨rfl, rfl⟩
      have h₁ := (latticeBlock_iff_bounds hm _ _).mp h₁
      have h₂ := (latticeBlock_iff_bounds hm _ _).mp h₂
      change m * (x + 8) ≤ a + 1 ∧ a + 1 < m * (x + 8) + m ∧ _ at h₁
      change m * (x + 9) ≤ a ∧ _ at h₂
      have hmul : m * (x + 9) = m * (x + 8) + m := Nat.mul_succ _ _
      omega
    simp only [LatticeDart.rayContribution_west, east_dart_crosses_bottomRay_iff hm h₂ h₁, ite_eq_right h]
    split_ifs <;> norm_num
  | north a b =>
    have h := bottomRay_pairs_ne_same_x (h₁.1.symm.trans h₂.1)
    simp [LatticeDart.rayContribution, LatticeDart.horizontal, h.1, h.2]
  | south a b =>
    have h := bottomRay_pairs_ne_same_x (h₁.1.symm.trans h₂.1)
    simp [LatticeDart.rayContribution, LatticeDart.horizontal, h.1, h.2]

private def rayPotential (start : Fin 4) (i : Fin 68) : ℕ :=
  if (76 - (9 + 17 * start.val)) % 68 < i.val then 1 else 0

private theorem rayPotential_step_int : ∀ (start : Fin 4) (i : Fin 68),
    let j := annulusNext i
    ((if annulusShift start i = 8 ∧ annulusShift start j = 9 then 1 else 0) : ℤ) -
      (if annulusShift start j = 8 ∧ annulusShift start i = 9 then 1 else 0) =
      (rayPotential start j : ℤ) - (rayPotential start i : ℤ) + (if i.val = 67 then 1 else 0) := by
  decide

private theorem rayPotential_step (start : Fin 4) (i : Fin 68) :
    let j := annulusNext i
    ((if annulusShift start i = 8 ∧ annulusShift start j = 9 then 1 else 0) : ℝ) -
      (if annulusShift start j = 8 ∧ annulusShift start i = 9 then 1 else 0) =
      (rayPotential start j : ℝ) - (rayPotential start i : ℝ) + (if i.val = 67 then 1 else 0) := by
  dsimp only
  exact_mod_cast rayPotential_step_int start i

theorem LatticeLoop.rayFlux_eq_one_of_shifted_ring {width height m x y : ℕ}
    (L : LatticeLoop width height) (hm : 0 < m) (start : Fin 4) (rank : ℕ → Fin 68)
    (hR : ∀ i ≤ L.length, LatticeBlock m
      (annulusBlockPosition x y (annulusShift start (rank i))) (L.vertex i))
    (hl : 0 < L.length)
    (h₀ : rank 0 = 0) (hprev : rank (L.length - 1) = 67)
    (hstep : ∀ i, i + 1 < L.length →
      (rank i).val ≤ (rank (i + 1)).val + 1 ∧ (rank (i + 1)).val ≤ (rank i).val + 1) :
    L.rayFlux (m * (x + 9)) (m * (y + 9)) = 1 := by
  have hend : rank L.length = rank 0 := by
    apply annulusShift_injective start
    apply annulusBlockPosition_injective x y
    exact (hR _ le_rfl).unique (L.close.symm ▸ hR 0 (Nat.zero_le _))
  let F (i : ℕ) : ℝ := rayPotential start (rank i)
  have hc (d : Fin L.length) :
      (L.dart d).rayContribution (m * (x + 9)) (m * (y + 9)) =
        F (d.val + 1) - F d + (if d.val + 1 = L.length then 1 else 0) := by
    have ha := hR d d.isLt.le
    have hb := hR (d.val + 1) d.isLt
    rw [← L.tail_dart d] at ha
    rw [← L.head_dart d] at hb
    rw [ringDart_rayContribution hm _ ha hb]
    have hdl := d.isLt
    by_cases hlast : d.val + 1 = L.length
    · have hdl' : d.val = L.length - 1 := by omega
      rw [show rank d.val = 67 from hdl' ▸ hprev, hlast, hend, h₀]
      have hnext : annulusNext (67 : Fin 68) = 0 := by decide
      have hval : (67 : Fin 68).val = 67 := rfl
      simpa only [F, hlast, ite_true, hdl', hprev, hend, h₀, hnext, hval] using
        rayPotential_step start 67
    · rw [ite_eq_right hlast, add_zero]
      have h := hstep d (by omega)
      have hd := (rank d).isLt
      have hs := (rank (d.val + 1)).isLt
      have cases : rank (d.val + 1) = rank d ∨ (rank (d.val + 1)).val = (rank d).val + 1 ∨
          (rank d).val = (rank (d.val + 1)).val + 1 := by
        by_cases he : (rank (d.val + 1)).val = (rank d).val
        · exact Or.inl (Fin.ext he)
        · exact Or.inr (by omega)
      rcases cases with he | he | he
      · simp [F, he]
      · have hn : annulusNext (rank d) = rank (d.val + 1) := by
          rw [annulusNext, finRotate_of_lt (by omega : (rank d).val < 67)]
          exact Fin.ext he.symm
        have hne : (rank d).val ≠ 67 := by omega
        simpa only [hn, hne, ite_false, add_zero, F] using rayPotential_step start (rank d)
      · have hn : annulusNext (rank (d.val + 1)) = rank d := by
          rw [annulusNext, finRotate_of_lt (by omega : (rank (d.val + 1)).val < 67)]
          exact Fin.ext he.symm
        have hne : (rank (d.val + 1)).val ≠ 67 := by omega
        have h' := rayPotential_step start (rank (d.val + 1))
        dsimp only at h'
        rw [hn, ite_eq_right hne, add_zero] at h'
        dsimp only [F]
        linarith
  unfold LatticeLoop.rayFlux LatticeLoop.horizontal
  rw [Finset.sum_comm]
  change (∑ d : Fin L.length, (L.dart d).rayContribution _ _) = 1
  simp_rw [hc]
  rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (fun i ↦ F (i + 1) - F i),
    Finset.sum_range_sub, show F L.length = F 0 from congrArg (fun r : Fin 68 ↦ (rayPotential start r : ℝ)) hend,
    sub_self, zero_add]
  let last : Fin L.length := ⟨L.length - 1, by omega⟩
  rw [Finset.sum_eq_single_of_mem last (Finset.mem_univ _)]
  · have hl' : last.val + 1 = L.length := by dsimp [last]; omega
    rw [ite_eq_left hl']
  · intro j _ hj
    apply ite_eq_right
    intro he
    apply hj
    apply Fin.ext
    dsimp [last]
    omega

end AttainmentCarpet
