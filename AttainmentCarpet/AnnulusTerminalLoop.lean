module

public import AttainmentCarpet.AnnulusMissingPath
public import AttainmentCarpet.AnnulusLatticeFlux
public import AttainmentCarpet.CellCounting

/-!
# Closing terminal paths through the missing ring blocks

The closure can use every integer position in the missing blocks. Its
interior cannot meet an original vertex, because all coarse prefixes of
a retained fine vertex are retained.
-/

public section

open Set

namespace AttainmentCarpet

theorem not_annulusRank_of_missingQuadrant {k m x y : ℕ}
    (hx₀ : 0 < x) (hx : x < 3 ^ k) (hy₀ : 0 < y) (hy : y < 3 ^ k)
    {start : Fin 4} {i : Fin 68}
    (hmiss : ¬ IsRetained (quadrantGrid x y hx₀ hx hy₀ hy (annulusQuadrant (annulusShift start i))))
    (z : Vertex ((k + 2) + m)) :
    ¬ AnnulusRank (3 ^ m) (9 * (x - 1)) (9 * (y - 1)) start i (gridPosition z) := by
  intro hz
  obtain ⟨⟨b, c⟩, rfl⟩ := (bijective_subcellVertex_prod (k + 2) m).2 z
  obtain ⟨⟨a, d⟩, rfl⟩ := (bijective_subcellVertex_prod k 2).2 b
  apply hmiss
  have hx' := hz.1
  have hy' := hz.2
  change gridIndex (subcellVertex (subcellVertex a d) c) 0 / 3 ^ m =
      9 * (x - 1) + (annulusOffset (annulusShift start i)).1 at hx'
  change gridIndex (subcellVertex (subcellVertex a d) c) 1 / 3 ^ m =
      9 * (y - 1) + (annulusOffset (annulusShift start i)).2 at hy'
  rw [gridIndex_subcellVertex_div] at hx' hy'
  have ex := congrArg (· / 3 ^ 2) hx'
  have ey := congrArg (· / 3 ^ 2) hy'
  rw [gridIndex_subcellVertex_div] at ex ey
  norm_num only [Nat.reducePow] at ex ey
  rw [Nat.mul_add_div (by decide : 0 < 9)] at ex ey
  have h : (a : Grid k) = quadrantGrid x y hx₀ hx hy₀ hy (annulusQuadrant (annulusShift start i)) :=
    Prod.ext (Fin.ext ex) (Fin.ext ey)
  exact h ▸ a.property

theorem exists_enclosingLoop_of_annulus_path {width height m x y : ℕ}
    (hwidth : 3 ^ m * (x + 18) ≤ width) (hheight : 3 ^ m * (y + 18) ≤ height)
    (start : Fin 4) (two : Bool) {a b : Vertex m}
    (ha : (annulusEntry (annulusShift start 0)).Contains a)
    (hb : (annulusExit (annulusShift start
      ⟨partialAnnulusLength two - 1, by have h := partialAnnulusLength_bounds two; omega⟩)).Contains b)
    {l : ℕ} (f : ℕ → ℕ × ℕ) (I : ℕ → Fin 68)
    (hf₀ : f 0 = latticeBlockVertex (annulusBlockPosition x y (annulusShift start 0)) a)
    (hfl : f l = latticeBlockVertex (annulusBlockPosition x y (annulusShift start
      ⟨partialAnnulusLength two - 1, by have h := partialAnnulusLength_bounds two; omega⟩)) b)
    (hI : ∀ i ≤ l, AnnulusRank (3 ^ m) x y start (I i) (f i) ∧ (I i).val < partialAnnulusLength two)
    (hf : ∀ i < l, OffsetNeighbors (f i) (f (i + 1))) :
    ∃ L : LatticeLoop width height,
      L.rayFlux (3 ^ m * (x + 9)) (3 ^ m * (y + 9)) = 1 ∧
      (∀ i ≤ L.length, ∃ j : Fin 68, AnnulusRank (3 ^ m) x y start j (L.vertex i)) ∧
      ∀ i ≤ L.length, (∃ j ≤ l, L.vertex i = f j) ∨ ∃ j : Fin 68,
        partialAnnulusLength two ≤ j.val ∧ AnnulusRank (3 ^ m) x y start j (L.vertex i) := by
  let len := partialAnnulusLength two
  let last : Fin 68 := ⟨len - 1, by have h := partialAnnulusLength_bounds two; omega⟩
  have hlen : len ≤ 67 := by have h := (partialAnnulusLength_bounds two).2; omega
  have hI₀ : I 0 = 0 := (hI 0 (Nat.zero_le _)).1.unique
    (hf₀.symm ▸ latticeBlock_latticeBlockVertex _ _)
  have hIl : I l = last := (hI l le_rfl).1.unique
    (hfl.symm ▸ latticeBlock_latticeBlockVertex _ _)
  obtain ⟨t, g, R, ht, hg₀, hR₀, hRt, hwrap, hg, hmissing, hsteps⟩ :=
    exists_indexed_missingAnnulusPath (x := x) (y := y) start two ha hb
  have hjoin : g 0 = f l := hg₀.trans hfl.symm
  have hrjoin : R 0 = I l := hR₀.trans hIl.symm
  have hwrap' : OffsetNeighbors (g t) (f 0) := hf₀.symm ▸ hwrap
  let N := l + t + 1
  let F (i : ℕ) : ℕ × ℕ := if i ≤ l then f i else if i ≤ l + t then g (i - l) else f 0
  let J (i : ℕ) : Fin 68 := if i ≤ l then I i else if i ≤ l + t then R (i - l) else 0
  have hF (i : ℕ) : AnnulusRank (3 ^ m) x y start (J i) (F i) := by
    by_cases h : i ≤ l
    · simpa only [F, J, ite_eq_left h] using (hI i h).1
    · by_cases h' : i ≤ l + t
      · simpa only [F, J, ite_eq_right h, ite_eq_left h'] using hg (i - l) (by omega)
      · simpa only [F, J, ite_eq_right h, ite_eq_right h', hI₀] using (hI 0 (Nat.zero_le _)).1
  have hFleft (i : ℕ) (hi : i ≤ l) : F i = f i ∧ J i = I i := by
    simp [F, J, hi]
  have hFright (i : ℕ) (hi : l ≤ i) (hi' : i ≤ l + t) : F i = g (i - l) ∧ J i = R (i - l) := by
    rcases lt_or_eq_of_le hi with hlt | rfl
    · simp [F, J, not_le.mpr hlt, hi']
    · simp [F, J, hjoin, hrjoin]
  have hFwrap : F N = F 0 := by
    dsimp only [F, N]
    rw [ite_eq_right (by omega : ¬ l + t + 1 ≤ l), ite_eq_right (by omega : ¬ l + t + 1 ≤ l + t),
      ite_eq_left (Nat.zero_le l)]
  have hdiff (i : ℕ) (hi : i + 1 < N) : OffsetNeighbors (F i) (F (i + 1)) ∧
      (J i).val ≤ (J (i + 1)).val + 1 ∧ (J (i + 1)).val ≤ (J i).val + 1 := by
    by_cases h : i < l
    · rw [(hFleft i h.le).1, (hFleft (i + 1) h).1, (hFleft i h.le).2, (hFleft (i + 1) h).2]
      exact ⟨hf i h, AnnulusRank.neighbor_values_of_lt (grid_width_pos m) (hI i h.le).1
        (hI (i + 1) h).1 (hf i h) ((hI i h.le).2.trans_le hlen) ((hI (i + 1) h).2.trans_le hlen)⟩
    · obtain ⟨h₁, h₂⟩ := hFright i (by omega) (by omega)
      obtain ⟨h₃, h₄⟩ := hFright (i + 1) (by omega) (by omega)
      rw [h₁, h₂, h₃, h₄, show i + 1 - l = (i - l) + 1 by omega]
      exact hsteps (i - l) (by omega)
  have hstep (i : ℕ) (hi : i < N) : OffsetNeighbors (F i) (F (i + 1)) := by
    have hi' : i ≤ l + t := by omega
    rcases lt_or_eq_of_le hi' with h | h
    · exact (hdiff i (by omega)).1
    · have he : i = l + t := by omega
      rw [show i + 1 = N by omega, hFwrap, (hFleft 0 (Nat.zero_le _)).1, he,
        (hFright (l + t) (Nat.le_add_right _ _) le_rfl).1, Nat.add_sub_cancel_left]
      exact hwrap'
  have hbounded (i : ℕ) (_ : i ≤ N) : (F i).1 < width ∧ (F i).2 < height :=
    let hb := (hF i).bounds (grid_width_pos m)
    ⟨hb.1.trans_le hwidth, hb.2.trans_le hheight⟩
  obtain ⟨L, hL, hLV⟩ := exists_latticeLoop_of_indexed_path F hFwrap hbounded hstep
  have hrprev : J (N - 1) = 67 := by
    rw [show N - 1 = l + t by omega, (hFright (l + t) (Nat.le_add_right _ _) le_rfl).2,
      Nat.add_sub_cancel_left, hRt]
  refine ⟨L, L.rayFlux_eq_one_of_shifted_ring (grid_width_pos m) start J
    (by simpa only [hLV, AnnulusRank] using fun i (_ : i ≤ L.length) ↦ hF i) (by rw [hL]; exact Nat.zero_lt_succ (l + t))
    ((hFleft 0 (Nat.zero_le _)).2.trans hI₀) (hL.symm ▸ hrprev)
    (fun i hi ↦ (hdiff i (hL ▸ hi)).2), ?_, ?_⟩
  · intro i _
    exact ⟨J i, hLV.symm ▸ hF i⟩
  · intro i hi
    rw [hLV]
    by_cases h : i ≤ l
    · exact Or.inl ⟨i, h, (hFleft i h).1⟩
    · by_cases h' : i ≤ l + t
      · have hb := hFright i (by omega) h'
        exact Or.inr ⟨R (i - l), hmissing _ (by omega) (by omega), hb.1.symm ▸ hg _ (by omega)⟩
      · exact Or.inl ⟨0, Nat.zero_le _, by simp [F, h, h']⟩

end AttainmentCarpet
