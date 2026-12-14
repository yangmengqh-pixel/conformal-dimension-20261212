module

public import AttainmentCarpet.AnnulusLatticeBlocks

/-!
# Paths through a contiguous missing part of the ring

The path from the terminal exit to the last missing block crosses only
successive seams. The final seam into the source port is kept separate.
-/

public section

open Function Relation

namespace AttainmentCarpet

/-- A fine lattice position in a block of the shifted ring. -/
@[expose] def AnnulusRank (m x y : ℕ) (start : Fin 4) (i : Fin 68) (u : ℕ × ℕ) : Prop :=
  LatticeBlock m (annulusBlockPosition x y (annulusShift start i)) u

theorem AnnulusRank.unique {m x y : ℕ} {start : Fin 4} {i j : Fin 68} {u : ℕ × ℕ}
    (hi : AnnulusRank m x y start i u) (hj : AnnulusRank m x y start j u) : i = j :=
  annulusShift_injective start (annulusBlockPosition_injective x y (LatticeBlock.unique hi hj))

theorem AnnulusRank.neighbors_or_eq {m x y : ℕ} {start : Fin 4} {i j : Fin 68}
    {u v : ℕ × ℕ} (hm : 0 < m)
    (hu : AnnulusRank m x y start i u) (hv : AnnulusRank m x y start j v)
    (h : OffsetNeighbors u v) : i = j ∨ j = annulusNext i ∨ i = annulusNext j := by
  rcases LatticeBlock.neighbors_or_eq hm hu hv h with he | hn
  · exact Or.inl (annulusShift_injective start (annulusBlockPosition_injective x y he))
  · exact Or.inr (shifted_annulusOffset_neighbors_are_consecutive start
      ((annulusBlockPosition_neighbors_iff x y _ _).mp hn))

theorem AnnulusRank.neighbor_values_of_lt {m x y : ℕ} {start : Fin 4} {i j : Fin 68}
    {u v : ℕ × ℕ} (hm : 0 < m)
    (hu : AnnulusRank m x y start i u) (hv : AnnulusRank m x y start j v)
    (huv : OffsetNeighbors u v) (hi : i.val < 67) (hj : j.val < 67) :
    i.val ≤ j.val + 1 ∧ j.val ≤ i.val + 1 := by
  rcases AnnulusRank.neighbors_or_eq hm hu hv huv with rfl | he | he
  · omega
  · rw [annulusNext, finRotate_of_lt hi] at he
    have h := congrArg Fin.val he
    change j.val = i.val + 1 at h
    omega
  · rw [annulusNext, finRotate_of_lt hj] at he
    have h := congrArg Fin.val he
    change i.val = j.val + 1 at h
    omega

theorem AnnulusRank.bounds {m x y : ℕ} {start : Fin 4} {i : Fin 68} {u : ℕ × ℕ}
    (hm : 0 < m) (hu : AnnulusRank m x y start i u) :
    u.1 < m * (x + 18) ∧ u.2 < m * (y + 18) := by
  have hb := (latticeBlock_iff_bounds hm _ _).mp hu
  have ho := annulusOffset_lt (annulusShift start i)
  unfold annulusBlockPosition at hb
  refine ⟨hb.2.1.trans_le ?_, hb.2.2.2.trans_le ?_⟩
  all_goals rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left m (by dsimp; omega)

/-- A chain step within one block, or between two consecutive blocks in a fixed interval. -/
@[expose] def AnnulusIntervalStep (m x y : ℕ) (start : Fin 4) (l r : ℕ) (u v : ℕ × ℕ) : Prop :=
  OffsetNeighbors u v ∧
    ∃ i j : Fin 68, AnnulusRank m x y start i u ∧ AnnulusRank m x y start j v ∧
      l ≤ i.val ∧ i.val ≤ r ∧ l ≤ j.val ∧ j.val ≤ r ∧ j.val ≤ i.val + 1 ∧ i.val ≤ j.val + 1

theorem AnnulusRank.path_on_interval {m x y : ℕ} {start : Fin 4} (hm : 0 < m)
    {l r : Fin 68} (hlr : l ≤ r) {u v : ℕ × ℕ}
    (hu : AnnulusRank m x y start l u) (hv : AnnulusRank m x y start r v) :
    ReflTransGen (AnnulusIntervalStep m x y start l r) u v := by
  let R := AnnulusIntervalStep m x y start l r
  have hsames (i : Fin 68) (hli : l ≤ i) (hir : i ≤ r) {a b : ℕ × ℕ}
      (ha : AnnulusRank m x y start i a) (hb : AnnulusRank m x y start i b) :
      ReflTransGen R a b := by
    refine ReflTransGen.mono ?_ _ _ (latticeBlock_latticeConnected hm ha hb)
    exact fun _ _ h ↦ ⟨h.1, i, i, h.2.1, h.2.2, hli, hir, hli, hir, by omega, by omega⟩
  have hgo (k : ℕ) (hlk : l.val ≤ k) :
      ∀ (hkr : k ≤ r.val) (z : ℕ × ℕ),
      AnnulusRank m x y start ⟨k, hkr.trans_lt r.isLt⟩ z → ReflTransGen R u z := by
    induction k, hlk using Nat.le_induction with
    | base =>
      intro _ z hz
      exact hsames l le_rfl hlr hu hz
    | succ k hkl ih =>
      intro hkr z hz
      have hk : k ≤ r.val := by omega
      let i : Fin 68 := ⟨k, hk.trans_lt r.isLt⟩
      let j : Fin 68 := ⟨k + 1, hkr.trans_lt r.isLt⟩
      have hnext : annulusNext i = j := by
        have hlt : i.val < 67 := by have hj := j.isLt; dsimp [i, j] at *; omega
        rw [annulusNext, finRotate_of_lt hlt]
      have hneighbor : OffsetNeighbors (annulusBlockPosition x y (annulusShift start i))
          (annulusBlockPosition x y (annulusShift start j)) := by
        rw [← hnext, annulusShift_succ]
        exact annulusBlockPosition_step x y _
      obtain ⟨a, b, ha, hb, hab⟩ := exists_neighbors_in_latticeBlocks hm hneighbor
      have hstep : R a b := ⟨hab, i, j, ha, hb, hkl, hk, by dsimp [j]; omega, hkr,
        le_rfl, by dsimp [i, j]; omega⟩
      exact ((ih hk a ha).tail hstep).trans (hsames j (by change l.val ≤ k + 1; omega) hkr hb hz)
  exact hgo r hlr le_rfl v hv

theorem annulusNext_partial_last (two : Bool) :
    annulusNext (⟨partialAnnulusLength two - 1, by have h := partialAnnulusLength_bounds two; omega⟩ :
      Fin 68) = ⟨partialAnnulusLength two, (partialAnnulusLength_bounds two).2⟩ := by
  cases two <;> decide

theorem annulusNext_last : annulusNext (67 : Fin 68) = 0 := by
  decide

theorem exists_indexed_missingAnnulusPath {m x y : ℕ} (start : Fin 4) (two : Bool)
    {a b : Vertex m}
    (ha : (annulusEntry (annulusShift start 0)).Contains a)
    (hb : (annulusExit (annulusShift start
      ⟨partialAnnulusLength two - 1, by have h := partialAnnulusLength_bounds two; omega⟩)).Contains b) :
    let l := partialAnnulusLength two
    let j : Fin 68 := ⟨l - 1, by have h := partialAnnulusLength_bounds two; omega⟩
    let A := latticeBlockVertex (annulusBlockPosition x y (annulusShift start 0)) a
    let B := latticeBlockVertex (annulusBlockPosition x y (annulusShift start j)) b
    ∃ (t : ℕ) (f : ℕ → ℕ × ℕ) (R : ℕ → Fin 68),
      0 < t ∧ f 0 = B ∧ R 0 = j ∧ R t = 67 ∧ OffsetNeighbors (f t) A ∧
      (∀ i ≤ t, AnnulusRank (3 ^ m) x y start (R i) (f i)) ∧
      (∀ i, 0 < i → i ≤ t → l ≤ (R i).val) ∧
      ∀ i < t, OffsetNeighbors (f i) (f (i + 1)) ∧
        (R i).val ≤ (R (i + 1)).val + 1 ∧ (R (i + 1)).val ≤ (R i).val + 1 := by
  classical
  let l := partialAnnulusLength two
  let j : Fin 68 := ⟨l - 1, by have h := partialAnnulusLength_bounds two; omega⟩
  let k : Fin 68 := ⟨l, (partialAnnulusLength_bounds two).2⟩
  let A := latticeBlockVertex (annulusBlockPosition x y (annulusShift start 0)) a
  let B := latticeBlockVertex (annulusBlockPosition x y (annulusShift start j)) b
  have hret := partialAnnulusLength_bounds two
  have hs : annulusNext (annulusShift start j) = annulusShift start k := by
    rw [← annulusShift_succ, annulusNext_partial_last]
  obtain ⟨u, hu, hBu⟩ := exists_lattice_neighbor_at_annulusExit x y (annulusShift start j) hb
  rw [hs] at hu
  have hlast : annulusNext (annulusShift start 67) = annulusShift start 0 := by
    rw [← annulusShift_succ, annulusNext_last]
  have ha' : (annulusEntry (annulusNext (annulusShift start 67))).Contains a := by
    rwa [hlast]
  obtain ⟨v, hv, hvA⟩ := exists_lattice_neighbor_at_annulusEntry x y (annulusShift start 67) ha'
  rw [hlast] at hvA
  have hkr : k ≤ (67 : Fin 68) := by change l ≤ 67; omega
  obtain ⟨t, f, hf₀, hft, hf⟩ := exists_indexed_lattice_path
    (fun _ _ h ↦ h.1) (AnnulusRank.path_on_interval (grid_width_pos m) hkr hu hv)
  have he (i : ℕ) (hi : i ≤ t) :
      ∃ s : Fin 68, AnnulusRank (3 ^ m) x y start s (f i) ∧ l ≤ s.val := by
    rcases lt_or_eq_of_le hi with hlt | rfl
    · obtain ⟨_, s, r, h, _, hL, _, _, _, _, _⟩ := hf i hlt
      exact ⟨s, h, hL⟩
    · rw [hft]
      exact ⟨67, hv, hkr⟩
  let r (i : ℕ) : Fin 68 := if h : i ≤ t then (he i h).choose else 0
  have hr (i : ℕ) (hi : i ≤ t) :
      AnnulusRank (3 ^ m) x y start (r i) (f i) ∧ l ≤ (r i).val := by
    simpa only [r, dite_eq_left hi] using (he i hi).choose_spec
  let g : ℕ → ℕ × ℕ
    | 0 => B
    | i + 1 => f i
  let R : ℕ → Fin 68
    | 0 => j
    | i + 1 => r i
  have hr₀ : r 0 = k := (hf₀.symm ▸ hu : AnnulusRank (3 ^ m) x y start k (f 0)) |>.unique (hr 0 (Nat.zero_le _)).1 |>.symm
  have hrt : r t = 67 := (hr t le_rfl).1.unique (hft.symm ▸ hv)
  refine ⟨t + 1, g, R, Nat.zero_lt_succ _, rfl, rfl, hrt, by change OffsetNeighbors (f t) A; rwa [hft], ?_, ?_, ?_⟩
  · intro i hi
    cases i with
    | zero => exact latticeBlock_latticeBlockVertex _ _
    | succ i => exact (hr i (Nat.le_of_succ_le_succ hi)).1
  · intro i hpos hi
    cases i with
    | zero => omega
    | succ i => exact (hr i (Nat.le_of_succ_le_succ hi)).2
  · intro i hi
    cases i with
    | zero =>
      change OffsetNeighbors B (f 0) ∧ j.val ≤ (r 0).val + 1 ∧ (r 0).val ≤ j.val + 1
      rw [hf₀, hr₀]
      exact ⟨hBu, by change l - 1 ≤ l + 1; omega, by change l ≤ l - 1 + 1; omega⟩
    | succ i =>
      have hi' : i < t := Nat.lt_of_succ_lt_succ hi
      obtain ⟨hab, s, q, hs, hq, _, _, _, _, hqs, hsq⟩ := hf i hi'
      have h₀ := (hr i hi'.le).1.unique hs
      have h₁ := (hr (i + 1) hi').1.unique hq
      change OffsetNeighbors (f i) (f (i + 1)) ∧
        (r i).val ≤ (r (i + 1)).val + 1 ∧ (r (i + 1)).val ≤ (r i).val + 1
      rw [h₀, h₁]
      exact ⟨hab, hsq, hqs⟩

end AttainmentCarpet
