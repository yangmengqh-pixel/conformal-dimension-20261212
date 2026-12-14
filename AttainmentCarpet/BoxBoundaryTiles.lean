module

public import AttainmentCarpet.IncidentVertexWalk
public import AttainmentCarpet.TileCounting

/-!
# The boundary of the capacity box lies in outer-row tiles

The bottom and top rows span the voltage interval. Along an electrode,
the incident corner walk spans a wedge jump and gives a tile through
the requested stream height.
-/

public section

open Set Relation

namespace AttainmentCarpet

/-- A retained vertex in an outer row or column of the whole graph. -/
@[expose] def OnWholeGridBoundary {n : ℕ} (a : Vertex n) : Prop :=
  a.val.1.val = 0 ∨ a.val.1.val + 1 = 3 ^ n ∨ a.val.2.val = 0 ∨ a.val.2.val + 1 = 3 ^ n

private theorem exists_adjacent_pair_straddling_level (f : ℕ → ℝ) (N : ℕ) {x : ℝ}
    (h₀ : f 0 < x) (hN : x ≤ f N) : ∃ i < N, f i < x ∧ x ≤ f (i+1) := by
  have he : ∃ i, x ≤ f i := ⟨N,hN⟩
  have hk : Nat.find he ≠ 0 := by
    intro heq
    have hh := Nat.find_spec he
    rw [heq] at hh
    exact h₀.not_ge hh
  obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hiN := Nat.find_le hN (h := he)
  have hlo : f i < x := lt_of_not_ge (Nat.find_min he (by omega))
  have hhi := Nat.find_spec he
  rw [hi] at hhi
  exact ⟨i,by omega,hlo,hhi⟩

private theorem exists_horizontal_row_tile {n : ℕ} (hn : 0 < n) {p : ℝ}
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (top : Bool) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    ∃ e ∈ edges n, OnWholeGridBoundary e.1 ∧
      (u,if top then S 0 (3^n) else S 0 0) ∈ edgeTile h hS.faceValues e := by
  let L := 3 ^ n
  have hL : 0 < L := grid_width_pos n
  have hL₁ : 1 < L := one_lt_pow₀ (by decide : 1 < (3 : ℕ)) hn.ne'
  let a (i : ℕ) : Vertex n :=
    SquareSide.portVertex n (if top then .top else .bottom) ⟨i % L,Nat.mod_lt _ hL⟩
  have ha (i : ℕ) (hi : i < L) :
      (a i).val.1.val = i ∧ (a i).val.2.val = (if top then L-1 else 0) := by
    cases top
    · exact ⟨Nat.mod_eq_of_lt hi,rfl⟩
    · refine ⟨Nat.mod_eq_of_lt hi,?_⟩
      change ((0 : Fin (3^n)).rev).val = L-1
      rw [Fin.val_rev]
      rfl
  let f (i : ℕ) := h (a i)
  have hf₀ : f 0 = 0 := hh.1 _ (ha _ hL).1
  have hf₁ : f (L-1) = 1 := hh.2 _ (by have hi := (ha (L-1) (by omega)).1; omega)
  have he : ∃ i, i+1 < L ∧ u ∈ uIcc (f i) (f (i+1)) := by
    by_cases h : u = 0
    · refine ⟨0,hL₁,?_⟩
      rw [h,← hf₀]
      exact left_mem_uIcc
    have hall : f 0 < u ∧ u ≤ f (L-1) := by rw [hf₀,hf₁]; exact ⟨lt_of_le_of_ne hu.1 (Ne.symm h),hu.2⟩
    obtain ⟨i,hi,hlo,hhi⟩ := exists_adjacent_pair_straddling_level f (L-1) hall.1 hall.2
    exact ⟨i,by omega,Icc_subset_uIcc ⟨hlo.le,hhi⟩⟩
  obtain ⟨i,hi,hui⟩ := he
  let e := (a i,a (i+1))
  have h₀ := ha i (by omega)
  have h₁ := ha (i+1) hi
  have he' : e ∈ edges n := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Or.inl ⟨h₁.1.trans (congrArg (·+1) h₀.1).symm,Fin.ext (h₁.2.trans h₀.2.symm)⟩⟩
  refine ⟨e,he',?_,hui,?_⟩
  · rcases top with _ | _
    · exact Or.inr (Or.inr (Or.inl h₀.2))
    · right
      right
      right
      change (a i).val.2.val+1 = L
      have hh := h₀.2
      change (a i).val.2.val = L-1 at hh
      omega
  · rcases top with _ | _
    · have hEq : S 0 0 = hS.faceValues (rightFace e) := by
        change S 0 0 = S (a i).val.1.val.succ (a (i+1)).val.2.val
        rw [show (a (i+1)).val.2.val = 0 from h₁.2]
        exact (hS.bottom _ (a i).val.1.isLt).symm
      change S 0 0 ∈ uIcc _ _
      rw [hEq]
      exact left_mem_uIcc
    · have hEq : S 0 L = hS.faceValues (leftFace e) := by
        change S 0 L = S (a (i+1)).val.1.val ((a i).val.2.val+1)
        have hh : (a i).val.2.val+1 = L := by
          have h := h₀.2
          change (a i).val.2.val = L-1 at h
          omega
        rw [hh]
        exact (hS.top _ (a (i+1)).val.1.isLt.le).symm
      change S 0 L ∈ uIcc _ _
      rw [hEq]
      exact right_mem_uIcc

private theorem exists_crossing_step_of_reflTransGen {R : ℝ → ℝ → Prop} {a b s : ℝ}
    (h : ReflTransGen R a b) (ha : a < s) (hb : s ≤ b) :
    ∃ x y, R x y ∧ x < s ∧ s ≤ y := by
  induction h with
  | refl => exact False.elim (ha.not_ge hb)
  | @tail x y _ hxy ih =>
    by_cases hs : s ≤ x
    · exact ih hs
    · exact ⟨x,y,hxy,lt_of_not_ge hs,hb⟩

private theorem exists_electrode_tile {n : ℕ} (hn : 0 < n) {p : ℝ}
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (right : Bool) {s : ℝ} (hs : s ∈ Icc (S 0 0) (S 0 (3^n))) :
    ∃ e ∈ edges n, (OnWholeGridBoundary e.1 ∨ OnWholeGridBoundary e.2) ∧
      ((if right then (1 : ℝ) else 0),s) ∈ edgeTile h hS.faceValues e := by
  by_cases hs₀ : s = S 0 0
  · have hu : (if right then (1 : ℝ) else 0) ∈ Icc 0 1 := by cases right <;> simp
    obtain ⟨e,he,heB,hz⟩ := exists_horizontal_row_tile hn hh hS false hu
    exact ⟨e,he,Or.inl heB,hs₀.symm ▸ hz⟩
  let L := 3 ^ n
  let k := if right then L else 0
  have hL : 0 < L := grid_width_pos n
  have hk : k ≤ L := by cases right <;> simp [k]
  have hlow : S k 0 < s := by rw [hS.bottom _ hk]; exact lt_of_le_of_ne hs.1 (Ne.symm hs₀)
  have hhi : s ≤ S k L := by rw [hS.top _ hk]; exact hs.2
  obtain ⟨j,hj,hjl,hjr⟩ := exists_adjacent_pair_straddling_level (S k) L hlow hhi
  let a := SquareSide.portVertex n (if right then .right else .left) ⟨j,hj⟩
  have ha (h : right = true) : a.val.1.val + 1 = L := by
    subst right
    change (0 : Fin L).rev.val+1 = L
    rw [Fin.val_rev]
    change L - (0+1)+1 = L
    omega
  have hb (h : right = false) : a.val.1.val = 0 := by subst right; rfl
  have hay : a.val.2.val = j := by cases right <;> rfl
  have haB : OnWholeGridBoundary a := by
    cases h : right
    · exact Or.inl (hb h)
    · exact Or.inr (Or.inl (ha h))
  have hav : h a = if right then 1 else 0 := by
    cases h : right
    · exact hh.1 a (hb h)
    · exact hh.2 a (ha h)
  let d : ℕ := if right then 1 else 0
  have hd : d ≤ 1 := by cases right <;> decide
  have hx : a.val.1.val+d = k := by
    cases h : right
    · simp [d,k,h,hb h]
    · simpa only [d,k,h,ite_true] using ha h
  have hw := incidentVertexStreamSteps hn hS a hd (by decide : 0 ≤ 1) hd (by decide : 1 ≤ 1)
  rw [hx,hay,add_zero] at hw
  obtain ⟨v,w,hev,hvs,hsw⟩ := exists_crossing_step_of_reflTransGen hw hjl hjr
  obtain ⟨e,he,hm,hInterval⟩ := hev
  refine ⟨e,he,?_,?_,?_⟩
  · rcases mem_insert_iff.mp hm with heq | hm
    · exact Or.inl (heq ▸ haB)
    · exact Or.inr ((mem_singleton_iff.mp hm) ▸ haB)
  · rw [← hav]
    rcases mem_insert_iff.mp hm with heq | hm
    · rw [heq]
      exact left_mem_uIcc
    · rw [mem_singleton_iff.mp hm]
      exact right_mem_uIcc
  · change s ∈ uIcc (S (rightCorner e).val.1 (rightCorner e).val.2) (S (leftCorner e).val.1 (leftCorner e).val.2)
    rw [hInterval]
    exact Icc_subset_uIcc ⟨hvs.le,hsw⟩

theorem exists_whole_boundary_tile_at_box_boundary {n : ℕ} (hn : 0 < n) {p : ℝ}
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    {z : ℝ × ℝ} (hz : z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (S 0 0) (S 0 (3^n)))
    (hB : z.1 = 0 ∨ z.1 = 1 ∨ z.2 = S 0 0 ∨ z.2 = S 0 (3^n)) :
    ∃ e ∈ edges n, (OnWholeGridBoundary e.1 ∨ OnWholeGridBoundary e.2) ∧
      z ∈ edgeTile h hS.faceValues e := by
  obtain ⟨u,v⟩ := z
  change u = 0 ∨ u = 1 ∨ v = S 0 0 ∨ v = S 0 (3^n) at hB
  rcases hB with hB | hB | hB | hB
  · subst u
    exact exists_electrode_tile hn hh hS false hz.2
  · subst u
    exact exists_electrode_tile hn hh hS true hz.2
  · subst v
    obtain ⟨e,he,heB,hez⟩ := exists_horizontal_row_tile hn hh hS false hz.1
    exact ⟨e,he,Or.inl heB,hez⟩
  · subst v
    obtain ⟨e,he,heB,hez⟩ := exists_horizontal_row_tile hn hh hS true hz.1
    exact ⟨e,he,Or.inl heB,hez⟩

end AttainmentCarpet
