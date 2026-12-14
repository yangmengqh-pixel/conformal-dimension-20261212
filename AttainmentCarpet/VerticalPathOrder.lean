module

public import AttainmentCarpet.MarkedVerticalTiles
import Mathlib.Order.Interval.Set.Monotone

/-!
# Ordering a vertical slice by its face labels

The original edge labels are injective. Between any two slice heights,
the contiguous subpath uses only edges marked by the closed segment.
-/

public section

open Set SimpleGraph Function

namespace AttainmentCarpet

theorem exists_vertical_path_order {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc 0 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 < S 0 (3^n))
    (hleft : MonotoneOn (S 0) (Iic (3^n))) (hright : MonotoneOn (S (3^n)) (Iic (3^n)))
    {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) (hreg : ∀ a, t ≠ h a) :
    ∃ (N : ℕ) (f : ℕ → GridFace n) (e : Fin N ↪ ↥(edges n)),
      hS.faceValues (f 0) = S 0 0 ∧ hS.faceValues (f N) = S 0 (3^n) ∧
      ∀ i : Fin N,
        hS.faceValues (f i.val) < hS.faceValues (f (i.val+1)) ∧
        ({leftFace (e i).val,rightFace (e i).val} : Set (GridFace n)) = {f i.val,f (i.val+1)} ∧
        t ∈ Ioo (min (h (e i).val.1) (h (e i).val.2)) (max (h (e i).val.1) (h (e i).val.2)) ∧
        ∀ s : ℝ, (t,s) ∈ edgeTile h hS.faceValues (e i).val ↔
          s ∈ Icc (hS.faceValues (f i.val)) (hS.faceValues (f (i.val+1))) := by
  obtain ⟨l,r,hl,hr,w,hw,hf⟩ := exists_vertical_slice_path hn hp hh hrange hS hheight hleft hright ht
  let d (i : Fin w.length) := w.darts[i.val]'(by rw [w.length_darts]; exact i.isLt)
  have hd (i : Fin w.length) : d i ∈ w.darts := List.getElem_mem _
  have hfst (i : Fin w.length) : (d i).fst = w.getVert i.val := by
    rw [Walk.getVert_eq_support_getElem _ i.isLt.le]
    simp [d,Walk.fst_darts_getElem]
  have hsnd (i : Fin w.length) : (d i).snd = w.getVert (i.val+1) := by
    rw [Walk.getVert_eq_support_getElem _ i.isLt]
    simp [d,Walk.snd_darts_getElem]
  have hfollow (i : Fin w.length) :=
    (hf (d i).fst (d i).snd).mpr ⟨d i,hd i,rfl,rfl⟩
  let a (i : Fin w.length) := verticalDartEdge h t (d i)
  have ha (i : Fin w.length) := verticalDartEdge_properties hS (hfollow i)
  let e (i : Fin w.length) : ↥(edges n) := ⟨a i,(ha i).1⟩
  have hei : Injective e := by
    intro i j he
    apply Fin.ext
    apply hw.getVert_injOn i.isLt.le j.isLt.le
    have hi := congrArg Prod.fst (ha i).2.2.1
    have hj := congrArg Prod.fst (ha j).2.2.1
    change (voltageSliceEnds h t (e i).val).1 = (d i).fst at hi
    change (voltageSliceEnds h t (e j).val).1 = (d j).fst at hj
    rw [hfst] at hi hj
    rw [← hi,← hj,he]
  refine ⟨w.length,w.getVert,⟨e,hei⟩,?_,?_,?_⟩
  · simpa only [Walk.getVert_zero] using bottom_gridFace_value hS hl
  · simpa only [Walk.getVert_length] using top_gridFace_value hS hr
  · intro i
    have hinc := follows_voltageSliceCurrent_stream_increasing hS (hfollow i)
    rw [hfst,hsnd] at hinc
    have hlev : levelStep t (h (a i).2) - levelStep t (h (a i).1) ≠ 0 := (ha i).2.1
    have hI := (levelStep_sub_ne_zero_iff t (h (a i).1) (h (a i).2)).mp hlev
    have hmin : t ≠ min (h (a i).1) (h (a i).2) := by
      rw [min_def]
      split_ifs
      · exact hreg _
      · exact hreg _
    have htI : t ∈ Ioo (min (h (a i).1) (h (a i).2)) (max (h (a i).1) (h (a i).2)) :=
      ⟨lt_of_le_of_ne hI.1 hmin.symm,hI.2⟩
    have he := (ha i).2.2.2.1
    have hEq := (ha i).2.2.2.2
    rw [hfst,hsnd] at he hEq
    refine ⟨hinc,he,htI,fun s ↦ ?_⟩
    change (t ∈ uIcc (h (a i).1) (h (a i).2) ∧
      s ∈ uIcc (hS.faceValues (rightFace (a i))) (hS.faceValues (leftFace (a i)))) ↔ _
    rw [hEq]
    exact ⟨And.right,fun hs ↦ ⟨Ico_subset_Icc_self hI,hs⟩⟩

theorem exists_contiguous_increasing_subpath {u : ℕ → ℝ} {N : ℕ}
    (hu : ∀ i < N, u i < u (i+1)) {s t : ℝ}
    (hs : u 0 ≤ s) (hst : s ≤ t) (ht : t < u N) :
    ∃ i j : ℕ, i ≤ j ∧ j < N ∧ s ∈ Icc (u i) (u (i+1)) ∧ t ∈ Icc (u j) (u (j+1)) ∧
      ∀ b ∈ Icc i j, (Icc s t ∩ Icc (u b) (u (b+1))).Nonempty := by
  have hinc (i : ℕ) (hi : i < N) : u i < u (Order.succ i) := hu i hi
  have hmono : MonotoneOn u (Iic N) := (strictMonoOn_Iic_of_lt_succ hinc).monotoneOn
  have hhit (v : ℝ) (hv : u 0 ≤ v) (hv' : v < u N) :
      ∃ i < N, u i ≤ v ∧ v < u (i+1) := by
    have hex : ∃ k, v < u k := ⟨N,hv'⟩
    have hpos : 0 < Nat.find hex := by
      by_contra hn
      have h := Nat.find_spec hex
      rw [Nat.eq_zero_of_not_pos hn] at h
      exact h.not_ge hv
    have hN := Nat.find_min' hex hv'
    obtain ⟨i,hi⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
    refine ⟨i,by omega,le_of_not_gt (Nat.find_min hex (by omega)),?_⟩
    have h := Nat.find_spec hex
    rwa [hi] at h
  obtain ⟨i,hi,his,his'⟩ := hhit s hs (hst.trans_lt ht)
  obtain ⟨j,hj,hjt,hjt'⟩ := hhit t (hs.trans hst) ht
  have hij : i ≤ j := by
    by_contra h
    have hji : j+1 ≤ i := by omega
    exact (hjt'.trans_le (hmono hj (hi.le) hji)).not_ge (his.trans hst)
  refine ⟨i,j,hij,hj,⟨his,his'.le⟩,⟨hjt,hjt'.le⟩,fun b hb ↦ ?_⟩
  have hb' : i ≤ b := hb.1
  have hb₀ : u b ≤ t := (hmono (hb.2.trans hj.le) hj.le hb.2).trans hjt
  have hb₁ : s ≤ u (b+1) := his'.le.trans (hmono hi ((hb.2.trans_lt hj)) (by omega))
  exact ⟨max s (u b),⟨le_max_left _ _,max_le hst hb₀⟩,
    ⟨le_max_right _ _,max_le hb₁ (hu b (hb.2.trans_lt hj)).le⟩⟩

end AttainmentCarpet
