module

public import AttainmentCarpet.ColumnEndpointLimits
public import AttainmentCarpet.VerticalPathWindow

/-!
# Localized windows of a regular vertical column

The original slice first selects a contiguous window. All its edges
lie in the restricted model, and every intervening face is identified
in the restricted quotient.
-/

public section

open Set Filter Function

namespace AttainmentCarpet

theorem ConvergentModelTiling.eventually_model_vertical_window
    {K K' : Set Carpet} {F : Carpet → ℝ × ℝ} (T : ConvergentModelTiling K F) (hK : K' ⊆ K)
    {t a b : ℝ} (hab : a < b) (hreg : ∀ j v, t ≠ T.voltage j v)
    (hbox : ∀ᶠ j in atTop, ({t} ×ˢ Icc a b) ⊆ Ioo (T.lo j).1 (T.hi j).1 ×ˢ Ioo (T.lo j).2 (T.hi j).2)
    (hlocal : ∀ᶠ j in atTop, ∀ e : ↥(edges (T.k j+T.m j)),
      (T.tile j e ∩ ({t} ×ˢ Icc a b)).Nonempty →
      ∃ d : ↥(edges (T.m j)), subcellEdge (T.cell j) d = e ∧ edgeMidpointInCarpet d ∈ K' ∧
        (leftCorner d.val).StrictInterior ∧ (rightCorner d.val).StrictInterior) :
    ∀ η > (0:ℝ), ∀ᶠ j in atTop,
      let S (g : GridFace (T.m j)) := T.stream j (subcellFace (T.cell j) g)
      let U (v : Vertex (T.m j)) := T.voltage j (subcellVertex (T.cell j) v)
      ∃ (M : ℕ) (g : ℕ → GridFace (T.m j)) (d : Fin M ↪ ↥(edges (T.m j))) (hM : 0 < M),
        (t,a) ∈ T.tile j (subcellEdge (T.cell j) (d ⟨0,hM⟩)) ∧
        (t,b) ∈ T.tile j (subcellEdge (T.cell j) (d ⟨M-1,Nat.sub_lt hM Nat.one_pos⟩)) ∧
        0 ≤ a-S (g 0) ∧ a-S (g 0) ≤ η ∧ 0 ≤ S (g M)-b ∧ S (g M)-b ≤ η ∧
        ∀ i : Fin M,
          edgeMidpointInCarpet (d i) ∈ K' ∧
          (T.tile j (subcellEdge (T.cell j) (d i)) ∩ ({t} ×ˢ Icc a b)).Nonempty ∧
          S (g i.val) < S (g (i.val+1)) ∧
          ({leftFace (d i).val,rightFace (d i).val} : Set (GridFace (T.m j))) = {g i.val,g (i.val+1)} ∧
          t ∈ Ioo (min (U (d i).val.1) (U (d i).val.2)) (max (U (d i).val.1) (U (d i).val.2)) := by
  intro η hη
  filter_upwards [hbox,hlocal,T.proximity (η/2) (half_pos hη)] with j hj hloc hprox
  dsimp only
  have ha := hj (show (t,a) ∈ ({t} ×ˢ Icc a b) from ⟨rfl,le_rfl,hab.le⟩)
  have hb := hj (show (t,b) ∈ ({t} ×ˢ Icc a b) from ⟨rfl,hab.le,le_rfl⟩)
  obtain ⟨N,f,e,hf₀,hfN,hpath⟩ := T.vertical_path j t ha.1 (hreg j)
  let P (e : ↥(edges (T.k j+T.m j))) := (T.tile j e ∩ ({t} ×ˢ Icc a b)).Nonempty
  have hmark (i : Fin N) (hi : (Icc a b ∩ Icc (T.stream j (f i.val)) (T.stream j (f (i.val+1)))).Nonempty) :
      P (e i) ∧ T.stream j (f (i.val+1))-T.stream j (f i.val) ≤ η := by
    obtain ⟨v,hv,hv'⟩ := hi
    obtain ⟨hinc,_,_,htile⟩ := hpath i
    have hP : P (e i) := ⟨(t,v),(htile v).mpr hv',rfl,hv⟩
    obtain ⟨d,hd,hmid,_,_⟩ := hloc (e i) hP
    let c := F (edgeMidpointInCarpet d)
    have hm : T.tile j (e i) ⊆ Metric.closedBall c (η/2) := hd ▸ hprox d (hK hmid)
    have h₀ := Metric.mem_closedBall.mp (hm ((htile _).mpr ⟨le_rfl,hinc.le⟩))
    have h₁ := Metric.mem_closedBall.mp (hm ((htile _).mpr ⟨hinc.le,le_rfl⟩))
    rw [Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq] at h₀ h₁
    exact ⟨hP,by linarith only [(abs_le.mp h₀.2).1,(abs_le.mp h₁.2).2]⟩
  obtain ⟨M,g,d,hM,haEnd,hbEnd,h₀,h₁,h₂,h₃,hwin⟩ :=
    exists_vertical_path_window P (fun e ↦ leftFace e.val) (fun e ↦ rightFace e.val) (T.stream j) f e
      (by rw [hf₀]; exact ha.2.1.le) hab.le (by rw [hfN]; exact hb.2.2)
      (fun i ↦ ⟨(hpath i).1,(hpath i).2.1⟩) hmark
  let A := T.cell j
  have hpre (i : Fin M) := hloc (d i) (hwin i).2.1
  obtain ⟨d',g',hd',hg',hpair⟩ := exists_model_path_of_interior_whole_path A hM d g
    (fun i ↦ (hwin i).2.2.2) (fun i ↦ by
      obtain ⟨u,hu,_,h₀,h₁⟩ := hpre i
      exact ⟨u,hu,h₀,h₁⟩)
  have hcross (i : Fin M) : t ∈ Ioo (min (T.voltage j (d i).val.1) (T.voltage j (d i).val.2))
      (max (T.voltage j (d i).val.1) (T.voltage j (d i).val.2)) := by
    obtain ⟨v,hv⟩ := (hwin i).1
    rw [← hv]
    exact (hpath v).2.2.1
  have ht_mem (i : Fin M) (u : ℝ) (hu : u ∈ Icc (T.stream j (g i.val)) (T.stream j (g (i.val+1)))) :
      (t,u) ∈ T.tile j (d i) := by
    rw [T.tile_eq]
    have hp := (hwin i).2.2.2
    have he : uIcc (T.stream j (rightFace (d i).val)) (T.stream j (leftFace (d i).val)) =
        Icc (T.stream j (g i.val)) (T.stream j (g (i.val+1))) := by
      rcases pair_eq_pair_iff.mp hp with ⟨hl,hr⟩ | ⟨hl,hr⟩
      · rw [hl,hr,uIcc_of_ge (hwin i).2.2.1.le]
      · rw [hl,hr,uIcc_of_le (hwin i).2.2.1.le]
    exact ⟨Ioo_subset_Icc_self (hcross i),he.symm ▸ hu⟩
  refine ⟨M,g',d',hM,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [hd']; exact ht_mem ⟨0,hM⟩ a haEnd
  · rw [hd']; exact ht_mem ⟨M-1,Nat.sub_lt hM Nat.one_pos⟩ b (by simpa only [Nat.sub_add_cancel hM] using hbEnd)
  · rw [hg' _ (Nat.zero_le _)]; exact h₀
  · rw [hg' _ (Nat.zero_le _)]; exact h₁
  · rw [hg' _ le_rfl]; exact h₂
  · rw [hg' _ le_rfl]; exact h₃
  · intro i
    obtain ⟨u,hu,hmid,_,_⟩ := hpre i
    have he : u = d' i := (subcellEdge A).injective (hu.trans (hd' i).symm)
    subst u
    refine ⟨hmid,?_,?_,hpair i,?_⟩
    · rw [hd']; exact (hwin i).2.1
    · rw [hg' _ i.isLt.le,hg' _ i.isLt]; exact (hwin i).2.2.1
    · have h := hcross i
      rw [← hd' i] at h
      exact h

end AttainmentCarpet
