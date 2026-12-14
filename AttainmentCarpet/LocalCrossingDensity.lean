module

public import AttainmentCarpet.FoldedCellCutoff
import Mathlib.Combinatorics.SimpleGraph.Walk.Decomp

/-!
# A localized density for visiting a coarse cell

A crossing which enters the cell spends at least one unit of density
in its nine-block neighborhood. The density cost is bounded by the
crossing energy on the fine suffix grid.
-/

public section

open Set SimpleGraph
open scoped BigOperators

namespace AttainmentCarpet

private theorem abs_max_sub_max_le_of_abs_sub_le {a b c d R : ℝ} (ha : |a-c| ≤ R)
    (hb : |b-d| ≤ R) : |max a b-max c d| ≤ R := by
  obtain ⟨hl,hr⟩ := abs_le.mp ha
  obtain ⟨hl',hr'⟩ := abs_le.mp hb
  have h₁ : max a b ≤ max c d+R := by
    rw [← max_add_add_right]
    exact max_le_max (by linarith only [hr]) (by linarith only [hr'])
  have h₂ : max c d ≤ max a b+R := by
    rw [← max_add_add_right]
    exact max_le_max (by linarith only [hl]) (by linarith only [hl'])
  exact abs_le.mpr ⟨by linarith only [h₂],by linarith only [h₁]⟩

private theorem one_end_exterior {k m : ℕ} (hk : 2 ≤ k) (a : Vertex k)
    {u v : Vertex (k+m)} (hu : u.val.1.val = 0) (hv : v.val.1.val+1 = 3^(k+m)) :
    fineBlockPrefix u ∉ closeGridCells a ∨ fineBlockPrefix v ∉ closeGridCells a := by
  by_contra! h
  have hu₀ : gridIndex (fineBlockPrefix u) 0 = 0 := by
    rw [gridIndex_fineBlockPrefix]
    change u.val.1.val / 3^m = 0
    rw [hu,Nat.zero_div]
  have hv₀ := gridIndex_fineBlockSplit v 0
  have hvf := gridIndex_lt_pow (fineBlockSuffix v) 0
  have h₀ := (mem_closeGridCells.mp h.1 0).1
  have h₁ := (mem_closeGridCells.mp h.2 0).2
  rw [hu₀] at h₀
  have hmul := Nat.mul_le_mul_left (3^m)
    (show gridIndex (fineBlockPrefix v) 0+1 ≤ 3 by omega)
  rw [Nat.mul_add,Nat.mul_one] at hmul
  change gridIndex v 0+1 = _ at hv
  rw [hv₀,pow_add,mul_comm (3^k)] at hv
  have h₃ : 9 ≤ (3:ℕ)^k := by
    exact (by norm_num : (9:ℕ) = 3^2) ▸ Nat.pow_le_pow_right (by decide : 0 < (3:ℕ)) hk
  have hmul' := Nat.mul_le_mul_left (3^m) h₃
  have hp := grid_width_pos m
  omega

theorem exists_localCrossingDensity {k m : ℕ} (hk : 2 ≤ k) (hm : 0 < m)
    {p : ℝ} (hp : 0 < p) (a : Vertex k) :
    ∃ g : Vertex (k+m) → ℝ, (∀ u, 0 ≤ g u) ∧
      (∀ u, fineBlockPrefix u ∉ closeGridCells a → g u = 0) ∧
      (∑ u, g u ^ p) ≤ 36 * oppositeColumnCapacity m p ∧
      ∀ (u v : Vertex (k+m)), u.val.1.val = 0 → v.val.1.val+1 = 3^(k+m) →
        ∀ w : (sideGraph (k+m)).Walk u v,
          (∃ z ∈ w.support, fineBlockPrefix z = a) →
          1 ≤ ∑ z ∈ w.support.toFinset, g z := by
  classical
  obtain ⟨H,hH,hRange,hE⟩ := exists_voltageEnergy_minimizer hm hp.le
  obtain ⟨ω,hω,hw,hωsum⟩ := exists_incidentVoltageDensity hp H
  obtain ⟨τ,hτ,ht,hτsum⟩ := exists_incidentVoltageDensity hp (fun v ↦ H (diagonalReflection v))
  let M (v : Vertex m) := ω v^p+τ v^p
  let q (v : Vertex m) := (M v)^(p⁻¹)
  have hM (v : Vertex m) : 0 ≤ M v :=
    add_nonneg (Real.rpow_nonneg (hω _) _) (Real.rpow_nonneg (hτ _) _)
  have hq (v : Vertex m) : 0 ≤ q v := Real.rpow_nonneg (hM v) _
  have hqpower (v : Vertex m) : (q v)^p = M v := Real.rpow_inv_rpow (hM v) hp.ne'
  have haxis (i : Fin 2) (u v : Vertex m) (h : (sideGraph m).Adj u v) :
      |axisVoltage H i v-axisVoltage H i u| ≤ q u := by
    apply (Real.rpow_le_rpow_iff (abs_nonneg _) (hq u) hp).mp
    rw [hqpower]
    fin_cases i
    · change |H v-H u|^p ≤ M u
      exact (Real.rpow_le_rpow (abs_nonneg _) (hw u v h) hp.le).trans
        (le_add_of_nonneg_right (Real.rpow_nonneg (hτ _) _))
    · change |H (diagonalReflection v)-H (diagonalReflection u)|^p ≤ M u
      exact (Real.rpow_le_rpow (abs_nonneg _) (ht u v h) hp.le).trans
        (le_add_of_nonneg_left (Real.rpow_nonneg (hω _) _))
  let g (v : Vertex (k+m)) := if fineBlockPrefix v ∈ closeGridCells a then q (foldedFineVertex v) else 0
  have hg (v : Vertex (k+m)) : 0 ≤ g v := by dsimp only [g]; split <;> first | exact hq _ | exact le_rfl
  have hgOutside (v : Vertex (k+m)) (hv : fineBlockPrefix v ∉ closeGridCells a) : g v = 0 := by
    simp only [g,ite_eq_right hv]
  have hstep {u v : Vertex (k+m)} (h : (sideGraph (k+m)).Adj u v) :
      |foldedCellCutoff H a v-foldedCellCutoff H a u| ≤ g u := by
    have hh (u v : Vertex (k+m)) (h : IsSideEdge u v) :
        |foldedCellCutoff H a v-foldedCellCutoff H a u| ≤ min (g u) (g v) := by
      rcases fineSideEdge_fold h with ⟨he,hAdj⟩ | ⟨i,hi,hj,hu,hv,hf⟩
      · by_cases hb : fineBlockPrefix u ∈ closeGridCells a
        · have hb' : fineBlockPrefix v ∈ closeGridCells a := he ▸ hb
          simp only [g,ite_eq_left hb,ite_eq_left hb']
          apply le_min
          · exact abs_max_sub_max_le_of_abs_sub_le
              ((foldedAxisCutoff_abs_sub_le a 0 he).trans (haxis 0 _ _ hAdj))
              ((foldedAxisCutoff_abs_sub_le a 1 he).trans (haxis 1 _ _ hAdj))
          · rw [abs_sub_comm]
            exact abs_max_sub_max_le_of_abs_sub_le
              ((foldedAxisCutoff_abs_sub_le a 0 he.symm).trans (haxis 0 _ _ hAdj.symm))
              ((foldedAxisCutoff_abs_sub_le a 1 he.symm).trans (haxis 1 _ _ hAdj.symm))
        · rw [foldedCellCutoff_exterior hRange a u hb,
            foldedCellCutoff_exterior hRange a v (he ▸ hb),sub_self,abs_zero]
          exact le_min (hg _) (hg _)
      · rw [foldedCellCutoff_eq_across_block_boundary hH a i hi hj hu hv hf,sub_self,abs_zero]
        exact le_min (hg _) (hg _)
    rcases h with huv | hvu
    · exact (hh u v huv).trans (min_le_left _ _)
    · rw [abs_sub_comm]
      exact (hh v u hvu).trans (min_le_right _ _)
  refine ⟨g,hg,hgOutside,?_,?_⟩
  · have hsum : ∑ v, M v = 4*oppositeColumnCapacity m p := by
      simp only [M,Finset.sum_add_distrib,hωsum,hτsum,voltageEnergy_diagonalReflection,hE]
      ring
    let F (u : Vertex k × Vertex m) := g (subcellVertex u.1 u.2)^p
    have heq : ∑ v : Vertex (k+m), g v ^ p = ∑ u : Vertex k × Vertex m, F u :=
      (Equiv.sum_comp (subcellVertexEquiv k m) (fun v ↦ g v ^ p)).symm
    rw [heq,Fintype.sum_prod_type]
    have hblock (b : Vertex k) :
        (∑ u : Vertex m, F (b,u)) =
          if b ∈ closeGridCells a then (4*oppositeColumnCapacity m p) else 0 := by
      by_cases hb : b ∈ closeGridCells a
      · simp only [F,g,fineBlockPrefix_subcell,ite_eq_left hb,foldedFineVertex_subcell,hqpower]
        exact (Equiv.sum_comp (reflectFineBlock_involutive b).toPerm M).trans hsum
      · simp [F,g,fineBlockPrefix_subcell,hb,Real.zero_rpow hp.ne']
    simp_rw [hblock]
    rw [← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.sum_const,
      nsmul_eq_mul]
    have hC : (0:ℝ) ≤ (4*oppositeColumnCapacity m p) :=
      hsum ▸ (Finset.sum_nonneg fun v _ ↦ hM v)
    have hcard : ((closeGridCells a).card : ℝ) ≤ 9 := by
      exact_mod_cast card_closeGridCells_le a
    exact (mul_le_mul_of_nonneg_right hcard hC).trans_eq
      (by ring)
  · intro u v hu hv w ⟨z,hz,hza⟩
    have hc := foldedCellCutoff_center H a z hza
    let f := foldedCellCutoff H a
    rcases one_end_exterior hk a hu hv with he | he
    · let w' := w.takeUntil z hz
      have hh := abs_sub_le_sum_support_of_walk f g hg (fun h ↦ hstep h) w'
      have hs : w'.support.toFinset ⊆ w.support.toFinset := fun x hx ↦
        List.mem_toFinset.mpr (w.support_takeUntil_subset_support hz (List.mem_toFinset.mp hx))
      change f z = 0 at hc
      have he' : f u = 1 := foldedCellCutoff_exterior hRange a u he
      rw [hc,he',zero_sub,abs_neg,abs_one] at hh
      exact hh.trans (Finset.sum_le_sum_of_subset_of_nonneg hs (fun z _ _ ↦ hg z))
    · let w' := w.dropUntil z hz
      have hh := abs_sub_le_sum_support_of_walk f g hg (fun h ↦ hstep h) w'
      have hs : w'.support.toFinset ⊆ w.support.toFinset := fun x hx ↦
        List.mem_toFinset.mpr (w.support_dropUntil_subset_support hz (List.mem_toFinset.mp hx))
      change f z = 0 at hc
      have he' : f v = 1 := foldedCellCutoff_exterior hRange a v he
      rw [hc,he',sub_zero,abs_one] at hh
      exact hh.trans (Finset.sum_le_sum_of_subset_of_nonneg hs (fun z _ _ ↦ hg z))

end AttainmentCarpet
