module

public import AttainmentCarpet.ModelComparisonProfile
public import AttainmentCarpet.VoltageConstancy
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Equality of the streams and constancy of the voltage difference

An interior cutoff makes the energy of the voltage difference
arbitrarily small on the coarse blocks of a fixed port route.
-/

public section

open Set Filter
open scoped BigOperators

namespace AttainmentCarpet

namespace ModelComparisonArrays

variable {F F' : Carpet → ℝ × ℝ} {T : ConvergentModelTiling univ F} {p : ℝ}

theorem voltage_constant_of_streams_equal (D : ModelComparisonArrays T p F')
    (hp : 1 < p) (hp₂ : p < 2)
    {κ : ℝ} (hκ : 0 < κ) (hcap : ∀ m > 0, κ ≤ oppositeColumnCapacity m p)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ) (hF : Continuous F) (hF' : Continuous F')
    (hH : ∀ x, H (F := F) (F' := F') a b c x = 0) :
    ∀ x y, G (F := F) (F' := F') p a b x = G (F := F) (F' := F') p a b y := by
  classical
  apply voltage_constant_of_arbitrarily_small_local_energy hp hκ hcap _ (continuous_G hF hF' p a b)
  intro C hC hCO k ε hε
  obtain ⟨N,K,_,hCN,hcut⟩ := exists_uniform_interior_face_cutoff_on_compact C hC hCO hp hκ hcap
  obtain ⟨B,hB,hA⟩ := D.coefficient_energy_bound hp hp₂ ha hb
  let q := p/(p-1)
  have hq : 2 < q := by
    change 2 < p/(p-1)
    rw [lt_div_iff₀ (sub_pos.mpr hp)]
    linarith only [hp₂]
  let W := B^(1/(q/(q-2)))*K^(1/(q/2))
  have hK : 0 ≤ K := by
    obtain ⟨n,χ,_,_,_,hc⟩ := hcut.exists
    exact (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _).trans hc
  have hW : 0 ≤ W := mul_nonneg (Real.rpow_nonneg hB _) (Real.rpow_nonneg hK _)
  let f (z : ℝ) := (z^2*W)^(p/2)*B^(1-p/2)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hf : Continuous f :=
    (((continuous_id.pow 2).mul continuous_const).rpow_const (fun _ ↦ Or.inr (by positivity))).mul continuous_const
  have hf₀ : f 0 = 0 := by
    simp [f,Real.zero_rpow (show p/2 ≠ 0 by positivity)]
  obtain ⟨r,hr,hclose⟩ := Metric.continuousAt_iff.mp hf.continuousAt ε hε
  let δ := r/2
  have hδ : 0 < δ := half_pos hr
  have hfδ : f δ < ε := by
    have h := hclose (show dist δ 0 < r by
      rw [Real.dist_eq,sub_zero,abs_of_pos hδ]
      exact half_lt_self hr)
    rw [hf₀,Real.dist_eq,sub_zero] at h
    exact (le_abs_self _).trans_lt h
  have hsmall : ∀ᶠ j in atTop, ∀ f, |D.faceDifference a b c j f| ≤ δ := by
    let o : Carpet := ⟨0,outerPerimeter_subset_carpet ⟨by simp [stage],0,Or.inl rfl⟩⟩
    filter_upwards [D.faceDifference_limit ha hb c δ hδ] with j hj f
    obtain ⟨u,hu⟩ := exists_cellTouchesFace f
    have hmem : gridMapOnCarpet u o ∈ gridCellInCarpet u := by
      rw [← range_gridMapOnCarpet]
      exact mem_range_self o
    simpa only [hH,sub_zero] using (hj _ u hmem f hu).le
  obtain ⟨j,⟨⟨⟨⟨hj,HQ⟩,hAj⟩,hδj⟩,hGj⟩⟩ :=
    ((T.depth.eventually (eventually_gt_atTop k)).and (T.depth.eventually hcut) |>.and hA
      |>.and hsmall |>.and (D.vertexDifference_limit ha hb ε hε)).exists
  obtain ⟨χ,_,hχB,hχN,hχK⟩ := HQ
  let P := (edges (T.m j)).filter (fun e ↦ χ (leftFace e) = 1 ∧ χ (rightFace e) = 1)
  let g := D.vertexDifference a b j
  let L := ∑ e ∈ edges (T.m j), comparisonCoefficient q
    (a*(dualFaceGraph (T.m j)).increment (T.modelStreamLabel j) e)
    (b*(dualFaceGraph (T.m j)).increment (D.stream j) e)^(q/(q-2))
  let J := ∑ e ∈ edges (T.m j), |χ (leftFace e)-χ (rightFace e)|^q
  have hL : 0 ≤ L := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (comparisonCoefficient_nonneg hq _ _) _
  have hJ : 0 ≤ J := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hLj : L ≤ B := hAj
  have hJj : J ≤ K := hχK
  have hWj : L^(1/(q/(q-2)))*J^(1/(q/2)) ≤ W := by
    exact mul_le_mul
      (Real.rpow_le_rpow hL hLj (by positivity))
      (Real.rpow_le_rpow hJ hJj (by positivity))
      (Real.rpow_nonneg hJ _) (Real.rpow_nonneg hB _)
  have henergy : (∑ e ∈ P, |g e.2-g e.1|^p) < ε := by
    apply lt_of_le_of_lt (grid_voltageEnergy_le_of_stream_difference_bound (T.depth_pos j) hp hp₂ ha hb
      (T.modelVoltageLabel j) (D.voltage j) (T.modelStreamLabel j) (D.stream j)
      (D.conjugate₁ j) (D.conjugate₂ j) c χ hχB hδ.le hδj)
    change (δ^2*(L^(1/(q/(q-2)))*J^(1/(q/2))))^(p/2)*L^(1-p/2) < ε
    apply lt_of_le_of_lt _ hfδ
    exact mul_le_mul
      (Real.rpow_le_rpow (mul_nonneg (sq_nonneg _) (mul_nonneg (Real.rpow_nonneg hL _) (Real.rpow_nonneg hJ _)))
        (mul_le_mul_of_nonneg_left hWj (sq_nonneg _)) (by positivity))
      (Real.rpow_le_rpow hL hLj (by linarith only [hp₂]))
      (Real.rpow_nonneg hL _) (Real.rpow_nonneg (mul_nonneg (sq_nonneg _) hW) _)
  have hsupport (m : ℕ) (hm : T.m j = k+m) :
      ∃ (g' : Vertex (k+m) → ℝ) (P' : Finset (Vertex (k+m) × Vertex (k+m))),
        P' ⊆ edges (k+m) ∧ (∑ e ∈ P', |g' e.2-g' e.1|^p) < ε ∧
        (∀ e ∈ edges (k+m), ∀ u : Vertex k, gridCellInCarpet u ⊆ C →
          e.1 ∈ range (subcellVertex (m := m) u) → e ∈ P') ∧
        ∀ (u : Vertex k), gridCellInCarpet u ⊆ C →
          ∀ z : Vertex m, ∀ x ∈ gridCellInCarpet (subcellVertex u z), |g' (subcellVertex u z)-G (F := F) (F' := F') p a b x| < ε := by
    have h (n : ℕ) (χ' : GridFace n → ℝ) (g' : Vertex n → ℝ)
        (hn : n = k+m)
        (hχN' : ∀ u : Vertex n, (gridCellInCarpet u ∩ N).Nonempty →
          ∀ f, CellTouchesFace u f → χ' f = 1)
        (hE : (∑ e ∈ (edges n).filter (fun e ↦ χ' (leftFace e) = 1 ∧ χ' (rightFace e) = 1),
          |g' e.2-g' e.1|^p) < ε)
        (hg' : ∀ x u, x ∈ gridCellInCarpet u → |g' u-G (F := F) (F' := F') p a b x| < ε) :
        ∃ (g' : Vertex (k+m) → ℝ) (P' : Finset (Vertex (k+m) × Vertex (k+m))),
          P' ⊆ edges (k+m) ∧ (∑ e ∈ P', |g' e.2-g' e.1|^p) < ε ∧
          (∀ e ∈ edges (k+m), ∀ u : Vertex k, gridCellInCarpet u ⊆ C →
            e.1 ∈ range (subcellVertex (m := m) u) → e ∈ P') ∧
          ∀ (u : Vertex k), gridCellInCarpet u ⊆ C → ∀ z : Vertex m,
            ∀ x ∈ gridCellInCarpet (subcellVertex u z), |g' (subcellVertex u z)-G (F := F) (F' := F') p a b x| < ε := by
      subst n
      refine ⟨g',_,Finset.filter_subset _ _,hE,?_,fun u _ z x hx ↦ hg' x (subcellVertex u z) hx⟩
      intro e he u hu ⟨z,hz⟩
      let d : ↥(edges (k+m)) := ⟨e,he⟩
      have hmid := (edgeMidpointInCarpet_mem_cells d).1
      have hC' : edgeMidpointInCarpet d ∈ C := hu
        (gridCellInCarpet_subcell_subset u z (hz.symm ▸ hmid))
      have hplat := hχN' e.1 ⟨_,hmid,hCN hC'⟩
      have hFaces := cellTouchesFace_left_right d
      exact Finset.mem_filter.mpr ⟨he,hplat _ hFaces.1,hplat _ hFaces.2.2.1⟩
    exact h _ χ g hm hχN henergy hGj
  obtain ⟨m,hm⟩ := Nat.exists_eq_add_of_le hj.le
  obtain ⟨g',P',hP',hE',hP'',hg'⟩ := hsupport m hm
  exact ⟨m,g',P',by omega,hP',hE',hP'',hg'⟩

end ModelComparisonArrays

end AttainmentCarpet
