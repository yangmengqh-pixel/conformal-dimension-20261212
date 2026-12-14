module

public import AttainmentCarpet.ModelComparisonPrinciple
public import AttainmentCarpet.CompactBottomCutoff
public import AttainmentCarpet.BottomColumnZeros

/-!
# Bottom boundary comparison

A cutoff can meet the bottom along a compact interval. Constancy of
the finite bottom stream values and limiting bottom voltage difference
makes the Green boundary term vanish at each fixed regularization.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal BigOperators

namespace AttainmentCarpet

namespace ModelComparisonArrays

local notation "O" => gridCellInterior (cornerVertex 0)

variable {F F' : Carpet → ℝ × ℝ} {T : ConvergentModelTiling univ F} {p : ℝ}

theorem bottom_comparison_zero (D : ModelComparisonArrays T p F')
    (hp : 1 < p) (hp₂ : p < 2)
    {κ : ℝ} (hκ : 0 < κ) (hcap : ∀ m > 0, κ ≤ oppositeColumnCapacity m p)
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (c : ℝ)
    (hF : Continuous F) (hF' : Continuous F')
    (hfinite : ∀ z ∈ F '' O, (F ⁻¹' {z}).Finite)
    (hΩ : IsOpen (F '' O))
    (hpos : ∀ x, 0 ≤ H (F := F) (F' := F') a b c x)
    (L : ℝ × ℝ → ℝ) (hL : ∀ x : Carpet, F x ∈ F '' O → L (F x) = H (F := F) (F' := F') a b c x)
    (hS : ∀ x, 0 < x.val 1 → 0 < (F x).2)
    (hS₀ : ∀ x, x.val 1 = 0 → (F x).2 = 0)
    (hH₀ : ∀ x, x.val 1 = 0 → H (F := F) (F' := F') a b c x = 0)
    {g : ℝ} (hG₀ : ∀ x, x.val 1 = 0 → G (F := F) (F' := F') p a b x = g)
    (hbottomStream : ∀ j, ∃ d : ℝ, ∀ e ∈ (edges (T.m j)).filter (fun e ↦ e.2.val.2.val = 0),
      D.faceDifference a b c j (rightFace e) = d)
    {l r : ℝ} (hlr : l < r)
    (hbottom : Icc l r ×ˢ ({0} : Set ℝ) ⊆ range F)
    (hcollar : ∀ x, F x ∈ Icc l r ×ˢ ({0} : Set ℝ) → x.val 0 ∈ Ioo (0:ℝ) 1) :
    ∃ x ∈ O, H (F := F) (F' := F') a b c x = 0 := by
  classical
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  let H₀ := H (F := F) (F' := F') a b c
  let B₀ : Set (ℝ × ℝ) := Icc l r ×ˢ {0}
  let E := F ⁻¹' B₀
  let y (x : Carpet) := x.val 1
  let xcoord (x : Carpet) := x.val 0
  have hc₀ : Continuous xcoord := (PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal
  have hc₁ : Continuous y := (PiLp.continuous_apply 2 _ 1).comp continuous_subtypeVal
  have hunit (x : Carpet) (i : Fin 2) : x.val i ∈ Icc (0:ℝ) 1 :=
    (iInter_subset stage 0 x.property) i
  have hE : IsCompact E := ((isCompact_Icc.prod isCompact_singleton).isClosed.preimage hF).isCompact
  have hy₀ (x : Carpet) (hx : x ∈ E) : y x = 0 := by
    have hz : (F x).2 = 0 := (show F x ∈ B₀ from hx).2
    exact (hunit x 1).1.antisymm' (le_of_not_gt (fun hp ↦ (hS x hp).ne' hz))
  have hE' (x : Carpet) (hx : x ∈ E) : xcoord x ∈ Ioo (0:ℝ) 1 ∧ y x < 1 := by
    refine ⟨hcollar x hx,?_⟩
    rw [hy₀ x hx]
    exact zero_lt_one
  obtain ⟨N,C,hN,hEN,hcut⟩ := exists_uniform_bottom_face_cutoff_on_compact E hE hE' hp hκ hcap
  let B : Set Carpet := xcoord ⁻¹' {0} ∪ xcoord ⁻¹' {1} ∪ y ⁻¹' {1}
  have hB : IsCompact B := (((isClosed_singleton.preimage hc₀).union (isClosed_singleton.preimage hc₀)).union
    (isClosed_singleton.preimage hc₁)).isCompact
  have hdiff (x : Carpet) (_ : x ∈ (univ : Set Carpet)) (hx : x ∉ O) : x ∈ B ∨ (F x).2 = 0 := by
    have hP : x ∈ gridPerimeterInCarpet (cornerVertex 0) := by
      rw [← gridCell_sdiff_interior_eq_gridPerimeter,gridCellInCarpet_corner_zero]
      exact ⟨mem_univ _,hx⟩
    obtain ⟨_,i,hi | hi⟩ := mem_gridPerimeter_iff.mp hP <;> fin_cases i
    · exact Or.inl (Or.inl (Or.inl (by simpa [gridIndex,cornerVertex] using hi)))
    · exact Or.inr (hS₀ x (by simpa [gridIndex,cornerVertex] using hi))
    · exact Or.inl (Or.inl (Or.inr (by simpa [gridIndex,cornerVertex] using hi)))
    · exact Or.inl (Or.inr (by simpa [gridIndex,cornerVertex] using hi))
  have hsep : Disjoint B₀ (F '' B) := Set.disjoint_left.mpr (by
    rintro z hz ⟨x,hx,rfl⟩
    obtain ⟨hx₀,hx₁⟩ := hE' x hz
    rcases hx with (hx | hx) | hx
    · exact hx₀.1.ne' hx
    · exact hx₀.2.ne hx
    · exact hx₁.ne hx)
  have hposO (x : Carpet) (hx : x ∈ O) : 0 < (F x).2 := hS x (by
    have h := (hx 1).1
    simpa [gridIndex,cornerVertex] using h)
  obtain ⟨η,hη,hstrip,hstripN⟩ := exists_strip_above_chart_bottom (K := univ)
    isCompact_univ (subset_univ O) (fun x _ ↦ dense_openModelCarpet x)
    hF.continuousOn hΩ hposO hB (subset_univ B) hdiff hN hlr
    (by simpa only [image_univ] using hbottom) hsep (fun x _ hx ↦ hEN hx)
  let Q : Set (ℝ × ℝ) := Icc l r ×ˢ Ioc 0 η
  let Cut (j : ℕ) (χ : GridFace (T.m j) → ℝ) :=
    (∀ f, χ f ∈ Icc 0 1) ∧
    (∀ z : GridCorner (T.m j), z.val.1 = 0 ∨ z.val.1 = 3^(T.m j) ∨ z.val.2 = 3^(T.m j) → χ (Quot.mk _ z) = 0) ∧
    (∀ u : Vertex (T.m j), (gridCellInCarpet u ∩ N).Nonempty →
      ∀ f, CellTouchesFace u f → χ f = 1) ∧
    (∑ e ∈ edges (T.m j), |χ (leftFace e)-χ (rightFace e)|^(p/(p-1))) ≤ C ∧
    (∑ i ∈ Finset.range (3^(T.m j)), |faceCornerArray χ (i+1) 0-faceCornerArray χ i 0|) ≤ 2
  let χ (j : ℕ) : GridFace (T.m j) → ℝ :=
    if h : ∃ f, Cut j f then h.choose else 0
  have hcut' : ∀ᶠ j in atTop, Cut j (χ j) := by
    filter_upwards [T.depth.eventually hcut] with j hj
    have he : ∃ f, Cut j f := hj
    simpa only [χ,dite_eq_left he] using he.choose_spec
  have hcorner (j : ℕ) (hj : Cut j (χ j)) (i k : ℕ) (hi : i ≤ 3^(T.m j)) (hk : k ≤ 3^(T.m j))
      (hs : i = 0 ∨ i = 3^(T.m j) ∨ k = 3^(T.m j)) :
      faceCornerArray (χ j) i k = 0 := by
    rw [faceCornerArray_at _ hi hk]
    exact hj.2.1 _ hs
  have hlog := D.ae_log_bound_of_cutoff hp hp₂ ha hb c hF hF' hfinite hpos L Q hstrip
    (fun x hx ↦ (hL x (hstrip hx)).symm) N hN
    (fun x hx ↦ hstripN x (mem_univ _) ⟨hx.1,hx.2.1.le,hx.2.2⟩) χ C
  have hlog' := hlog (hcut'.mono (fun j hj ↦ ⟨hj.2.2.1,hj.2.2.2.1,
    fun i hi ↦ hcorner j hj i _ hi le_rfl (Or.inr (Or.inr rfl)),fun i hi ↦
      ⟨hcorner j hj 0 i (Nat.zero_le _) hi (Or.inl rfl),hcorner j hj _ i le_rfl hi (Or.inr (Or.inl rfl))⟩⟩))
  apply exists_interior_zero_of_bottom_column_bound (K := univ)
    isCompact_univ (subset_univ O) hF.continuousOn H₀ (continuous_H hF hF' a b c).continuousOn L
    (fun x hx ↦ hL x (mem_image_of_mem F hx)) (fun x _ ↦ hpos x) hlr hη hstrip
    (fun x _ hx ↦ hH₀ x (hy₀ x hx))
  apply hlog'
  intro ε hε
  let o : Carpet := ⟨0,outerPerimeter_subset_carpet ⟨by simp [stage],0,Or.inl rfl⟩⟩
  have hpos' := D.faceDifference_add_pos ha hb c hpos (ε/2) (half_pos hε)
  have hconv := D.vertexDifference_limit ha hb (ε/8) (by positivity)
  filter_upwards [hcut',hpos',hconv] with j hj hjpos hjconv
  let bottomEdges := (edges (T.m j)).filter (fun e ↦ e.2.val.2.val = 0)
  by_cases hNE : bottomEdges.Nonempty
  · obtain ⟨d,hd⟩ := hbottomStream j
    have hdpos : ε/2 < d+ε := by
      obtain ⟨e,he⟩ := hNE
      have hh := hjpos (rightFace e)
      rw [hd e he] at hh
      linarith only [hh]
    have hG' (i : Fin (3^(T.m j))) :
        |D.vertexDifference a b j (SquareSide.bottom.portVertex (T.m j) i)-g| ≤ ε/8 := by
      let u := SquareSide.bottom.portVertex (T.m j) i
      let x := gridMapOnCarpet u o
      have hx : x ∈ gridCellInCarpet u := by rw [← range_gridMapOnCarpet]; exact mem_range_self o
      have hx₀ : x.val 1 = 0 := by
        change gridMap u 0 1 = 0
        rw [gridMap_apply]
        have hu : gridIndex u 1 = 0 := rfl
        simp only [hu,PiLp.zero_apply,Nat.cast_zero,add_zero,zero_div]
      simpa only [hG₀ x hx₀] using (hjconv x u hx).le
    apply (grid_bottom_reciprocal_pairing_le (D.vertexDifference a b j) (χ j)
      (fun f ↦ D.faceDifference a b c j f+ε) (show 0 ≤ ε/8 by positivity)
      ((half_pos hε).trans hdpos) hG' (fun e he ↦ by rw [hd e he]) hj.1
      (hcorner j hj 0 0 (Nat.zero_le _) (Nat.zero_le _) (Or.inl rfl))
      (hcorner j hj _ 0 le_rfl (Nat.zero_le _) (Or.inr (Or.inl rfl))) hj.2.2.2.2).trans
    apply (div_le_iff₀ ((half_pos hε).trans hdpos)).mpr
    linarith only [hdpos]
  · have he : bottomEdges = ∅ := Finset.not_nonempty_iff_eq_empty.mp hNE
    change |∑ e ∈ bottomEdges, _| ≤ 1
    rw [he,Finset.sum_empty,abs_zero]
    exact zero_le_one

end ModelComparisonArrays

end AttainmentCarpet
