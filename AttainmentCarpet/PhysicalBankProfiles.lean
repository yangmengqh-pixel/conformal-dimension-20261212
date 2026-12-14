module

public import AttainmentCarpet.ReflectedBankFamily
public import AttainmentCarpet.EquilibriumBankSelection
public import AttainmentCarpet.NormalizedProfileRestriction

/-!
# Physical bank charts and their reflected restrictions

Index zero is the right cell and index one is the reflected left
cell. Its voltage sign is reversed to preserve conjugacy. The same
stream sign is used on both sides.
-/

public section

open Set Filter Function
open scoped Topology

namespace AttainmentCarpet

@[expose] noncomputable def bankMirror (i : Fin 2) (x : Carpet) : Carpet :=
  if i = 0 then x else horizontalMirrorCarpet x

@[expose] def bankMirrorVertex (i : Fin 2) {k : ℕ} (u : Vertex k) : Vertex k :=
  if i = 0 then u else horizontalMirror u

@[expose] noncomputable def bankTransform (i : Fin 2) (σ : ℝ)
    (F : Carpet → ℝ × ℝ) (x : Carpet) : ℝ × ℝ :=
  let z := F (bankMirror i x)
  (σ*(if i = 0 then z.1 else -z.1),σ*z.2)

theorem bankMirror_height (i : Fin 2) (x : Carpet) : (bankMirror i x).val 1 = x.val 1 := by
  fin_cases i <;> rfl

theorem bankMirrorVertex_height (i : Fin 2) {k : ℕ} (u : Vertex k) :
    gridIndex (bankMirrorVertex i u) 1 = gridIndex u 1 := by
  fin_cases i <;> rfl

theorem bankMirror_gridMap (i : Fin 2) {k : ℕ} (u : Vertex k) (x : Carpet) :
    bankMirror i (gridMapOnCarpet u x) = gridMapOnCarpet (bankMirrorVertex i u) (bankMirror i x) := by
  fin_cases i
  · rfl
  · exact horizontalMirrorCarpet_gridMap _ _

theorem bankMirror_continuous (i : Fin 2) : Continuous (bankMirror i) := by
  fin_cases i
  · exact continuous_id
  · exact horizontalMirrorCarpet_isometry.continuous

theorem bankTransform_tendstoUniformly {f : ℕ → Carpet → ℝ × ℝ} {F : Carpet → ℝ × ℝ}
    (h : TendstoUniformly f F atTop) (i : Fin 2) (σ : ℝ) :
    TendstoUniformly (fun n ↦ bankTransform i σ (f n)) (bankTransform i σ F) atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  let C := |σ|+1
  have hC : 0 < C := add_pos_of_nonneg_of_pos (abs_nonneg _) zero_lt_one
  filter_upwards [Metric.tendstoUniformly_iff.mp h (ε/C) (div_pos hε hC)] with n hn x
  have h' := hn (bankMirror i x)
  have he (y z : ℝ) (hyz : |y-z| ≤ dist (F (bankMirror i x)) (f n (bankMirror i x))) :
      |σ*(y-z)| < ε := by
    rw [abs_mul]
    exact ((mul_le_mul_of_nonneg_left hyz (abs_nonneg σ)).trans
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) dist_nonneg)).trans_lt
      ((lt_div_iff₀ hC).mp h' |> fun hh ↦ by rwa [mul_comm])
  rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
  have h₁ : |(F (bankMirror i x)).1-(f n (bankMirror i x)).1| ≤
      dist (F (bankMirror i x)) (f n (bankMirror i x)) := by
    rw [Prod.dist_eq,Real.dist_eq]
    exact le_max_left _ _
  have h₂ : |(F (bankMirror i x)).2-(f n (bankMirror i x)).2| ≤
      dist (F (bankMirror i x)) (f n (bankMirror i x)) := by
    rw [Prod.dist_eq,Real.dist_eq]
    exact le_max_right _ _
  dsimp only [bankTransform]
  rw [← mul_sub,← mul_sub]
  refine ⟨?_,he _ _ h₂⟩
  split
  · exact he _ _ h₁
  · exact he _ _ (by rw [neg_sub_neg,abs_sub_comm]; exact h₁)

@[expose] def bankPhysicalDescendant {n : ℕ} (a : Fin 2 → Vertex n) (i : Fin 2) (w : BottomAddress) :
    Vertex (n+w.depth) :=
  subcellVertex (a i) (bankMirrorVertex i w.vertex)

theorem bankPhysicalDescendant_subset {n : ℕ} (a : Fin 2 → Vertex n) (i : Fin 2) (w : BottomAddress) :
    gridCellInCarpet (bankPhysicalDescendant a i w) ⊆ gridCellInCarpet (a i) :=
  gridCellInCarpet_subcellVertex_subset _ _

theorem bankPhysicalDescendant_bank {k n : ℕ} {B : MissingBlock k} {hn : k ≤ n}
    (a : Fin 2 → Vertex n) (ha : ∀ i, B.TopBankCell hn (a i)) (i : Fin 2) (w : BottomAddress) :
    B.TopBankCell (hn.trans (Nat.le_add_right _ _)) (bankPhysicalDescendant a i w) :=
  (ha i).subcell _ ((bankMirrorVertex_height i _).trans w.vertex_index.2)

theorem bankPhysicalDescendant_map {n : ℕ} (a : Fin 2 → Vertex n) (i : Fin 2) (w : BottomAddress) (x : Carpet) :
    gridMapOnCarpet (bankPhysicalDescendant a i w) (bankMirror i x) =
      gridMapOnCarpet (a i) (bankMirror i (gridMapOnCarpet w.vertex x)) := by
  rw [bankPhysicalDescendant,gridMapOnCarpet_subcellVertex,bankMirror_gridMap]

@[expose] noncomputable def bankPhysicalProfile {n : ℕ} (a : Fin 2 → Vertex n)
    (F : Carpet → ℝ × ℝ) (s σ : ℝ) (i : Fin 2) : Carpet → ℝ × ℝ :=
  bankTransform i σ (fun x ↦
    (((F (gridMapOnCarpet (a i) x)).1-(F (gridMapOnCarpet (a i) (bankMirror i bankOrigin))).1),
      (F (gridMapOnCarpet (a i) x)).2-s))

theorem bankPhysicalProfile_continuous {n : ℕ} (a : Fin 2 → Vertex n)
    (F : Carpet → ℝ × ℝ) (hF : ∀ i, ContinuousOn F (gridCellInCarpet (a i))) (s σ : ℝ) (i : Fin 2) :
    Continuous (bankPhysicalProfile a F s σ i) := by
  have h := (hF i).comp_continuous ((continuous_gridMapOnCarpet _).comp (bankMirror_continuous i))
    (fun x ↦ range_gridMapOnCarpet (a i) ▸ mem_range_self (bankMirror i x))
  have hg := h.fst.sub (continuous_const (y := (F (gridMapOnCarpet (a i) (bankMirror i bankOrigin))).1))
  have hs := (continuous_const (y := σ)).mul (h.snd.sub (continuous_const (y := s)))
  fin_cases i
  · exact (continuous_const.mul hg).prodMk hs
  · exact (continuous_const.mul hg.neg).prodMk hs

theorem bankPhysicalProfile_bottom {k n : ℕ} {B : MissingBlock k} {hn : k ≤ n}
    (a : Fin 2 → Vertex n) (ha : ∀ i, B.TopBankCell hn (a i)) (F : Carpet → ℝ × ℝ)
    (s σ : ℝ) (hB : ∀ x ∈ B.perimeter, (F x).2 = s) (i : Fin 2) (x : Carpet) (hx : x.val 1 = 0) :
    (bankPhysicalProfile a F s σ i x).2 = 0 := by
  simp only [bankPhysicalProfile,bankTransform,hB _ ((ha i).image_bottom_subset_perimeter _
    ((bankMirror_height i x).trans hx)),sub_self,mul_zero]

theorem bankPhysicalProfile_centered {k n : ℕ} {B : MissingBlock k} {hn : k ≤ n}
    (a : Fin 2 → Vertex n) (ha : ∀ i, B.TopBankCell hn (a i)) (F : Carpet → ℝ × ℝ)
    (s σ : ℝ) (hB : ∀ x ∈ B.perimeter, (F x).2 = s) (i : Fin 2) :
    bankPhysicalProfile a F s σ i bankOrigin = 0 := by
  apply Prod.ext
  · simp only [bankPhysicalProfile,bankTransform,sub_self,neg_zero,ite_self,mul_zero,Prod.fst_zero]
  · exact bankPhysicalProfile_bottom a ha F s σ hB i bankOrigin rfl

theorem bankPhysicalProfile_seam {n : ℕ} (a : Fin 2 → Vertex n)
    (ha₀ : gridIndex (a 0) 0 = gridIndex (a 1) 0+1) (ha₁ : gridIndex (a 0) 1 = gridIndex (a 1) 1)
    (F : Carpet → ℝ × ℝ) (s σ : ℝ) (x : Carpet) (hx : x.val 0 = 0) :
    (bankPhysicalProfile a F s σ 0 x).1 = -(bankPhysicalProfile a F s σ 1 x).1 ∧
      (bankPhysicalProfile a F s σ 0 x).2 = (bankPhysicalProfile a F s σ 1 x).2 := by
  obtain ⟨t,rfl⟩ := (show x ∈ range modelLeft by rw [range_modelLeft]; exact hx)
  have h := adjacent_cells_reflected_seam (a 1) (a 0) ha₀ ha₁ t
  have h' := adjacent_cells_reflected_seam (a 1) (a 0) ha₀ ha₁ (⟨0,le_rfl,zero_le_one⟩ : UnitInterval)
  change gridMapOnCarpet (a 0) bankOrigin = gridMapOnCarpet (a 1) (horizontalMirrorCarpet bankOrigin) at h'
  simp only [bankPhysicalProfile,bankTransform,bankMirror,ite_true,show (1:Fin 2) ≠ 0 by decide,
    ite_false,h,h',mul_neg,neg_neg,and_self]

theorem bankRestriction_physical {k n : ℕ} {B : MissingBlock k} {hn : k ≤ n}
    (a : Fin 2 → Vertex n) (ha : ∀ i, B.TopBankCell hn (a i)) (F : Carpet → ℝ × ℝ)
    (s σ : ℝ) (hB : ∀ x ∈ B.perimeter, (F x).2 = s) (i : Fin 2) (w : BottomAddress) (p d : ℝ) :
    bankRestriction p (bankPhysicalProfile a F s σ i) w d =
      bankTransform i σ (normalizedProfileOnCell (bankPhysicalDescendant a i w) p d F (bankMirror i bankOrigin)) := by
  funext x
  have hs : (F (gridMapOnCarpet (bankPhysicalDescendant a i w) (bankMirror i bankOrigin))).2 = s :=
    hB _ ((bankPhysicalDescendant_bank a ha i w).image_bottom_subset_perimeter _
      (bankMirror_height i bankOrigin))
  simp only [bankRestriction,bankPhysicalProfile,bankTransform,normalizedProfileOnCell,
    ← bankPhysicalDescendant_map,hs]
  by_cases hi : i = 0
  · simp only [ite_eq_left hi,← mul_sub,mul_div_assoc,sub_sub_sub_cancel_right]
  · simp only [ite_eq_right hi,← mul_sub,mul_div_assoc,← neg_div]
    congr 3
    ring

end AttainmentCarpet
