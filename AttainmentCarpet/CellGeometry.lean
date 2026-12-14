module

public import AttainmentCarpet.CarpetGeometry
public import AttainmentCarpet.SideGraphConnectivity
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Retained indices and geometric cells

The base-three indices of the finite network give the literal similarities,
closed squares, and cells of the standard carpet.
-/

public section

noncomputable section

open Set Function

namespace AttainmentCarpet

theorem retainedUnion_mono : Monotone retainedUnion := fun _ _ h ↦
  iUnion_mono (fun _ ↦ image_mono h)

theorem stage_antitone : Antitone stage := by
  apply antitone_nat_of_succ_le
  intro n
  induction n with
  | zero => exact stage_subset_unitSquare 1
  | succ n ih => exact retainedUnion_mono ih

theorem similarity_injective (d : Digit) : Injective (similarity d) := by
  intro x y he
  apply PiLp.ext
  intro j
  have h := congrArg (fun z : Plane ↦ z j) he
  fin_cases j
  · change (1 / 3 : ℝ) * (x 0 + d.val.1.val) = (1 / 3 : ℝ) * (y 0 + d.val.1.val) at h
    change x 0 = y 0
    linarith
  · change (1 / 3 : ℝ) * (x 1 + d.val.2.val) = (1 / 3 : ℝ) * (y 1 + d.val.2.val) at h
    change x 1 = y 1
    linarith

/-- The carpet is invariant under the union of its eight defining maps. -/
theorem retainedUnion_carpet : retainedUnion carpet = carpet := by
  classical
  apply Subset.antisymm
  · intro x hx
    obtain ⟨d, y, hy, rfl⟩ := mem_iUnion.mp hx
    apply mem_iInter.mpr
    intro n
    cases n with
    | zero => exact similarity_mem_unitSquare d (mem_iInter.mp hy 0)
    | succ n => exact mem_iUnion.mpr ⟨d, mem_image_of_mem _ (mem_iInter.mp hy n)⟩
  · intro x hx
    have h (n : ℕ) : ∃ d : Digit, x ∈ similarity d '' stage n :=
      mem_iUnion.mp (mem_iInter.mp hx (n + 1))
    have hd : ∃ d : Digit, ∀ n : ℕ, x ∈ similarity d '' stage n := by
      by_contra! hbad
      choose m hm using hbad
      let N : ℕ := Finset.univ.sup m
      obtain ⟨d, hd⟩ := h N
      exact hm d (image_mono (stage_antitone (Finset.le_sup (Finset.mem_univ d))) hd)
    obtain ⟨d, hd⟩ := hd
    obtain ⟨y, _, rfl⟩ := hd 0
    apply mem_iUnion.mpr
    refine ⟨d, y, mem_iInter.mpr ?_, rfl⟩
    intro n
    obtain ⟨z, hz, he⟩ := hd n
    exact similarity_injective d he ▸ hz

/-- The retained digit obtained from an index at depth one. -/
@[expose] def vertexDigit (a : Vertex 1) : Digit :=
  ⟨a.val, fun h ↦ by
    have ha := a.property (0 : Fin 1)
    rw [h] at ha
    exact ha (by decide)⟩

/-- The depth-one index of a retained digit. -/
@[expose] def digitVertex (d : Digit) : Vertex 1 :=
  ⟨d.val, fun k h ↦ by
    have hk : k = 0 := Subsingleton.elim _ _
    subst k
    have h₁ : d.val.1.val = 1 := by
      have h' := d.val.1.isLt
      simp only [Fin.val_zero, pow_zero, Nat.div_one] at h
      omega
    have h₂ : d.val.2.val = 1 := by
      have h' := d.val.2.isLt
      simp only [Fin.val_zero, pow_zero, Nat.div_one] at h
      omega
    exact d.property (Prod.ext (Fin.ext h₁) (Fin.ext h₂))⟩

@[simp] theorem vertexDigit_digitVertex (d : Digit) : vertexDigit (digitVertex d) = d := rfl

/-- The affine map for a retained index at depth `n`. Its two translations
are the grid indices times the side length `3^(-n)`. -/
@[expose] noncomputable def gridMap {n : ℕ} (a : Vertex n) (x : Plane) : Plane :=
  ((3 : ℝ) ^ n)⁻¹ • (x + WithLp.toLp 2 ![(a.val.1.val : ℝ), (a.val.2.val : ℝ)])

@[simp] theorem gridMap_apply_zeroCoord {n : ℕ} (a : Vertex n) (x : Plane) :
    gridMap a x 0 = (x 0 + a.val.1.val) / (3 : ℝ) ^ n := by
  change ((3 : ℝ) ^ n)⁻¹ * (x 0 + a.val.1.val) = _
  ring

@[simp] theorem gridMap_apply_oneCoord {n : ℕ} (a : Vertex n) (x : Plane) :
    gridMap a x 1 = (x 1 + a.val.2.val) / (3 : ℝ) ^ n := by
  change ((3 : ℝ) ^ n)⁻¹ * (x 1 + a.val.2.val) = _
  ring

theorem gridMap_depth_zero (a : Vertex 0) : gridMap a = id := by
  funext x
  apply PiLp.ext
  intro j
  fin_cases j
  · change gridMap a x 0 = x 0
    simp
  · change gridMap a x 1 = x 1
    simp

theorem gridMap_childVertex {n : ℕ} (a : Vertex n) (d : Vertex 1) :
    gridMap (childVertex a d) = gridMap a ∘ similarity (vertexDigit d) := by
  funext x
  apply PiLp.ext
  intro j
  fin_cases j
  · change gridMap (childVertex a d) x 0 = gridMap a (similarity (vertexDigit d) x) 0
    simp only [gridMap_apply_zeroCoord, childVertex, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      pow_succ]
    change (x 0 + (3 * a.val.1.val + d.val.1.val)) / ((3 : ℝ) ^ n * 3) =
      ((1 / 3 : ℝ) * (x 0 + d.val.1.val) + a.val.1.val) / (3 : ℝ) ^ n
    field_simp
    ring
  · change gridMap (childVertex a d) x 1 = gridMap a (similarity (vertexDigit d) x) 1
    simp only [gridMap_apply_oneCoord, childVertex, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat,
      pow_succ]
    change (x 1 + (3 * a.val.2.val + d.val.2.val)) / ((3 : ℝ) ^ n * 3) =
      ((1 / 3 : ℝ) * (x 1 + d.val.2.val) + a.val.2.val) / (3 : ℝ) ^ n
    field_simp
    ring

/-- Union of images under the depth-`n` retained similarities. -/
@[expose] def gridUnion (n : ℕ) (A : Set Plane) : Set Plane :=
  ⋃ a : Vertex n, gridMap a '' A

@[simp] theorem gridUnion_zero (A : Set Plane) : gridUnion 0 A = A := by
  ext x
  constructor
  · rintro hx
    obtain ⟨a, ha⟩ := mem_iUnion.mp hx
    simpa [gridMap_depth_zero] using ha
  · intro hx
    exact mem_iUnion.mpr ⟨cornerVertex 0, by simpa [gridMap_depth_zero] using hx⟩

theorem gridUnion_succ (n : ℕ) (A : Set Plane) :
    gridUnion (n + 1) A = gridUnion n (retainedUnion A) := by
  ext x
  constructor
  · intro hx
    obtain ⟨v, y, hy, rfl⟩ := mem_iUnion.mp hx
    rw [← childVertex_parent_finalDigit v, gridMap_childVertex]
    exact mem_iUnion.mpr ⟨parentVertex v, mem_image_of_mem _ (mem_iUnion.mpr
      ⟨vertexDigit (finalDigit v), mem_image_of_mem _ hy⟩)⟩
  · intro hx
    obtain ⟨a, y, hy, rfl⟩ := mem_iUnion.mp hx
    obtain ⟨d, z, hz, rfl⟩ := mem_iUnion.mp hy
    refine mem_iUnion.mpr ⟨childVertex a (digitVertex d), z, hz, ?_⟩
    rw [gridMap_childVertex, vertexDigit_digitVertex]
    rfl

theorem stage_add_eq_gridUnion (n k : ℕ) :
    stage (n + k) = gridUnion n (stage k) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [gridUnion_succ, show retainedUnion (stage k) = stage (k + 1) from rfl, ← ih]
    congr 1
    omega

/-- The closed square underlying a retained cell. -/
@[expose] def gridSquare {n : ℕ} (a : Vertex n) : Set Plane := gridMap a '' stage 0

/-- The copy of the carpet in a retained square. -/
@[expose] def gridCell {n : ℕ} (a : Vertex n) : Set Plane := gridMap a '' carpet

theorem stage_eq_iUnion_gridSquare (n : ℕ) : stage n = ⋃ a : Vertex n, gridSquare a := by
  change stage n = gridUnion n (stage 0)
  simpa only [Nat.add_zero] using stage_add_eq_gridUnion n 0

theorem carpet_eq_iUnion_gridCell (n : ℕ) : carpet = ⋃ a : Vertex n, gridCell a := by
  change carpet = gridUnion n carpet
  induction n with
  | zero => rw [gridUnion_zero]
  | succ n ih => rwa [gridUnion_succ, retainedUnion_carpet]

/-- The horizontal and vertical integer indices of a retained square. -/
@[expose] def gridIndex {n : ℕ} (a : Vertex n) : Fin 2 → ℕ :=
  ![a.val.1.val, a.val.2.val]

theorem gridMap_apply {n : ℕ} (a : Vertex n) (x : Plane) (j : Fin 2) :
    gridMap a x j = (x j + gridIndex a j) / (3 : ℝ) ^ n := by
  fin_cases j
  · exact gridMap_apply_zeroCoord a x
  · exact gridMap_apply_oneCoord a x

theorem continuous_gridMap {n : ℕ} (a : Vertex n) : Continuous (gridMap a) := by
  unfold gridMap
  have h : Continuous (fun x : Plane ↦ x) := continuous_id
  have hc : Continuous (fun _ : Plane ↦
      (WithLp.toLp 2 ![(a.val.1.val : ℝ), (a.val.2.val : ℝ)] : Plane)) := continuous_const
  exact (h.add hc).const_smul (((3 : ℝ) ^ n)⁻¹)

theorem dist_gridMap {n : ℕ} (a : Vertex n) (x y : Plane) :
    dist (gridMap a x) (gridMap a y) = ((3 : ℝ) ^ n)⁻¹ * dist x y := by
  rw [gridMap, gridMap, dist_eq_norm, ← smul_sub, add_sub_add_right_eq_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by positivity), ← dist_eq_norm]

theorem isCompact_gridCell {n : ℕ} (a : Vertex n) : IsCompact (gridCell a) :=
  isCompact_carpet.image (continuous_gridMap a)

theorem gridCell_child_subset {n : ℕ} (a : Vertex n) (d : Vertex 1) :
    gridCell (childVertex a d) ⊆ gridCell a := by
  rintro x ⟨y, hy, rfl⟩
  rw [gridMap_childVertex]
  have hm : similarity (vertexDigit d) y ∈ retainedUnion carpet :=
    mem_iUnion.mpr ⟨vertexDigit d, mem_image_of_mem _ hy⟩
  rw [retainedUnion_carpet] at hm
  exact mem_image_of_mem _ hm

theorem mem_gridSquare_iff {n : ℕ} {a : Vertex n} {x : Plane} :
    x ∈ gridSquare a ↔ ∀ j : Fin 2,
      (gridIndex a j : ℝ) ≤ (3 : ℝ) ^ n * x j ∧
      (3 : ℝ) ^ n * x j ≤ (gridIndex a j : ℝ) + 1 := by
  have hp : (0 : ℝ) < 3 ^ n := by positivity
  constructor
  · rintro ⟨y, hy, rfl⟩ j
    rw [gridMap_apply, mul_div_cancel₀ _ (ne_of_gt hp)]
    exact ⟨by linarith [(hy j).1], by linarith [(hy j).2]⟩
  · intro hx
    let y : Plane := WithLp.toLp 2 (fun j ↦ 3 ^ n * x j - gridIndex a j)
    refine ⟨y, ?_, ?_⟩
    · intro j
      obtain ⟨hl, hu⟩ := hx j
      change (3 : ℝ) ^ n * x j - (gridIndex a j : ℝ) ∈ Icc 0 1
      exact ⟨by linarith, by linarith⟩
    · apply PiLp.ext
      intro j
      rw [gridMap_apply, div_eq_iff (ne_of_gt hp)]
      change (3 : ℝ) ^ n * x j - gridIndex a j + gridIndex a j = x j * 3 ^ n
      ring

theorem gridCell_subset_gridSquare {n : ℕ} (a : Vertex n) :
    gridCell a ⊆ gridSquare a :=
  image_mono (iInter_subset stage 0)

/-- The perimeter of the closed square underlying a retained cell. -/
@[expose] def gridPerimeter {n : ℕ} (a : Vertex n) : Set Plane :=
  gridMap a '' outerPerimeter

theorem gridPerimeter_subset_gridCell {n : ℕ} (a : Vertex n) :
    gridPerimeter a ⊆ gridCell a :=
  image_mono outerPerimeter_subset_carpet

theorem mem_gridPerimeter_iff {n : ℕ} {a : Vertex n} {x : Plane} :
    x ∈ gridPerimeter a ↔ x ∈ gridSquare a ∧ ∃ j : Fin 2,
      (3 : ℝ) ^ n * x j = gridIndex a j ∨
      (3 : ℝ) ^ n * x j = (gridIndex a j : ℝ) + 1 := by
  have hscale (y : Plane) (j : Fin 2) :
      (3 : ℝ) ^ n * gridMap a y j = y j + gridIndex a j := by
    rw [gridMap_apply, mul_div_cancel₀ _ (by positivity)]
  constructor
  · rintro ⟨y, ⟨hy, j, hj⟩, rfl⟩
    refine ⟨mem_image_of_mem _ hy, j, ?_⟩
    rw [hscale]
    rcases hj with hj | hj
    · left
      linarith
    · right
      linarith
  · rintro ⟨⟨y, hy, rfl⟩, j, hj⟩
    refine ⟨y, ⟨hy, j, ?_⟩, rfl⟩
    rw [hscale] at hj
    rcases hj with hj | hj
    · left
      linarith
    · right
      linarith

private theorem gridIndex_injective {n : ℕ} : Injective (@gridIndex n) := by
  intro a b h
  exact Subtype.ext (Prod.ext (Fin.ext (congrFun h 0)) (Fin.ext (congrFun h 1)))

private theorem gridIndex_le_succ_of_common {n : ℕ} {a b : Vertex n} {x : Plane}
    (ha : x ∈ gridSquare a) (hb : x ∈ gridSquare b) (j : Fin 2) :
    gridIndex a j ≤ gridIndex b j + 1 := by
  have h := (mem_gridSquare_iff.mp ha j).1.trans (mem_gridSquare_iff.mp hb j).2
  exact_mod_cast h

/-- The two index parities partition one level into four families of
pairwise disjoint closed squares. -/
@[expose] def gridCellColor {n : ℕ} (a : Vertex n) : Fin 2 × Fin 2 :=
  (⟨gridIndex a 0 % 2, Nat.mod_lt _ (by decide)⟩,
    ⟨gridIndex a 1 % 2, Nat.mod_lt _ (by decide)⟩)

theorem disjoint_gridSquare_of_same_color {n : ℕ} {a b : Vertex n} (hne : a ≠ b)
    (hc : gridCellColor a = gridCellColor b) : Disjoint (gridSquare a) (gridSquare b) := by
  refine Set.disjoint_left.mpr fun x ha hb ↦ hne (gridIndex_injective (funext fun j ↦ ?_))
  have hab := gridIndex_le_succ_of_common ha hb j
  have hba := gridIndex_le_succ_of_common hb ha j
  have hp : gridIndex a j % 2 = gridIndex b j % 2 := by
    fin_cases j
    · exact congrArg (fun c : Fin 2 × Fin 2 ↦ c.1.val) hc
    · exact congrArg (fun c : Fin 2 × Fin 2 ↦ c.2.val) hc
  omega

private theorem scaledCoord_of_common_of_succ {n : ℕ} {a b : Vertex n} {x : Plane}
    (ha : x ∈ gridSquare a) (hb : x ∈ gridSquare b) (j : Fin 2)
    (h : gridIndex b j = gridIndex a j + 1) :
    (3 : ℝ) ^ n * x j = (gridIndex b j : ℝ) := by
  have h' : (gridIndex b j : ℝ) = (gridIndex a j : ℝ) + 1 := by exact_mod_cast h
  exact le_antisymm (h' ▸ (mem_gridSquare_iff.mp ha j).2) (mem_gridSquare_iff.mp hb j).1

/-- Every common point of distinct retained squares is on both perimeters. -/
theorem gridSquare_inter_subset_gridPerimeter {n : ℕ} {a b : Vertex n} (hab : a ≠ b) :
    gridSquare a ∩ gridSquare b ⊆ gridPerimeter a := by
  rintro x ⟨ha, hb⟩
  have hne : ∃ j : Fin 2, gridIndex a j ≠ gridIndex b j := by
    by_contra! h
    exact hab (gridIndex_injective (funext h))
  obtain ⟨j, hne⟩ := hne
  have h₁ := gridIndex_le_succ_of_common ha hb j
  have h₂ := gridIndex_le_succ_of_common hb ha j
  refine mem_gridPerimeter_iff.mpr ⟨ha, j, ?_⟩
  obtain h | h : gridIndex a j = gridIndex b j + 1 ∨
      gridIndex b j = gridIndex a j + 1 := by omega
  · exact Or.inl (scaledCoord_of_common_of_succ hb ha j h)
  · have h' : (gridIndex b j : ℝ) = (gridIndex a j : ℝ) + 1 := by exact_mod_cast h
    exact Or.inr ((scaledCoord_of_common_of_succ ha hb j h).trans h')

theorem gridCell_inter_eq_gridSquare_inter {n : ℕ} {a b : Vertex n} (hab : a ≠ b) :
    gridCell a ∩ gridCell b = gridSquare a ∩ gridSquare b := by
  apply Subset.antisymm
  · exact inter_subset_inter (gridCell_subset_gridSquare a) (gridCell_subset_gridSquare b)
  · rintro x hx
    exact ⟨gridPerimeter_subset_gridCell a (gridSquare_inter_subset_gridPerimeter hab hx),
      gridPerimeter_subset_gridCell b
        (gridSquare_inter_subset_gridPerimeter hab.symm ⟨hx.2, hx.1⟩)⟩

theorem gridCell_eq_carpet_inter_gridSquare {n : ℕ} (a : Vertex n) :
    gridCell a = carpet ∩ gridSquare a := by
  apply Subset.antisymm
  · intro x hx
    exact ⟨by rw [carpet_eq_iUnion_gridCell n]; exact mem_iUnion.mpr ⟨a, hx⟩,
      gridCell_subset_gridSquare a hx⟩
  · rintro x ⟨hcarpet, hSquare⟩
    rw [carpet_eq_iUnion_gridCell n] at hcarpet
    obtain ⟨b, hb⟩ := mem_iUnion.mp hcarpet
    by_cases hab : a = b
    · exact hab.symm ▸ hb
    · exact gridPerimeter_subset_gridCell a
        (gridSquare_inter_subset_gridPerimeter hab ⟨hSquare, gridCell_subset_gridSquare b hb⟩)

theorem gridSquare_inter_nonempty_iff {n : ℕ} (a b : Vertex n) :
    (gridSquare a ∩ gridSquare b).Nonempty ↔
      ∀ j : Fin 2, gridIndex a j ≤ gridIndex b j + 1 ∧ gridIndex b j ≤ gridIndex a j + 1 := by
  constructor
  · rintro ⟨x, ha, hb⟩ j
    exact ⟨gridIndex_le_succ_of_common ha hb j, gridIndex_le_succ_of_common hb ha j⟩
  · intro h
    let z : Plane := WithLp.toLp 2
      (fun j ↦ (max (gridIndex a j : ℝ) (gridIndex b j : ℝ)) / 3 ^ n)
    have hscale (j : Fin 2) :
        (3 : ℝ) ^ n * z j = max (gridIndex a j : ℝ) (gridIndex b j : ℝ) := by
      exact mul_div_cancel₀ _ (by positivity)
    refine ⟨z, mem_gridSquare_iff.mpr (fun j ↦ ?_), mem_gridSquare_iff.mpr (fun j ↦ ?_)⟩
    · rw [hscale]
      have h' : (gridIndex b j : ℝ) ≤ (gridIndex a j : ℝ) + 1 := by exact_mod_cast (h j).2
      exact ⟨le_max_left _ _, max_le (by linarith) h'⟩
    · rw [hscale]
      have h' : (gridIndex a j : ℝ) ≤ (gridIndex b j : ℝ) + 1 := by exact_mod_cast (h j).1
      exact ⟨le_max_right _ _, max_le h' (by linarith)⟩

private theorem eq_coord_of_common_of_ne {n : ℕ} {a b : Vertex n} {x y : Plane}
    (hx : x ∈ gridSquare a ∩ gridSquare b) (hy : y ∈ gridSquare a ∩ gridSquare b)
    (j : Fin 2) (hne : gridIndex a j ≠ gridIndex b j) : x j = y j := by
  have h₁ := gridIndex_le_succ_of_common hx.1 hx.2 j
  have h₂ := gridIndex_le_succ_of_common hx.2 hx.1 j
  have hn : (3 : ℝ) ^ n ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  obtain h | h : gridIndex a j = gridIndex b j + 1 ∨
      gridIndex b j = gridIndex a j + 1 := by omega
  · exact (scaledCoord_of_common_of_succ hx.2 hx.1 j h).trans
      (scaledCoord_of_common_of_succ hy.2 hy.1 j h).symm
  · exact (scaledCoord_of_common_of_succ hx.1 hx.2 j h).trans
      (scaledCoord_of_common_of_succ hy.1 hy.2 j h).symm

private theorem sideGraph_adj_of_two_common {n : ℕ} {a b : Vertex n} (hab : a ≠ b)
    {x y : Plane} (hx : x ∈ gridSquare a ∩ gridSquare b)
    (hy : y ∈ gridSquare a ∩ gridSquare b) (hxy : x ≠ y) : (sideGraph n).Adj a b := by
  have excludeBoth : gridIndex a 0 = gridIndex b 0 ∨ gridIndex a 1 = gridIndex b 1 := by
    by_contra! h
    apply hxy
    apply PiLp.ext
    intro j
    fin_cases j
    · exact eq_coord_of_common_of_ne hx hy 0 h.1
    · exact eq_coord_of_common_of_ne hx hy 1 h.2
  have h₀₁ : a.val.1.val ≤ b.val.1.val + 1 :=
    gridIndex_le_succ_of_common hx.1 hx.2 0
  have h₀₂ : b.val.1.val ≤ a.val.1.val + 1 :=
    gridIndex_le_succ_of_common hx.2 hx.1 0
  have h₁₁ : a.val.2.val ≤ b.val.2.val + 1 :=
    gridIndex_le_succ_of_common hx.1 hx.2 1
  have h₁₂ : b.val.2.val ≤ a.val.2.val + 1 :=
    gridIndex_le_succ_of_common hx.2 hx.1 1
  change IsSideEdge a b ∨ IsSideEdge b a
  rcases excludeBoth with h | h
  · change a.val.1.val = b.val.1.val at h
    have hne : a.val.2.val ≠ b.val.2.val :=
      fun h' ↦ hab (Subtype.ext (Prod.ext (Fin.ext h) (Fin.ext h')))
    obtain h' | h' : b.val.2.val = a.val.2.val + 1 ∨ a.val.2.val = b.val.2.val + 1 := by omega
    · exact Or.inl (Or.inr ⟨h', Fin.ext h.symm⟩)
    · exact Or.inr (Or.inr ⟨h', Fin.ext h⟩)
  · change a.val.2.val = b.val.2.val at h
    have hne : a.val.1.val ≠ b.val.1.val :=
      fun h' ↦ hab (Subtype.ext (Prod.ext (Fin.ext h') (Fin.ext h)))
    obtain h' | h' : b.val.1.val = a.val.1.val + 1 ∨ a.val.1.val = b.val.1.val + 1 := by omega
    · exact Or.inl (Or.inl ⟨h', Fin.ext h.symm⟩)
    · exact Or.inr (Or.inl ⟨h', Fin.ext h⟩)

private theorem common_points_of_step {n : ℕ} {a b : Vertex n} {i j : Fin 2}
    (hij : i ≠ j) (hstep : gridIndex b i = gridIndex a i + 1)
    (hsame : gridIndex b j = gridIndex a j) :
    ∃ x ∈ gridSquare a ∩ gridSquare b, ∃ y ∈ gridSquare a ∩ gridSquare b, x ≠ y := by
  let z (t : ℝ) : Plane := WithLp.toLp 2
    (fun k ↦ (if k = i then (gridIndex b i : ℝ) else gridIndex a j + t) / 3 ^ n)
  have hscale (t : ℝ) (k : Fin 2) :
      (3 : ℝ) ^ n * z t k =
        if k = i then (gridIndex b i : ℝ) else gridIndex a j + t := by
    change (3 : ℝ) ^ n *
      ((if k = i then (gridIndex b i : ℝ) else gridIndex a j + t) / 3 ^ n) = _
    rw [mul_div_cancel₀ _ (by positivity)]
  have hstep' : (gridIndex b i : ℝ) = (gridIndex a i : ℝ) + 1 := by exact_mod_cast hstep
  have hin (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      z t ∈ gridSquare a ∩ gridSquare b := by
    have bounds (k : Fin 2) :
        ((gridIndex a k : ℝ) ≤ (3 : ℝ) ^ n * z t k ∧
          (3 : ℝ) ^ n * z t k ≤ (gridIndex a k : ℝ) + 1) ∧
        ((gridIndex b k : ℝ) ≤ (3 : ℝ) ^ n * z t k ∧
          (3 : ℝ) ^ n * z t k ≤ (gridIndex b k : ℝ) + 1) := by
      rw [hscale]
      by_cases hk : k = i
      · subst k
        rw [ite_eq_left rfl]
        exact ⟨⟨by linarith, hstep'.le⟩, le_rfl, by linarith⟩
      · have hk' : k = j := by
          fin_cases k <;> fin_cases i <;> fin_cases j <;> simp_all
        subst k
        rw [ite_eq_right hij.symm, hsame]
        exact ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩,
          by linarith [ht.1], by linarith [ht.2]⟩
    exact ⟨mem_gridSquare_iff.mpr (fun k ↦ (bounds k).1),
      mem_gridSquare_iff.mpr (fun k ↦ (bounds k).2)⟩
  refine ⟨z 0, hin 0 (by norm_num), z 1, hin 1 (by norm_num), ?_⟩
  intro h
  have he := congrArg (fun x : Plane ↦ (3 : ℝ) ^ n * x j) h
  change (3 : ℝ) ^ n * z 0 j = (3 : ℝ) ^ n * z 1 j at he
  simp only [hscale, ite_eq_right hij.symm] at he
  linarith

private theorem common_points_of_sideEdge {n : ℕ} {a b : Vertex n} (h : IsSideEdge a b) :
    ∃ x ∈ gridSquare a ∩ gridSquare b, ∃ y ∈ gridSquare a ∩ gridSquare b, x ≠ y := by
  rcases h with ⟨hstep, hsame⟩ | ⟨hstep, hsame⟩
  · exact common_points_of_step (i := 0) (j := 1) (by decide)
      hstep (congrArg Fin.val hsame)
  · exact common_points_of_step (i := 1) (j := 0) (by decide)
      hstep (congrArg Fin.val hsame)

/-- Two distinct retained cells are side neighbors exactly when they have at least
two points in common. This identifies the side graph with the graph in
Murugan–Shimizu, Proposition 10.8(ii). -/
theorem sideGraph_adj_iff_two_common_points {n : ℕ} {a b : Vertex n} (hab : a ≠ b) :
    (sideGraph n).Adj a b ↔
      ∃ x ∈ gridCell a ∩ gridCell b, ∃ y ∈ gridCell a ∩ gridCell b, x ≠ y := by
  rw [gridCell_inter_eq_gridSquare_inter hab]
  constructor
  · intro h
    rcases (show IsSideEdge a b ∨ IsSideEdge b a from h) with h | h
    · exact common_points_of_sideEdge h
    · rw [inter_comm]
      exact common_points_of_sideEdge h
  · rintro ⟨x, hx, y, hy, hxy⟩
    exact sideGraph_adj_of_two_common hab hx hy hxy

/-- The midpoint of the shared side, on a positively oriented edge. -/
@[expose] noncomputable def gridSideMidpoint {n : ℕ} (e : Vertex n × Vertex n) : Plane :=
  if e.1.val.2 = e.2.val.2 then gridMap e.1 (WithLp.toLp 2 ![(1 : ℝ), (1 / 2 : ℝ)])
  else gridMap e.1 (WithLp.toLp 2 ![(1 / 2 : ℝ), (1 : ℝ)])

theorem gridSideMidpoint_mem_cells {n : ℕ} {e : Vertex n × Vertex n} (he : e ∈ edges n) :
    gridSideMidpoint e ∈ gridCell e.1 ∩ gridCell e.2 := by
  have hAdj : (sideGraph n).Adj e.1 e.2 := Or.inl (Finset.mem_filter.mp he).2
  rw [gridCell_inter_eq_gridSquare_inter hAdj.ne]
  have hscale (q : Plane) (j : Fin 2) :
      (3 : ℝ) ^ n * gridMap e.1 q j = q j + gridIndex e.1 j := by
    rw [gridMap_apply, mul_div_cancel₀ _ (by positivity)]
  rcases (Finset.mem_filter.mp he).2 with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · rw [gridSideMidpoint, ite_eq_left hy.symm]
    let q : Plane := WithLp.toLp 2 ![(1 : ℝ), (1 / 2 : ℝ)]
    refine ⟨mem_image_of_mem _ (fun j ↦ ?_), mem_gridSquare_iff.mpr (fun j ↦ ?_)⟩
    · fin_cases j <;> change _ ∈ Icc (0 : ℝ) 1 <;> norm_num
    · change (gridIndex e.2 j : ℝ) ≤ (3 : ℝ) ^ n * gridMap e.1 q j ∧
        (3 : ℝ) ^ n * gridMap e.1 q j ≤ (gridIndex e.2 j : ℝ) + 1
      rw [hscale]
      fin_cases j
      · have hr : (e.2.val.1.val : ℝ) = (e.1.val.1.val : ℝ) + 1 := by exact_mod_cast hx
        change (e.2.val.1.val : ℝ) ≤ 1 + e.1.val.1.val ∧
          1 + (e.1.val.1.val : ℝ) ≤ (e.2.val.1.val : ℝ) + 1
        exact ⟨by linarith, by linarith⟩
      · change (e.2.val.2.val : ℝ) ≤ 1 / 2 + e.1.val.2.val ∧
          1 / 2 + (e.1.val.2.val : ℝ) ≤ (e.2.val.2.val : ℝ) + 1
        rw [hy]
        exact ⟨by linarith, by linarith⟩
  · have hne : e.1.val.2 ≠ e.2.val.2 := by
      intro h
      have h' := congrArg Fin.val h
      omega
    rw [gridSideMidpoint, ite_eq_right hne]
    let q : Plane := WithLp.toLp 2 ![(1 / 2 : ℝ), (1 : ℝ)]
    refine ⟨mem_image_of_mem _ (fun j ↦ ?_), mem_gridSquare_iff.mpr (fun j ↦ ?_)⟩
    · fin_cases j <;> change _ ∈ Icc (0 : ℝ) 1 <;> norm_num
    · change (gridIndex e.2 j : ℝ) ≤ (3 : ℝ) ^ n * gridMap e.1 q j ∧
        (3 : ℝ) ^ n * gridMap e.1 q j ≤ (gridIndex e.2 j : ℝ) + 1
      rw [hscale]
      fin_cases j
      · change (e.2.val.1.val : ℝ) ≤ 1 / 2 + e.1.val.1.val ∧
          1 / 2 + (e.1.val.1.val : ℝ) ≤ (e.2.val.1.val : ℝ) + 1
        rw [hx]
        exact ⟨by linarith, by linarith⟩
      · have hr : (e.2.val.2.val : ℝ) = (e.1.val.2.val : ℝ) + 1 := by exact_mod_cast hy
        change (e.2.val.2.val : ℝ) ≤ 1 + e.1.val.2.val ∧
          1 + (e.1.val.2.val : ℝ) ≤ (e.2.val.2.val : ℝ) + 1
        exact ⟨by linarith, by linarith⟩

/-- The canonical point of the carpet carrying the energy of an edge. -/
@[expose] noncomputable def edgeMidpointInCarpet {n : ℕ} (e : ↥(edges n)) : Carpet :=
  ⟨gridSideMidpoint e.val, by
    have h := (gridSideMidpoint_mem_cells e.property).1
    rw [gridCell_eq_carpet_inter_gridSquare] at h
    exact h.1⟩

theorem edgeMidpointInCarpet_mem_cells {n : ℕ} (e : ↥(edges n)) :
    (edgeMidpointInCarpet e).val ∈ gridCell e.val.1 ∩ gridCell e.val.2 :=
  gridSideMidpoint_mem_cells e.property

theorem edgeMidpointInCarpet_val {n : ℕ} (e : ↥(edges n)) :
    (edgeMidpointInCarpet e).val = gridSideMidpoint e.val := rfl

private theorem bottom_perimeter_point (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    (WithLp.toLp 2 ![t, (0 : ℝ)] : Plane) ∈ outerPerimeter := by
  refine ⟨?_, 1, Or.inl rfl⟩
  intro j
  fin_cases j
  · exact ht
  · exact ⟨le_rfl, zero_le_one⟩

/-- The left network electrode consists of the cells meeting the left side. -/
theorem gridCell_meets_left_iff {n : ℕ} (a : Vertex n) :
    (∃ x ∈ gridCell a, x 0 = 0) ↔ a.val.1.val = 0 := by
  constructor
  · rintro ⟨x, hx, hx0⟩
    have h : (a.val.1.val : ℝ) ≤ (3 : ℝ) ^ n * x 0 :=
      (mem_gridSquare_iff.mp (gridCell_subset_gridSquare a hx) 0).1
    rw [hx0, mul_zero] at h
    exact_mod_cast le_antisymm h (Nat.cast_nonneg _)
  · intro ha
    let z : Plane := WithLp.toLp 2 ![(0 : ℝ), (0 : ℝ)]
    refine ⟨gridMap a z, mem_image_of_mem _
      (outerPerimeter_subset_carpet (bottom_perimeter_point 0 ⟨le_rfl, zero_le_one⟩)), ?_⟩
    rw [gridMap_apply_zeroCoord, ha]
    change (0 + (0 : ℕ) : ℝ) / 3 ^ n = 0
    simp

/-- The right network electrode consists of the cells meeting the right side. -/
theorem gridCell_meets_right_iff {n : ℕ} (a : Vertex n) :
    (∃ x ∈ gridCell a, x 0 = 1) ↔ a.val.1.val + 1 = 3 ^ n := by
  constructor
  · rintro ⟨x, hx, hx0⟩
    have h : (3 : ℝ) ^ n * x 0 ≤ (a.val.1.val : ℝ) + 1 :=
      (mem_gridSquare_iff.mp (gridCell_subset_gridSquare a hx) 0).2
    rw [hx0, mul_one] at h
    have h' : (3 : ℕ) ^ n ≤ a.val.1.val + 1 := by exact_mod_cast h
    exact le_antisymm (Nat.succ_le_of_lt a.val.1.isLt) h'
  · intro ha
    let z : Plane := WithLp.toLp 2 ![(1 : ℝ), (0 : ℝ)]
    refine ⟨gridMap a z, mem_image_of_mem _
      (outerPerimeter_subset_carpet (bottom_perimeter_point 1 ⟨zero_le_one, le_rfl⟩)), ?_⟩
    rw [gridMap_apply_zeroCoord]
    change (1 + (a.val.1.val : ℝ)) / 3 ^ n = 1
    rw [add_comm]
    have h : (a.val.1.val : ℝ) + 1 = (3 : ℝ) ^ n := by exact_mod_cast ha
    rw [h, div_self (by positivity)]

end AttainmentCarpet
