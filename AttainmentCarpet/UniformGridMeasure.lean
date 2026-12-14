module

public import AttainmentCarpet.CellCounting
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Uniform atomic measures on retained cells

Each depth-`n` cell carries one atom of weight `8⁻ⁿ`. A prescribed
coarse prefix receives exactly one coarse cell's weight from its fine
descendants.
-/

public section

open Function MeasureTheory Set
open scoped BigOperators ENNReal

namespace AttainmentCarpet

local instance : MeasurableSpace Carpet := borel Carpet

/-- The origin belongs to the standard carpet. -/
def carpetOrigin : Carpet := ⟨0, outerPerimeter_subset_carpet
  ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, ⟨0, Or.inl rfl⟩⟩⟩

/-- The sample point at the lower left of a retained square. -/
@[expose] noncomputable def gridSample {n : ℕ} (a : Vertex n) : Carpet :=
  gridMapOnCarpet a carpetOrigin

theorem gridSample_subcellVertex_mem {k m : ℕ} (a : Vertex k) (b : Vertex m) :
    gridSample (subcellVertex a b) ∈ gridCellInCarpet a := by
  have h : gridSample (subcellVertex a b) = gridMapOnCarpet a (gridSample b) := by
    apply Subtype.ext
    exact gridMap_subcellVertex a b carpetOrigin.val
  rw [h, ← range_gridMapOnCarpet]
  exact mem_range_self _

/-- The mass assigned to a single retained square at level `n`. -/
@[expose] noncomputable def gridCellWeight (n : ℕ) : ℝ := ((8 : ℝ) ^ n)⁻¹

theorem gridCellWeight_pos (n : ℕ) : 0 < gridCellWeight n := by
  unfold gridCellWeight
  positivity

private theorem gridCellWeight_mul_descendants (k m : ℕ) :
    (8 : ℝ) ^ m * gridCellWeight (k + m) = gridCellWeight k := by
  unfold gridCellWeight
  rw [pow_add]
  field_simp

/-- Put equal mass at the lower left sample point of each retained square. -/
@[expose] noncomputable def uniformGridMeasure (n : ℕ) :
    Measure Carpet := Measure.sum (fun a : Vertex n ↦
      ENNReal.ofReal (gridCellWeight n) • Measure.dirac (gridSample a))

theorem uniformGridMeasure_apply (n : ℕ) {V : Set Carpet}
    (hV : MeasurableSet V) :
    uniformGridMeasure n V =
      ENNReal.ofReal (by classical exact ∑ a : Vertex n, if gridSample a ∈ V then gridCellWeight n else 0) := by
  classical
  rw [uniformGridMeasure, Measure.sum_apply _ hV, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ by
      by_cases h : gridSample a ∈ V <;> simp [h, (gridCellWeight_pos n).le])]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hV]
  by_cases h : gridSample a ∈ V <;> simp [h]

theorem uniformGridMeasure_univ (n : ℕ) :
    uniformGridMeasure n univ = 1 := by
  rw [uniformGridMeasure_apply n MeasurableSet.univ]
  simp only [mem_univ, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_vertex,
    Nat.cast_pow, Nat.cast_ofNat, gridCellWeight, mul_inv_cancel₀ (by positivity : (8 : ℝ) ^ n ≠ 0),
    ENNReal.ofReal_one]

/-- The atomic measures are probability measures, regarded as finite measures. -/
@[expose] noncomputable def uniformGridFiniteMeasure (n : ℕ) :
    FiniteMeasure Carpet :=
  ⟨uniformGridMeasure n, ⟨by rw [uniformGridMeasure_univ]; exact ENNReal.one_lt_top⟩⟩

@[simp] theorem uniformGridFiniteMeasure_mass (n : ℕ) :
    (uniformGridFiniteMeasure n).mass = 1 := by
  change (uniformGridMeasure n univ).toNNReal = 1
  rw [uniformGridMeasure_univ, ENNReal.toNNReal_one]

private theorem sum_gridCellWeight_prefix {k m : ℕ} (s : Finset (Vertex k)) :
    (∑ p : Vertex k × Vertex m, if p.1 ∈ s then gridCellWeight (k + m) else 0) =
      (s.card : ℝ) * gridCellWeight k := by
  rw [Fintype.sum_prod_type]
  have hweight (a : Vertex k) : (∑ _ : Vertex m, if a ∈ s then gridCellWeight (k + m) else 0) =
      if a ∈ s then gridCellWeight k else 0 := by
    by_cases h : a ∈ s
    · simp only [h, ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_vertex,
        Nat.cast_pow, Nat.cast_ofNat, gridCellWeight_mul_descendants]
    · simp [h]
  simp only [hweight, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]

theorem uniformGridMeasure_le_prefix_mass {k m : ℕ} {V : Set Carpet}
    (hV : MeasurableSet V) (s : Finset (Vertex k))
    (hcover : ∀ a : Vertex k, ∀ b : Vertex m, gridSample (subcellVertex a b) ∈ V → a ∈ s) :
    uniformGridMeasure (k + m) V ≤ ENNReal.ofReal ((s.card : ℝ) * gridCellWeight k) := by
  classical
  rw [uniformGridMeasure_apply _ hV, ← sum_gridCellWeight_prefix (m := m) s]
  apply ENNReal.ofReal_le_ofReal
  rw [← (subcellVertexEquiv k m).sum_comp]
  simp_rw [subcellVertexEquiv_apply]
  apply Finset.sum_le_sum
  intro ab _
  by_cases h : gridSample (subcellVertex ab.1 ab.2) ∈ V
  · simp [h, hcover ab.1 ab.2 h]
  · simp only [h, ite_false]
    split_ifs <;> first | exact (gridCellWeight_pos _).le | exact le_rfl

theorem uniformGridMeasure_ge_cell_weight {k m : ℕ}
    (a : Vertex k) {V : Set Carpet} (hV : MeasurableSet V) (hcell : gridCellInCarpet a ⊆ V) :
    ENNReal.ofReal (gridCellWeight k) ≤ uniformGridMeasure (k + m) V := by
  classical
  rw [uniformGridMeasure_apply _ hV, ← show ((({a} : Finset (Vertex k)).card : ℝ) * gridCellWeight k)
      = gridCellWeight k by simp, ← sum_gridCellWeight_prefix (m := m) ({a} : Finset (Vertex k))]
  apply ENNReal.ofReal_le_ofReal
  rw [← (subcellVertexEquiv k m).sum_comp]
  simp_rw [subcellVertexEquiv_apply]
  apply Finset.sum_le_sum
  rintro ⟨b, c⟩ _
  by_cases he : b = a
  · subst b
    simp [hcell (gridSample_subcellVertex_mem a c)]
  · simp only [Finset.mem_singleton, he, ite_false]
    by_cases hv : gridSample (subcellVertex b c) ∈ V
    · simp [hv, (gridCellWeight_pos (k + m)).le]
    · simp [hv]

end AttainmentCarpet
