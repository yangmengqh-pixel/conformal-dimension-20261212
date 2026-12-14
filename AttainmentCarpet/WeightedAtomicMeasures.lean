module

public import AttainmentCarpet.WeightedScales
public import AttainmentCarpet.WeakMeasureComparison
public import AttainmentCarpet.UniformGridMeasure

/-!
# Atomic measures with consistent block masses

At each finite depth the cell weights to the chosen power sum to one.
The sum over any family of prefix cylinders is independent of the
remaining depth.
-/

public section

open Finset MeasureTheory Set
open scoped ENNReal BigOperators

namespace AttainmentCarpet

local instance : MeasurableSpace Carpet := borel Carpet

theorem sum_blockWeight_rpow {n : ℕ} {r : Vertex n → ℝ} (hr : ∀ i, 0 < r i ∧ r i < 1)
    {q : ℝ} (hq : (∑ i, r i ^ q) = 1) (k : ℕ) :
    (∑ u : BlockVertex n k, blockWeight r k u ^ q) = 1 := by
  induction k with
  | zero =>
    simp only [blockWeight,Real.one_rpow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]
    rw [card_vertex,Nat.zero_mul,pow_zero]
    norm_num
  | succ k ih =>
    rw [← Equiv.sum_comp (blockChildEquiv n k), Fintype.sum_prod_type]
    simp only [blockWeight_child]
    have h (u : BlockVertex n k) :
        (∑ d : Vertex n, (blockWeight r k u * r d) ^ q) = blockWeight r k u ^ q := by
      have he (d : Vertex n) : (blockWeight r k u * r d) ^ q =
          blockWeight r k u ^ q * r d ^ q :=
        Real.mul_rpow (blockWeight_pos_le_one hr k u).1.le (hr d).1.le
      simp_rw [he]
      rw [← Finset.mul_sum,hq,mul_one]
    rw [Finset.sum_congr rfl fun u _ ↦ h u,ih]

theorem sum_blockWeight_rpow_on_prefixes {n k l : ℕ} {r : Vertex n → ℝ}
    (hr : ∀ i, 0 < r i ∧ r i < 1) {q : ℝ} (hq : (∑ i, r i ^ q) = 1)
    (T : Finset (BlockVertex n k)) :
    (∑ u ∈ Finset.univ.filter (fun u : BlockVertex n (k+l) ↦ blockPrefix k l u ∈ T),
      blockWeight r (k+l) u ^ q) = ∑ a ∈ T, blockWeight r k a ^ q := by
  classical
  rw [Finset.sum_filter, ← Equiv.sum_comp (blockConcatEquiv n k l), Fintype.sum_prod_type]
  have hT : Finset.univ.filter (fun a ↦ a ∈ T) = T := by ext a; simp
  conv_rhs => rw [← hT, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  simp only [blockPrefix_concat,blockWeight_concat]
  by_cases ha : a ∈ T
  · simp only [ite_eq_left ha]
    have hh (v : BlockVertex n l) : (blockWeight r k a * blockWeight r l v) ^ q =
        blockWeight r k a ^ q * blockWeight r l v ^ q :=
      Real.mul_rpow (blockWeight_pos_le_one hr _ _).1.le (blockWeight_pos_le_one hr _ _).1.le
    simp_rw [hh]
    rw [← Finset.mul_sum,sum_blockWeight_rpow hr hq,mul_one]
  · simp [ha]

/-- The atomic representative lies in its own closed cell. -/
@[expose] noncomputable def blockAtom {n k : ℕ} (a : BlockVertex n k) : Carpet :=
  gridMapOnCarpet a carpetOrigin

theorem blockAtom_mem_gridCell {n k : ℕ} (a : BlockVertex n k) : blockAtom a ∈ gridCellInCarpet a :=
  range_gridMapOnCarpet a ▸ mem_range_self carpetOrigin

noncomputable def blockAtomsAt (n k : ℕ) (V : Set Carpet) : Finset (BlockVertex n k) := by
  classical
  exact Finset.univ.filter (fun u ↦ blockAtom u ∈ V)

/-- Put the full cylinder mass at the representative of each fine cell. -/
@[expose] noncomputable def blockAtomicMeasure {n : ℕ}
    (r : Vertex n → ℝ) (q : ℝ) (k : ℕ) : Measure Carpet :=
  Measure.sum (fun a : BlockVertex n k ↦
    ENNReal.ofReal (blockWeight r k a ^ q) • Measure.dirac (blockAtom a))

theorem blockAtomicMeasure_apply {n : ℕ}
    {r : Vertex n → ℝ} (hr : ∀ i, 0 < r i ∧ r i < 1)
    (q : ℝ) (k : ℕ) {V : Set Carpet} (hV : MeasurableSet V) :
    blockAtomicMeasure r q k V = ENNReal.ofReal
      (∑ a ∈ blockAtomsAt n k V, blockWeight r k a ^ q) := by
  classical
  rw [blockAtomicMeasure,Measure.sum_apply _ hV,tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ Real.rpow_nonneg (blockWeight_pos_le_one hr _ _).1.le _),
    blockAtomsAt,Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  rw [smul_apply,smul_eq_mul,Measure.dirac_apply' _ hV]
  by_cases ha : blockAtom a ∈ V <;> simp [ha]

theorem blockAtomicMeasure_univ {n : ℕ}
    {r : Vertex n → ℝ} (hr : ∀ i, 0 < r i ∧ r i < 1)
    {q : ℝ} (hq : (∑ i, r i ^ q) = 1) (k : ℕ) : blockAtomicMeasure r q k univ = 1 := by
  rw [blockAtomicMeasure_apply hr _ _ MeasurableSet.univ]
  simp only [blockAtomsAt,mem_univ,Finset.filter_true,sum_blockWeight_rpow hr hq,ENNReal.ofReal_one]

@[expose] noncomputable def blockAtomicFiniteMeasure {n : ℕ}
    {r : Vertex n → ℝ} (hr : ∀ i, 0 < r i ∧ r i < 1)
    {q : ℝ} (hq : (∑ i, r i ^ q) = 1) (k : ℕ) : FiniteMeasure Carpet :=
  ⟨blockAtomicMeasure r q k,⟨by rw [blockAtomicMeasure_univ hr hq]; exact ENNReal.one_lt_top⟩⟩

theorem blockAtomicFiniteMeasure_toMeasure {n : ℕ}
    {r : Vertex n → ℝ} (hr : ∀ i, 0 < r i ∧ r i < 1) {q : ℝ}
    (hq : (∑ i, r i ^ q) = 1) (k : ℕ) :
    (blockAtomicFiniteMeasure hr hq k : Measure Carpet) = blockAtomicMeasure r q k := rfl

theorem blockAtomicMeasure_le_of_prefixes {n k l : ℕ}
    {r : Vertex n → ℝ} (hr : ∀ i, 0 < r i ∧ r i < 1) {q : ℝ}
    (hq : (∑ i, r i ^ q) = 1) (T : Finset (BlockVertex n k)) {V : Set Carpet}
    (hV : MeasurableSet V) (h : ∀ u : BlockVertex n (k+l), blockAtom u ∈ V → blockPrefix k l u ∈ T) :
    blockAtomicMeasure r q (k+l) V ≤ ENNReal.ofReal (∑ a ∈ T, blockWeight r k a ^ q) := by
  classical
  rw [blockAtomicMeasure_apply hr _ _ hV,← sum_blockWeight_rpow_on_prefixes (l := l) hr hq T]
  apply ENNReal.ofReal_le_ofReal
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ ↦
    Real.rpow_nonneg (blockWeight_pos_le_one hr _ _).1.le _)
  intro u hu
  have hu' : blockAtom u ∈ V := (Finset.mem_filter.mp hu).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,h u hu'⟩

theorem blockWeight_le_blockAtomicMeasure_of_cell {n k l : ℕ}
    {r : Vertex n → ℝ} (hr : ∀ i, 0 < r i ∧ r i < 1) {q : ℝ}
    (hq : (∑ i, r i ^ q) = 1) (a : BlockVertex n k)
    (ha : MeasurableSet (gridCellInCarpet a)) :
    ENNReal.ofReal (blockWeight r k a ^ q) ≤ blockAtomicMeasure r q (k+l) (gridCellInCarpet a) := by
  classical
  have he := sum_blockWeight_rpow_on_prefixes (l := l) hr hq {a}
  rw [Finset.sum_singleton] at he
  rw [blockAtomicMeasure_apply hr _ _ ha,← he]
  apply ENNReal.ofReal_le_ofReal
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ ↦
    Real.rpow_nonneg (blockWeight_pos_le_one hr _ _).1.le _)
  intro u hu
  have hu' := Finset.mem_singleton.mp (Finset.mem_filter.mp hu).2
  have ht := gridCell_blockConcat_subset (blockPrefix k l u) (blockSuffix k l u)
  rw [blockConcat_prefix_suffix,hu'] at ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht (blockAtom_mem_gridCell u)⟩

end AttainmentCarpet
