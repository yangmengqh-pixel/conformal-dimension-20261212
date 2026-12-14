module

public import AttainmentCarpet.WeightedAtomicMeasures
public import AttainmentCarpet.EnergyNonSingularity
public import Mathlib.MeasureTheory.Measure.Portmanteau

/-!
# Realizing additive masses on retained cells

Approximate a prescribed distribution on cylinders by atomic probabilities.
A weak limit has each closed cell mass at least its cylinder mass.
For open sets, the total mass of cylinders whose cells meet the set
gives an upper bound, including at common boundaries.
-/

public section

noncomputable section

open Set Filter MeasureTheory Classical
open scoped ENNReal BigOperators Topology

namespace AttainmentCarpet

local instance : MeasurableSpace Carpet := borel Carpet
local instance : BorelSpace Carpet := ⟨rfl⟩

/-- An additive probability assignment to all cylinders of a fixed block tree. -/
structure AdditiveCellMasses (n : ℕ) where
  mass : ∀ k, BlockVertex n k → ℝ
  nonneg : ∀ k a, 0 ≤ mass k a
  root : ∀ a, mass 0 a = 1
  split : ∀ k (a : BlockVertex n k),
    (∑ b : Vertex n, mass (k+1) (blockChildEquiv n k (a,b))) = mass k a

namespace AdditiveCellMasses

variable {n : ℕ} (W : AdditiveCellMasses n)

theorem sum_descendants {k : ℕ} (a : BlockVertex n k) (l : ℕ) :
    ∑ b : BlockVertex n l, W.mass (k+l) (blockConcatEquiv n k l (a,b)) = W.mass k a := by
  induction l with
  | zero =>
    simp only [blockConcatEquiv_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [card_vertex, Nat.zero_mul, pow_zero]
    norm_num
    rfl
  | succ l ih =>
    rw [← Equiv.sum_comp (blockChildEquiv n l), Fintype.sum_prod_type]
    simp only [blockConcatEquiv_child]
    have hh (b : BlockVertex n l) : (∑ i : Vertex n,
        W.mass (k+(l+1)) (blockChildEquiv n (k+l) (blockConcatEquiv n k l (a,b),i))) =
        W.mass (k+l) (blockConcatEquiv n k l (a,b)) := W.split _ _
    exact (Finset.sum_congr rfl fun b _ ↦ hh b).trans ih

theorem sum_level (k : ℕ) : ∑ a : BlockVertex n k, W.mass k a = 1 := by
  induction k with
  | zero =>
    simp only [W.root, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    rw [card_vertex, Nat.zero_mul, pow_zero]
    norm_num
  | succ k ih =>
    rw [← Equiv.sum_comp (blockChildEquiv n k), Fintype.sum_prod_type]
    simp_rw [W.split]
    exact ih

theorem sum_on_prefixes {k l : ℕ} (T : Finset (BlockVertex n k)) :
    (∑ u ∈ Finset.univ.filter (fun u : BlockVertex n (k+l) ↦ blockPrefix k l u ∈ T),
      W.mass (k+l) u) = ∑ a ∈ T, W.mass k a := by
  classical
  rw [Finset.sum_filter, ← Equiv.sum_comp (blockConcatEquiv n k l), Fintype.sum_prod_type]
  have hT : Finset.univ.filter (fun a ↦ a ∈ T) = T := by ext a; simp
  conv_rhs => rw [← hT, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro a _
  simp only [blockPrefix_concat]
  by_cases ha : a ∈ T
  · simpa only [ite_eq_left ha] using W.sum_descendants a l
  · simp [ha]

/-- At generation k, place each cylinder mass at the representative of its cell. -/
@[expose] def atomic (k : ℕ) : Measure Carpet :=
  Measure.sum (fun a : BlockVertex n k ↦
    ENNReal.ofReal (W.mass k a) • Measure.dirac (blockAtom a))

theorem atomic_apply (k : ℕ) {V : Set Carpet} (hV : MeasurableSet V) :
    W.atomic k V = ENNReal.ofReal (∑ a ∈ Finset.univ.filter (fun a : BlockVertex n k ↦ blockAtom a ∈ V), W.mass k a) := by
  classical
  rw [atomic, Measure.sum_apply _ hV, tsum_fintype,
    ENNReal.ofReal_sum_of_nonneg (fun a _ ↦ W.nonneg _ a), Finset.sum_filter]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hV]
  by_cases ha : blockAtom a ∈ V <;> simp [ha]

theorem atomic_univ (k : ℕ) : W.atomic k univ = 1 := by
  rw [atomic_apply _ _ MeasurableSet.univ]
  simp only [mem_univ, Finset.filter_true, W.sum_level, ENNReal.ofReal_one]

@[expose] def atomicFinite (k : ℕ) : FiniteMeasure Carpet :=
  ⟨W.atomic k, ⟨by rw [atomic_univ]; exact ENNReal.one_lt_top⟩⟩

theorem atomic_le_of_prefixes {k l : ℕ} (T : Finset (BlockVertex n k))
    {V : Set Carpet} (hV : MeasurableSet V)
    (h : ∀ u : BlockVertex n (k+l), blockAtom u ∈ V → blockPrefix k l u ∈ T) :
    W.atomic (k+l) V ≤ ENNReal.ofReal (∑ a ∈ T, W.mass k a) := by
  classical
  rw [W.atomic_apply _ hV, ← W.sum_on_prefixes (l := l) T]
  apply ENNReal.ofReal_le_ofReal
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ ↦ W.nonneg _ u)
  intro u hu
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h u (Finset.mem_filter.mp hu).2⟩

theorem mass_le_atomic_of_cell {k l : ℕ} (a : BlockVertex n k) :
    ENNReal.ofReal (W.mass k a) ≤ W.atomic (k+l) (gridCellInCarpet a) := by
  classical
  have he := W.sum_on_prefixes (l := l) {a}
  rw [Finset.sum_singleton] at he
  rw [W.atomic_apply _ (isCompact_gridCellInCarpet a).isClosed.measurableSet, ← he]
  apply ENNReal.ofReal_le_ofReal
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun u _ _ ↦ W.nonneg _ u)
  intro u hu
  have hu' := Finset.mem_singleton.mp (Finset.mem_filter.mp hu).2
  have ht := gridCell_blockConcat_subset (blockPrefix k l u) (blockSuffix k l u)
  rw [blockConcat_prefix_suffix,hu'] at ht
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ u,ht (blockAtom_mem_gridCell u)⟩

/-- Weak limits retain lower mass bounds on closed cells and upper bounds
from every finite generation cover of an open set. -/
theorem exists_measure :
    ∃ μ : FiniteMeasure Carpet, (μ : Measure Carpet) univ = 1 ∧
      (∀ k (a : BlockVertex n k),
        ENNReal.ofReal (W.mass k a) ≤ (μ : Measure Carpet) (gridCellInCarpet a)) ∧
      (∀ k (T : Finset (BlockVertex n k)) (U : Set Carpet), IsOpen U →
        (∀ a : BlockVertex n k, (gridCellInCarpet a ∩ U).Nonempty → a ∈ T) →
        (μ : Measure Carpet) U ≤ ENNReal.ofReal (∑ a ∈ T, W.mass k a)) := by
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  let : Nonempty Carpet := ⟨carpetOrigin⟩
  have hmass (k : ℕ) : (W.atomicFinite k).mass ≤ 1 := by
    apply ENNReal.coe_le_coe.mp
    rw [FiniteMeasure.ennreal_mass, ENNReal.coe_one]
    exact (W.atomic_univ k).le
  obtain ⟨μ,φ,hφ,hμ⟩ := exists_subseq_weakLimit_of_mass_bound W.atomicFinite 1
    (Eventually.of_forall hmass)
  refine ⟨μ, le_antisymm ?_ ?_, ?_, ?_⟩
  · exact measure_open_le_of_eventually_le hμ isOpen_univ
      (Eventually.of_forall fun j ↦ (W.atomic_univ (φ j)).le)
  · exact measure_closed_ge_of_eventually_ge hμ isClosed_univ
      (Eventually.of_forall fun j ↦ (W.atomic_univ (φ j)).ge)
  · intro k a
    apply measure_closed_ge_of_eventually_ge hμ (isCompact_gridCellInCarpet a).isClosed
    filter_upwards [eventually_ge_atTop k] with j hj
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (hj.trans (hφ.id_le j))
    change _ ≤ W.atomic (φ j) _
    rw [hl]
    exact W.mass_le_atomic_of_cell a
  · intro k T U hU hT
    apply measure_open_le_of_eventually_le hμ hU
    filter_upwards [eventually_ge_atTop k] with j hj
    obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le (hj.trans (hφ.id_le j))
    change W.atomic (φ j) U ≤ _
    rw [hl]
    apply W.atomic_le_of_prefixes T hU.measurableSet
    intro u hu
    have hc := gridCell_blockConcat_subset (blockPrefix k l u) (blockSuffix k l u)
    rw [blockConcat_prefix_suffix] at hc
    exact hT _ ⟨blockAtom u, hc (blockAtom_mem_gridCell u), hu⟩

end AdditiveCellMasses

end AttainmentCarpet

end
