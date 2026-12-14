module

public import AttainmentCarpet.CellGeometry
public import AttainmentCarpet.EnergyPairing
public import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Sum

/-!
# Atomic edge-energy measures

An edge contributes once at a chosen point. The measure of a measurable set
is exactly the energy of the edges whose chosen points belong to that set.
-/

public section

open Set MeasureTheory
open scoped BigOperators ENNReal

namespace AttainmentCarpet

/-- Select the original edges whose assigned points lie in a set. -/
noncomputable def edgesAtPoints {X : Type*} {n : ℕ} (x : ↥(edges n) → X) (V : Set X) :
    Finset (Vertex n × Vertex n) := by
  classical
  exact (Finset.univ.filter (fun e ↦ x e ∈ V)).map ⟨Subtype.val, Subtype.val_injective⟩

theorem mem_edgesAtPoints {X : Type*} {n : ℕ} (x : ↥(edges n) → X) {V : Set X}
    {e : Vertex n × Vertex n} :
    e ∈ edgesAtPoints x V ↔ ∃ he : e ∈ edges n, x ⟨e, he⟩ ∈ V := by
  classical
  unfold edgesAtPoints
  constructor
  · intro he
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
    exact ⟨a.property, (Finset.mem_filter.mp ha).2⟩
  · rintro ⟨he, hx⟩
    exact Finset.mem_map.mpr ⟨⟨e, he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩, rfl⟩

theorem edgesAtPoints_subset {X : Type*} {n : ℕ} (x : ↥(edges n) → X) (V : Set X) :
    edgesAtPoints x V ⊆ edges n :=
  fun _ he ↦ ((mem_edgesAtPoints x).mp he).choose

@[simp] theorem edgesAtPoints_univ {X : Type*} {n : ℕ} (x : ↥(edges n) → X) :
    edgesAtPoints x univ = edges n := by
  ext e
  simp [mem_edgesAtPoints]

theorem edges_sdiff_edgesAtPoints {X : Type*} {n : ℕ} (x : ↥(edges n) → X) (V : Set X) :
    edges n \ edgesAtPoints x V = edgesAtPoints x Vᶜ := by
  classical
  ext e
  rw [Finset.mem_sdiff]
  by_cases he : e ∈ edges n
  · have hm (W : Set X) : e ∈ edgesAtPoints x W ↔ x ⟨e, he⟩ ∈ W := by
      rw [mem_edgesAtPoints]
      exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨he, hx⟩⟩
    simp only [hm, he, true_and, mem_compl_iff]
  · simp [he, mem_edgesAtPoints]

/-- The atomic measure obtained by assigning each edge's energy to its point. -/
@[expose] noncomputable def edgeEnergyMeasure {X : Type*} [MeasurableSpace X] {n : ℕ} (p : ℝ)
    (h : Vertex n → ℝ) (x : ↥(edges n) → X) : Measure X :=
  Measure.sum (fun e ↦ ENNReal.ofReal (|h e.val.2 - h e.val.1| ^ p) • Measure.dirac (x e))

theorem edgeEnergyMeasure_apply {X : Type*} [MeasurableSpace X] {n : ℕ} (p : ℝ)
    (h : Vertex n → ℝ) (x : ↥(edges n) → X) {V : Set X} (hV : MeasurableSet V) :
    edgeEnergyMeasure p h x V = ENNReal.ofReal (edgeEnergyOn p h (edgesAtPoints x V)) := by
  classical
  have hnon (e : Vertex n × Vertex n) : 0 ≤ |h e.2 - h e.1| ^ p :=
    Real.rpow_nonneg (abs_nonneg _) _
  rw [edgeEnergyMeasure, Measure.sum_apply _ hV, tsum_fintype, edgeEnergyOn,
    ENNReal.ofReal_sum_of_nonneg (fun e _ ↦ hnon e), edgesAtPoints, Finset.sum_map, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro e _
  rw [smul_apply, smul_eq_mul, Measure.dirac_apply' _ hV]
  by_cases he : x e ∈ V <;> simp [he]

/-- The finitely supported edge-energy measure in the weak topology. -/
noncomputable def edgeEnergyFiniteMeasure {X : Type*} [MeasurableSpace X] {n : ℕ} (p : ℝ)
    (h : Vertex n → ℝ) (x : ↥(edges n) → X) : FiniteMeasure X :=
  ⟨edgeEnergyMeasure p h x, ⟨by
    rw [edgeEnergyMeasure_apply p h x MeasurableSet.univ]
    exact ENNReal.ofReal_lt_top⟩⟩

theorem edgeEnergyFiniteMeasure_apply {X : Type*} [MeasurableSpace X] {n : ℕ} (p : ℝ)
    (h : Vertex n → ℝ) (x : ↥(edges n) → X) {V : Set X} (hV : MeasurableSet V) :
    (edgeEnergyFiniteMeasure p h x : Measure X) V =
      ENNReal.ofReal (edgeEnergyOn p h (edgesAtPoints x V)) :=
  edgeEnergyMeasure_apply p h x hV

end AttainmentCarpet
