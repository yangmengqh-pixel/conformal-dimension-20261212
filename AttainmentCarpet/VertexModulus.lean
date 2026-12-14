module

public import AttainmentCarpet.Voltage
public import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Tactic.Linarith

/-!
# Vertex modulus and side-graph capacity

The finite conversion at the end of the proof of Lemma 1.2. The density
at a vertex is the p-th root of the total energy of its incident edges.
-/

public section

open SimpleGraph
open scoped BigOperators

namespace AttainmentCarpet

/-- The undirected graph corresponding to the oriented edge finset. -/
@[expose] def sideGraph (n : ℕ) : SimpleGraph (Vertex n) where
  Adj a b := IsSideEdge a b ∨ IsSideEdge b a
  symm := by
    constructor
    intro a b hab
    exact hab.symm
  loopless := by
    constructor
    intro a ha
    rcases ha with h | h <;> rcases h with ⟨h, _⟩ | ⟨h, _⟩ <;> omega

private theorem mem_edges_of_sideEdge {n : ℕ} {a b : Vertex n} (h : IsSideEdge a b) :
    (a, b) ∈ edges n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩

/-- Each distinct vertex of a crossing walk is charged once. -/
@[expose] noncomputable def IsAdmissibleDensity {n : ℕ} (ω : Vertex n → ℝ) : Prop := by
  classical
  exact (∀ a, 0 ≤ ω a) ∧ ∀ (a b : Vertex n), a.val.1.val = 0 →
    b.val.1.val + 1 = 3 ^ n → ∀ w : (sideGraph n).Walk a b,
      1 ≤ ∑ v ∈ w.support.toFinset, ω v

/-- The vertex p-modulus for crossings between the two electrodes. -/
@[expose] noncomputable def crossingModulus (n : ℕ) (p : ℝ) : ℝ :=
  sInf {m | ∃ ω : Vertex n → ℝ, IsAdmissibleDensity ω ∧ (∑ a, ω a ^ p) = m}

private theorem abs_sub_le_sum_support_of_isPath {n : ℕ} (h ω : Vertex n → ℝ)
    (hω : ∀ a, 0 ≤ ω a)
    (hstep : ∀ {a b}, (sideGraph n).Adj a b → |h b - h a| ≤ ω a)
    {a b : Vertex n} (w : (sideGraph n).Walk a b) (hw : w.IsPath) :
    |h b - h a| ≤ ∑ v ∈ w.support.toFinset, ω v := by
  classical
  induction w with
  | nil => simpa [Walk.support_nil] using hω _
  | @cons a v b hav w ih =>
    have hn := (List.nodup_cons.mp (by simpa only [Walk.support_cons] using hw.support_nodup))
    have hnot : a ∉ w.support.toFinset := fun hmem ↦ hn.1 (List.mem_toFinset.mp hmem)
    rw [Walk.support_cons, List.toFinset_cons, Finset.sum_insert hnot]
    calc
      |h b - h a| ≤ |h v - h a| + |h b - h v| := by
        simpa only [add_comm] using abs_sub_le (h b) (h v) (h a)
      _ ≤ _ := add_le_add (hstep hav) (ih (Walk.IsPath.mk' hn.2))

/-- A nonnegative density bounding each step from its initial vertex
also bounds the full increment with distinct vertices counted once. -/
theorem abs_sub_le_sum_support_of_walk {n : ℕ} (h ω : Vertex n → ℝ)
    (hω : ∀ a, 0 ≤ ω a)
    (hstep : ∀ {a b}, (sideGraph n).Adj a b → |h b - h a| ≤ ω a)
    {a b : Vertex n} (w : (sideGraph n).Walk a b) :
    |h b - h a| ≤ ∑ v ∈ w.support.toFinset, ω v := by
  classical
  let v : (sideGraph n).Walk a b := w.toPath
  have hv : v.IsPath := w.toPath.property
  have hsub : v.support.toFinset ⊆ w.support.toFinset :=
    fun z hz ↦ List.mem_toFinset.mpr (w.support_toPath_subset_support (List.mem_toFinset.mp hz))
  exact (abs_sub_le_sum_support_of_isPath h ω hω hstep v hv).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun x _ _ ↦ hω x)

private noncomputable def incidentEnergy {n : ℕ} (p : ℝ) (h : Vertex n → ℝ)
    (a : Vertex n) : ℝ := by
  classical
  exact ∑ e ∈ edges n,
    ((if e.1 = a then |h e.2 - h e.1| ^ p else 0) +
      (if e.2 = a then |h e.2 - h e.1| ^ p else 0))

private theorem incidentEnergy_nonneg {n : ℕ} (p : ℝ) (h : Vertex n → ℝ) (a : Vertex n) :
    0 ≤ incidentEnergy p h a := by
  classical
  apply Finset.sum_nonneg
  intro e _
  apply add_nonneg <;> split <;> simp only [le_rfl, Real.rpow_nonneg (abs_nonneg _)]

private theorem edge_energy_le_incidentEnergy {n : ℕ} (p : ℝ) (h : Vertex n → ℝ)
    (e : Vertex n × Vertex n) (he : e ∈ edges n) (a : Vertex n) (ha : e.1 = a ∨ e.2 = a) :
    |h e.2 - h e.1| ^ p ≤ incidentEnergy p h a := by
  classical
  have hp (f : Vertex n × Vertex n) : 0 ≤ |h f.2 - h f.1| ^ p :=
    Real.rpow_nonneg (abs_nonneg _) _
  have h₁ (f : Vertex n × Vertex n) (b : Vertex n) :
      0 ≤ (if b = a then |h f.2 - h f.1| ^ p else 0) := by
    split
    · exact hp f
    · exact le_rfl
  unfold incidentEnergy
  refine le_trans ?_ (Finset.single_le_sum (fun f _ ↦ add_nonneg (h₁ f _) (h₁ f _)) he)
  rcases ha with ha | ha
  · rw [ite_eq_left ha]
    exact le_add_of_nonneg_right (h₁ e _)
  · rw [ite_eq_left ha]
    exact le_add_of_nonneg_left (h₁ e _)

private theorem sum_incidentEnergy {n : ℕ} (p : ℝ) (h : Vertex n → ℝ) :
    (∑ a, incidentEnergy p h a) = 2 * voltageEnergy p h := by
  classical
  unfold incidentEnergy voltageEnergy
  rw [Finset.sum_comm, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro e _
  simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true, two_mul]

/-- The vertex density from the incident edges bounds the voltage increment
from each endpoint, with total power sum twice the voltage energy. -/
theorem exists_incidentVoltageDensity {n : ℕ} {p : ℝ} (hp : 0 < p) (h : Vertex n → ℝ) :
    ∃ ω : Vertex n → ℝ, (∀ a, 0 ≤ ω a) ∧
      (∀ a b, (sideGraph n).Adj a b → |h b - h a| ≤ ω a) ∧
      (∑ a, ω a ^ p) = 2 * voltageEnergy p h := by
  let ω (a : Vertex n) : ℝ := incidentEnergy p h a ^ (p⁻¹ : ℝ)
  refine ⟨ω, fun a ↦ Real.rpow_nonneg (incidentEnergy_nonneg p h a) _, ?_, ?_⟩
  · intro a b hab
    have hbound : |h b - h a| ^ p ≤ incidentEnergy p h a := by
      rcases hab with hab | hba
      · exact edge_energy_le_incidentEnergy p h (a, b) (mem_edges_of_sideEdge hab) a (Or.inl rfl)
      · rw [abs_sub_comm]
        exact edge_energy_le_incidentEnergy p h (b, a) (mem_edges_of_sideEdge hba) a (Or.inr rfl)
    simpa only [ω, Real.rpow_rpow_inv (abs_nonneg _) hp.ne'] using
      Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg _) _) hbound (inv_nonneg.mpr hp.le)
  · simp only [ω, Real.rpow_inv_rpow (incidentEnergy_nonneg p h _) hp.ne', sum_incidentEnergy]

/-- In the sum-once convention the vertex modulus is at most twice the
edge capacity. Walks may revisit vertices, and the density still counts
each distinct visited vertex only once. -/
theorem crossingModulus_le_two_mul_capacity {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) :
    crossingModulus n p ≤ 2 * oppositeColumnCapacity n p := by
  classical
  obtain ⟨h, hh, _, hE⟩ := exists_voltageEnergy_minimizer hn hp.le
  obtain ⟨ω, hω, hstep, hsum⟩ := exists_incidentVoltageDensity hp h
  have hadm : IsAdmissibleDensity ω := by
    refine ⟨hω, fun a b ha hb w ↦ ?_⟩
    calc
      1 = |h b - h a| := by rw [hh.2 b hb, hh.1 a ha, sub_zero, abs_one]
      _ ≤ ∑ x ∈ w.support.toFinset, ω x :=
        abs_sub_le_sum_support_of_walk h ω hω (fun hab ↦ hstep _ _ hab) w
  refine csInf_le ⟨0, ?_⟩ ⟨ω, hadm, hsum.trans (congrArg (2 * ·) hE)⟩
  rintro _ ⟨ρ, hρ, rfl⟩
  exact Finset.sum_nonneg fun a _ ↦ Real.rpow_nonneg (hρ.1 a) _

end AttainmentCarpet
