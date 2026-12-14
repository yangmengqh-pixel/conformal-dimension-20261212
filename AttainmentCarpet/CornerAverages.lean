module

public import AttainmentCarpet.ContactModulus
public import AttainmentCarpet.EnergyPairing

/-!
# Corner voltages and their local energy cost

A single voltage is assigned to a grid corner by averaging the incident
cell voltages. All four corner values of a cell have controlled range.
The relevant edge neighborhoods have bounded multiplicity.
-/

public section

open Finset
open scoped BigOperators

namespace AttainmentCarpet

/-- Retained cells incident to the integer corner `z`. -/
noncomputable def cornerIncidentCells (n : ℕ) (z : Fin 2 → ℕ) : Finset (Vertex n) := by
  classical
  exact univ.filter (fun a ↦ ∀ j, gridIndex a j ≤ z j ∧ z j ≤ gridIndex a j + 1)

theorem mem_cornerIncidentCells {n : ℕ} {a : Vertex n} {z : Fin 2 → ℕ} :
    a ∈ cornerIncidentCells n z ↔ ∀ j, gridIndex a j ≤ z j ∧ z j ≤ gridIndex a j + 1 := by
  classical
  simp [cornerIncidentCells]

/-- The arithmetic mean of the cell voltages incident to a corner. -/
@[expose] noncomputable def cornerAverage {n : ℕ} (H : Vertex n → ℝ) (z : Fin 2 → ℕ) : ℝ :=
  (∑ a ∈ cornerIncidentCells n z, H a) / (cornerIncidentCells n z).card

theorem cornerAverage_mem_Icc {n : ℕ} {H : Vertex n → ℝ} {a : Vertex n} {z : Fin 2 → ℕ}
    (ha : a ∈ cornerIncidentCells n z) {lo hi : ℝ}
    (h : ∀ b ∈ cornerIncidentCells n z, H b ∈ Set.Icc lo hi) :
    cornerAverage H z ∈ Set.Icc lo hi := by
  have hc : 0 < ((cornerIncidentCells n z).card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨a,ha⟩
  constructor
  · apply (le_div_iff₀ hc).mpr
    calc
      lo * ((cornerIncidentCells n z).card : ℝ) = ∑ _ ∈ cornerIncidentCells n z, lo := by
        rw [sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ _ := sum_le_sum fun b hb ↦ (h b hb).1
  · apply (div_le_iff₀ hc).mpr
    calc
      _ ≤ ∑ _ ∈ cornerIncidentCells n z, hi := sum_le_sum fun b hb ↦ (h b hb).2
      _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

/-- Edges with at least one endpoint at side distance at most one from a cell. -/
noncomputable def cornerEnergyEdges {n : ℕ} (a : Vertex n) : Finset (Vertex n × Vertex n) := by
  classical
  exact (edges n).filter (fun e ↦ e.1 ∈ closedSideNeighbors a ∨ e.2 ∈ closedSideNeighbors a)

theorem cornerEnergyEdges_subset {n : ℕ} (a : Vertex n) : cornerEnergyEdges a ⊆ edges n :=
  filter_subset _ _

theorem mem_cornerEnergyEdges {n : ℕ} {a : Vertex n} {e : Vertex n × Vertex n} :
    e ∈ cornerEnergyEdges a ↔ e ∈ edges n ∧
      (e.1 ∈ closedSideNeighbors a ∨ e.2 ∈ closedSideNeighbors a) := by
  classical
  simp [cornerEnergyEdges]

theorem sum_cornerEnergy_le {n : ℕ} (p : ℝ) (H : Vertex n → ℝ) :
    (∑ a, edgeEnergyOn p H (cornerEnergyEdges a)) ≤ 18 * voltageEnergy p H := by
  classical
  let f (e : Vertex n × Vertex n) := |H e.2 - H e.1| ^ p
  let I (a : Vertex n) (e : Vertex n × Vertex n) :=
    e.1 ∈ closedSideNeighbors a ∨ e.2 ∈ closedSideNeighbors a
  change (∑ a, ∑ e ∈ (edges n).filter (I a), f e) ≤ 18 * ∑ e ∈ edges n, f e
  simp_rw [sum_filter]
  rw [sum_comm, mul_sum]
  apply sum_le_sum
  intro e he
  rw [← sum_filter]
  have hI : univ.filter (fun a ↦ I a e) = closedSideNeighbors e.1 ∪ closedSideNeighbors e.2 := by
    ext a
    simp only [mem_filter, mem_univ, true_and, mem_union, I]
    exact or_congr closedSideNeighbors_symm closedSideNeighbors_symm
  rw [hI, sum_const, nsmul_eq_mul]
  have hc := (card_union_le (s := closedSideNeighbors e.1) (t := closedSideNeighbors e.2)).trans
    (Nat.add_le_add (card_closedSideNeighbors_le e.1) (card_closedSideNeighbors_le e.2))
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (Real.rpow_nonneg (abs_nonneg _) _)

theorem abs_cornerAverage_sub_le {n : ℕ} {p : ℝ} (hp : 0 < p) (H : Vertex n → ℝ)
    {a : Vertex n} {z : Fin 2 → ℕ} (ha : a ∈ cornerIncidentCells n z) :
    |cornerAverage H z - H a| ≤ 2 * edgeEnergyOn p H (cornerEnergyEdges a) ^ (1 / p) := by
  let E := edgeEnergyOn p H (cornerEnergyEdges a)
  let t := E ^ (1 / p)
  have ht : 0 ≤ t := Real.rpow_nonneg
    (sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
  have hedge (u v : Vertex n) (huv : (sideGraph n).Adj u v) (hu : u ∈ closedSideNeighbors a) :
      |H v - H u| ≤ t := by
    have Hle (e : Vertex n × Vertex n) (he : e ∈ cornerEnergyEdges a) :
        |H e.2 - H e.1| ≤ t := by
      have h := single_le_sum (f := fun e ↦ |H e.2 - H e.1| ^ p)
        (fun e _ ↦ Real.rpow_nonneg (abs_nonneg _) _) he
      have hr := Real.rpow_le_rpow (Real.rpow_nonneg (abs_nonneg (H e.2 - H e.1)) p)
        h (one_div_nonneg.mpr hp.le)
      simpa only [t, E, edgeEnergyOn, one_div, Real.rpow_rpow_inv (abs_nonneg (H e.2 - H e.1)) hp.ne']
        using hr
    rcases (show IsSideEdge u v ∨ IsSideEdge v u from huv) with he | he
    · exact Hle (u,v) (mem_cornerEnergyEdges.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, he⟩, Or.inl hu⟩)
    · rw [abs_sub_comm]
      exact Hle (v,u) (mem_cornerEnergyEdges.mpr
        ⟨mem_filter.mpr ⟨mem_univ _, he⟩, Or.inr hu⟩)
  have hinc (b : Vertex n) (hb : b ∈ cornerIncidentCells n z) : |H b - H a| ≤ 2 * t := by
    by_cases hab : a = b
    · simp [← hab, ht]
    have hclose (j : Fin 2) : gridIndex a j ≤ gridIndex b j + 1 ∧ gridIndex b j ≤ gridIndex a j + 1 := by
      have h₁ := mem_cornerIncidentCells.mp ha j
      have h₂ := mem_cornerIncidentCells.mp hb j
      omega
    have haa := mem_closedSideNeighbors.mpr (Or.inl (rfl : a = a))
    rcases sideRoute_of_closeIndices hab hclose with h | ⟨c,h₁,h₂⟩
    · linarith only [hedge a b h haa, ht]
    · have h₃ := hedge a c h₁ haa
      have h₄ := hedge c b h₂ (mem_closedSideNeighbors.mpr (Or.inr h₁))
      linarith only [h₃, h₄, abs_sub_le (H b) (H c) (H a)]
  have havg : cornerAverage H z ∈ Set.Icc (H a - 2 * t) (H a + 2 * t) :=
    cornerAverage_mem_Icc ha fun b hb ↦ by
      have h := abs_le.mp (hinc b hb)
      exact ⟨by linarith only [h.1], by linarith only [h.2]⟩
  exact abs_le.mpr ⟨by linarith only [havg.1], by linarith only [havg.2]⟩

theorem abs_cornerAverage_sub_cornerAverage_le {n : ℕ} {p : ℝ} (hp : 0 < p) (H : Vertex n → ℝ)
    {a : Vertex n} {w z : Fin 2 → ℕ} (hw : a ∈ cornerIncidentCells n w) (hz : a ∈ cornerIncidentCells n z) :
    |cornerAverage H w - cornerAverage H z| ≤ 4 * edgeEnergyOn p H (cornerEnergyEdges a) ^ (1 / p) := by
  have h₁ := abs_cornerAverage_sub_le hp H hw
  have h₂ := abs_cornerAverage_sub_le hp H hz
  linarith only [h₁, h₂, abs_sub_le (cornerAverage H w) (H a) (cornerAverage H z),
    abs_sub_comm (H a) (cornerAverage H z)]

end AttainmentCarpet
