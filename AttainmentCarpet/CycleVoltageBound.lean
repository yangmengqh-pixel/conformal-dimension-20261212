module

public import AttainmentCarpet.CycleStreamBound
public import AttainmentCarpet.StreamSeparation
public import AttainmentCarpet.VoltageLevels
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith

/-!
# A separating cycle controls the voltage difference

An auxiliary stream value away from its exterior value forces the
low and high voltage paths to hit the cycle. Their voltage difference
is bounded by the total variation on the cycle.
-/

public section

open Relation Set
open scoped BigOperators

namespace AttainmentCarpet

theorem abs_sub_le_sum_succ_of_le {N i j : ℕ} (f : ℕ → ℝ)
    (hij : i ≤ j) (hj : j ≤ N) :
    |f j - f i| ≤ ∑ k ∈ Finset.range N, |f (k + 1) - f k| := by
  have htel : (∑ k ∈ Finset.Ico i j, (f (k + 1) - f k)) = f j - f i := by
    rw [Finset.sum_Ico_eq_sub _ hij, Finset.sum_range_sub, Finset.sum_range_sub]
    ring
  rw [← htel]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum_of_subset_of_nonneg
    (fun k hk ↦ Finset.mem_range.mpr ((Finset.mem_Ico.mp hk).2.trans_le hj))
    (fun _ _ _ ↦ abs_nonneg _))

theorem abs_sub_cycle_vertices_le_weightedVariation {n : ℕ}
    (A : (primalFaceGraph n).CycleOnEdges) (h : Vertex n → ℝ) (i j : Fin A.length) :
    |h (A.vertex i) - h (A.vertex j)| ≤
      ∑ e ∈ edges n, |h e.2 - h e.1| * |A.current e| := by
  classical
  let F (e : Vertex n × Vertex n) := |h e.2 - h e.1| * |A.current e|
  let T := Finset.univ.map A.edge
  have hT : T ⊆ edges n := fun e he ↦ by
    obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp he
    exact A.edge_mem i
  have hsum : (∑ e ∈ edges n, F e) = ∑ k : Fin A.length,
      |h (A.vertex (k.val + 1)) - h (A.vertex k)| := calc
    _ = ∑ e ∈ T, F e := by
      symm
      apply Finset.sum_subset hT
      intro e _ he
      have hzero : A.current e = 0 := A.current_eq_zero_of_not_mem_range fun hr ↦ by
        obtain ⟨k, rfl⟩ := hr
        exact he (Finset.mem_map.mpr ⟨k, Finset.mem_univ _, rfl⟩)
      simp only [F, hzero, abs_zero, mul_zero]
    _ = ∑ k : Fin A.length, F (A.edge k) := Finset.sum_map _ _ _
    _ = _ := by
      apply Finset.sum_congr rfl
      intro k _
      simp only [F, A.current_on_edge]
      rcases A.orientation k with ⟨hs, h₀, h₁⟩ | ⟨hs, h₀, h₁⟩
      · change (A.edge k).1 = A.vertex k at h₀
        change (A.edge k).2 = A.vertex (k.val + 1) at h₁
        rw [hs, h₀, h₁, abs_one, mul_one]
      · change (A.edge k).2 = A.vertex k at h₀
        change (A.edge k).1 = A.vertex (k.val + 1) at h₁
        rw [hs, h₀, h₁, abs_neg, abs_one, mul_one, abs_sub_comm]
  change _ ≤ ∑ e ∈ edges n, F e
  rw [hsum, Fin.sum_univ_eq_sum_range
    (fun k : ℕ ↦ |h (A.vertex (k + 1)) - h (A.vertex k)|)]
  rcases le_total i.val j.val with hle | hle
  · rw [abs_sub_comm]
    exact abs_sub_le_sum_succ_of_le (h ∘ A.vertex) hle j.isLt.le
  · exact abs_sub_le_sum_succ_of_le (h ∘ A.vertex) hle i.isLt.le

theorem exists_cycle_vertex_of_incident_current {n : ℕ}
    (A : (primalFaceGraph n).CycleOnEdges) {a : Vertex n}
    {e : Vertex n × Vertex n} (he : e.1 = a ∨ e.2 = a) (hn : A.current e ≠ 0) :
    ∃ i : Fin A.length, A.vertex i = a := by
  have hmem : e ∈ range A.edge := by
    by_contra hm
    exact hn (A.current_eq_zero_of_not_mem_range hm)
  obtain ⟨i, rfl⟩ := hmem
  have htail : A.vertex i = a → ∃ j : Fin A.length, A.vertex j = a := fun h ↦ ⟨i, h⟩
  have hhead : A.vertex (i.val + 1) = a → ∃ j : Fin A.length, A.vertex j = a := by
    intro h
    by_cases hj : i.val + 1 < A.length
    · exact ⟨⟨i.val + 1, hj⟩, h⟩
    · have hlast : i.val + 1 = A.length := by omega
      rw [hlast, A.close] at h
      exact ⟨⟨0, A.length_pos⟩, h⟩
  rcases A.orientation i with ⟨_, h₀, h₁⟩ | ⟨_, h₀, h₁⟩
  · exact he.elim (fun h ↦ htail (h₀.symm.trans h)) (fun h ↦ hhead (h₁.symm.trans h))
  · exact he.elim (fun h ↦ hhead (h₁.symm.trans h)) (fun h ↦ htail (h₀.symm.trans h))

theorem restrict_side_path_to_predicate {n : ℕ} {a b : Vertex n} {P : Vertex n → Prop}
    (ha : P a) (hab : ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ P v) a b) :
    P b ∧ ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ P u ∧ P v) a b := by
  induction hab with
  | refl => exact ⟨ha, .refl⟩
  | tail _ h ih => exact ⟨h.2, ih.2.tail ⟨h.1, ih.1, h.2⟩⟩

theorem voltage_sub_le_cycleVariation_of_nonzero_stream {n : ℕ}
    (A : (primalFaceGraph n).CycleOnEdges) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream A.current S)
    (hleft : ∀ j ≤ 3 ^ n, S 0 j = 0) (hright : ∀ j ≤ 3 ^ n, S (3 ^ n) j = 0)
    {a b : Vertex n} (ha : S a.val.1.val a.val.2.val ≠ 0) (hb : S b.val.1.val b.val.2.val ≠ 0) :
    h b - h a ≤ ∑ e ∈ edges n, |h e.2 - h e.1| * |A.current e| := by
  by_cases hab : h b ≤ h a
  · exact (sub_nonpos.mpr hab).trans (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _))
  have hab' : h a < h b := lt_of_not_ge hab
  let t := (h a + h b) / 2
  have hat : h a < t := by dsimp only [t]; linarith
  have htb : t < h b := by dsimp only [t]; linarith
  have ht₀ := (hrange a).1.trans_lt hat
  have ht₁ := htb.trans_le (hrange b).2
  have hzero : S 0 0 = 0 := hleft _ (Nat.zero_le _)
  have hup := hS.upStep_of_constant_outerSides (fun j hj ↦ (hleft j hj).trans hzero.symm)
    (fun j hj ↦ (hright j hj).trans (hright _ (Nat.zero_le _)).symm)
  obtain ⟨l, hl, hal⟩ := exists_left_sublevel_path hp hh hmin hat ht₁
  obtain ⟨r, hr, hbr⟩ := exists_right_superlevel_path hp hh hmin ht₀ htb
  have hL : S (l.val.1.val + 0) (l.val.2.val + 0) = 0 := by
    rw [Nat.add_zero, Nat.add_zero, hl]
    exact hleft _ l.val.2.isLt.le
  have hR : S (r.val.1.val + 1) (r.val.2.val + 0) = 0 := by
    rw [Nat.add_zero, hr]
    exact hright _ r.val.2.isLt.le
  obtain ⟨hl', hal'⟩ := restrict_side_path_to_predicate (P := fun x ↦ h x ≤ h a) le_rfl hal
  obtain ⟨hr', hbr'⟩ := restrict_side_path_to_predicate (P := fun x ↦ h b ≤ h x) le_rfl hbr
  obtain ⟨c, hc, e, _, hec, hne⟩ := exists_incident_current_of_unequal_stream_on_path hS hup
    (P := fun x ↦ h x ≤ h a) (a := a) (b := l)
    le_rfl hl' hal' (i := 0) (j := 0) (u := 0) (v := 0) (by decide) (by decide) (by decide) (by decide)
    (by rw [hL, Nat.add_zero, Nat.add_zero]; exact ha)
  obtain ⟨d, hd, f, _, hfd, hnf⟩ := exists_incident_current_of_unequal_stream_on_path hS hup
    (P := fun x ↦ h b ≤ h x) (a := b) (b := r)
    le_rfl hr' hbr' (i := 0) (j := 0) (u := 1) (v := 0) (by decide) (by decide) (by decide) (by decide)
    (by rw [hR, Nat.add_zero, Nat.add_zero]; exact hb)
  obtain ⟨i, hi⟩ := exists_cycle_vertex_of_incident_current A hec hne
  obtain ⟨j, hj⟩ := exists_cycle_vertex_of_incident_current A hfd hnf
  have hbound := abs_sub_cycle_vertices_le_weightedVariation A h j i
  rw [hi, hj] at hbound
  exact ((sub_le_sub hd hc).trans (le_abs_self _)).trans hbound

end AttainmentCarpet
