module

public import AttainmentCarpet.HoleRingOrder
public import AttainmentCarpet.FaceCrossings
public import AttainmentCarpet.CyclicMonotonicity
import Mathlib.Data.Nat.ModEq

/-!
# Monotonicity of the voltage on a finite hole ring

The ring enumerates distinct edges incident to one face. At every
voltage level only two of these edges can be active, which gives the
two monotone arcs from the ring minimum to its maximum.
-/

public section

open Set

namespace AttainmentCarpet

/-- Read the voltage around the deleted block starting at the chosen index. -/
@[expose] def MissingBlock.ringVoltage {n : ℕ} (B : MissingBlock n) (hB : B.Valid)
    (h : Vertex n → ℝ) (start : Fin B.ringLength) (i : ℕ) : ℝ :=
  h (B.ringVertex hB ((start.val + i) % B.ringLength) (Nat.mod_lt _ B.ringLength_pos).le)

private theorem ringVoltage_succ_eq {n : ℕ} (B : MissingBlock n) (hB : B.Valid)
    (h : Vertex n → ℝ) (start : Fin B.ringLength) (i : ℕ) :
    B.ringVoltage hB h start (i + 1) =
      h (B.ringVertex hB (((start.val + i) % B.ringLength) + 1) (Nat.mod_lt _ B.ringLength_pos)) := by
  let j := (start.val + i) % B.ringLength
  have hj : j < B.ringLength := Nat.mod_lt _ B.ringLength_pos
  have hmod : (start.val + (i + 1)) % B.ringLength = (j + 1) % B.ringLength := by
    rw [Nat.mod_add_mod, Nat.add_assoc]
  unfold MissingBlock.ringVoltage
  by_cases hk : j + 1 < B.ringLength
  · have he := hmod.trans (Nat.mod_eq_of_lt hk)
    congr 1
    exact gridPosition_injective n (congrArg (B.ringPosition) he)
  · have he : j + 1 = B.ringLength := by omega
    have h₀ := hmod.trans (by rw [he, Nat.mod_self])
    congr 1
    apply gridPosition_injective n
    refine (B.ringPosition_eq_iff (Nat.mod_lt _ B.ringLength_pos).le hj).mpr ?_
    exact Or.inr (Or.inl ⟨h₀, he⟩)

theorem voltageSliceCurrent_ne_zero_ringEdge {n : ℕ} (B : MissingBlock n) (hB : B.Valid)
    (h : Vertex n → ℝ) (start : Fin B.ringLength) (i : ℕ) {u : ℝ}
    (hi : SequenceCrosses (B.ringVoltage hB h start) u i) :
    let j : Fin B.ringLength := ⟨(start.val + i) % B.ringLength, Nat.mod_lt _ B.ringLength_pos⟩
    voltageSliceCurrent h u (B.ringEdge hB j) ≠ 0 := by
  let f := B.ringVoltage hB h start
  let j : Fin B.ringLength := ⟨(start.val + i) % B.ringLength, Nat.mod_lt _ B.ringLength_pos⟩
  have h₀ : h (B.ringVertex hB j.val j.isLt.le) = f i := rfl
  have h₁ : h (B.ringVertex hB (j.val + 1) j.isLt) = f (i + 1) :=
    (ringVoltage_succ_eq B hB h start i).symm
  have hne : levelStep u (f (i + 1)) - levelStep u (f i) ≠ 0 := by
    change (f i ≤ u ∧ u < f (i + 1)) ∨ (f (i + 1) ≤ u ∧ u < f i) at hi
    rcases hi with ⟨h₀, h₁⟩ | ⟨h₁, h₀⟩ <;> simp [levelStep, h₀, h₁, not_lt_of_ge]
  change voltageSliceCurrent h u (B.ringEdge hB j) ≠ 0
  dsimp only [MissingBlock.ringEdge]
  split_ifs
  · rw [voltageSliceCurrent, h₀, h₁]
    exact hne
  · rw [voltageSliceCurrent, h₀, h₁, ← neg_sub, neg_ne_zero]
    exact hne

theorem MissingBlock.card_ringCrossings_le_two {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 ≤ S 0 (3 ^ n)) (B : MissingBlock n) (hB : B.Valid)
    (start : Fin B.ringLength) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    ((Finset.range B.ringLength).filter (SequenceCrosses (B.ringVoltage hB h start) u)).card ≤ 2 := by
  classical
  let j (i : ℕ) : Fin B.ringLength := ⟨(start.val + i) % B.ringLength, Nat.mod_lt _ B.ringLength_pos⟩
  let e (i : ℕ) := B.ringEdge hB (j i)
  let z : GridCorner n := ⟨(B.bounds.x, B.bounds.y),
    (Nat.le_add_right _ _).trans B.bounds_strictly_inside.2.2.1.le,
    (Nat.le_add_right _ _).trans B.bounds_strictly_inside.2.2.2.2.le⟩
  have hz : B.ContainsCorner z := ⟨le_rfl, Nat.le_add_right _ _, le_rfl, Nat.le_add_right _ _⟩
  refine le_trans (Finset.card_le_card_of_injOn e ?_ ?_)
    (card_activeEdges_incident_le_two hn hp hh hS hheight hu (Quot.mk _ z))
  · intro i hi
    obtain ⟨_, hcross⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hi)
    have hei : e i ∈ edges n := B.ringEdge_mem_edges hB (j i)
    exact Finset.mem_filter.mpr ⟨hei, voltageSliceCurrent_ne_zero_ringEdge B hB h start i hcross,
      (MissingBlock.edge_incident_gridFace_iff_outerRing hB hz hei).mpr (B.ringEdge_outerRing hB _)⟩
  · intro i hi k hk he
    have hiN := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1
    have hkN := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).1
    have hj : start.val + i ≡ start.val + k [MOD B.ringLength] :=
      congrArg Fin.val (B.injective_ringEdge hB he)
    have hmod := hj.add_left_cancel' start.val
    change i % B.ringLength = k % B.ringLength at hmod
    rwa [Nat.mod_eq_of_lt hiN, Nat.mod_eq_of_lt hkN] at hmod

theorem MissingBlock.exists_monotone_voltage_arcs {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 ≤ S 0 (3 ^ n)) (B : MissingBlock n) (hB : B.Valid) :
    ∃ (start : Fin B.ringLength) (peak : ℕ), peak ≤ B.ringLength ∧
      let f := B.ringVoltage hB h start
      (∀ i, f 0 ≤ f i) ∧ (∀ i ≤ B.ringLength, f i ≤ f peak) ∧
        MonotoneOn f (Icc 0 peak) ∧ AntitoneOn f (Icc peak B.ringLength) := by
  classical
  let V (i : Fin B.ringLength) := h (B.ringVertex hB i i.isLt.le)
  obtain ⟨start, _, hstart⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin B.ringLength)) V
    ⟨⟨0, B.ringLength_pos⟩, Finset.mem_univ _⟩
  let f := B.ringVoltage hB h start
  have hstart' : f 0 = V start := by
    unfold f MissingBlock.ringVoltage V
    congr 1
    exact gridPosition_injective n (congrArg B.ringPosition (by rw [Nat.add_zero, Nat.mod_eq_of_lt start.isLt]))
  have hfmin (i : ℕ) : f 0 ≤ f i := by
    rw [hstart']
    exact hstart ⟨(start.val + i) % B.ringLength, Nat.mod_lt _ B.ringLength_pos⟩ (Finset.mem_univ _)
  obtain ⟨peak, hpeak, hmax⟩ := Finset.exists_max_image (Finset.range (B.ringLength + 1)) f
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  have hmax' (i : ℕ) (hi : i ≤ B.ringLength) : f i ≤ f peak :=
    hmax i (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  have hclose : f B.ringLength = f 0 := by
    unfold f MissingBlock.ringVoltage
    congr 1
    exact gridPosition_injective n (congrArg B.ringPosition (by rw [Nat.add_mod_right, Nat.add_zero]))
  have hpeak' := Nat.le_of_lt_succ (Finset.mem_range.mp hpeak)
  exact ⟨start, peak, hpeak', hfmin, hmax',
    monotone_arcs_of_at_most_two_level_crossings hpeak' hclose (fun i _ ↦ hfmin i)
      hmax' (fun _ _ ↦ hrange _) (fun u hu ↦ B.card_ringCrossings_le_two hn hp hh hS hheight hB start hu)⟩

end AttainmentCarpet
