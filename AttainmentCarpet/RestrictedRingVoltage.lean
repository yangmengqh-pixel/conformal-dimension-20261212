module

public import AttainmentCarpet.HoleRingVoltage
public import AttainmentCarpet.SubcellFaces

/-!
# Crossing counts for a hole in a restricted network

The ring belongs to the model graph and the crossing count comes from the
original whole network. All ring edges inherit one original incident face.
-/

public section

open Set

namespace AttainmentCarpet

theorem MissingBlock.card_subcellRingCrossings_le_two {k m : ℕ} (hn : 0 < k+m) {p : ℝ}
    (hp : 1 < p) (A : Vertex k) {H : Vertex (k+m) → ℝ} (hh : HasElectrodeValues H)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (H e.2 - H e.1)) S)
    (hheight : S 0 0 ≤ S 0 (3^(k+m))) (B : MissingBlock m) (hB : B.Valid)
    (start : Fin B.ringLength) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    ((Finset.range B.ringLength).filter
      (SequenceCrosses (B.ringVoltage hB (H ∘ subcellVertex A) start) u)).card ≤ 2 := by
  classical
  let j (i : ℕ) : Fin B.ringLength :=
    ⟨(start.val + i) % B.ringLength, Nat.mod_lt _ B.ringLength_pos⟩
  let e (i : ℕ) := B.ringEdge hB (j i)
  let E (i : ℕ) := subcellEdge A ⟨e i,B.ringEdge_mem_edges hB (j i)⟩
  let z : GridCorner m := ⟨(B.bounds.x,B.bounds.y),
    (Nat.le_add_right _ _).trans B.bounds_strictly_inside.2.2.1.le,
    (Nat.le_add_right _ _).trans B.bounds_strictly_inside.2.2.2.2.le⟩
  have hz : B.ContainsCorner z := ⟨le_rfl,Nat.le_add_right _ _,le_rfl,Nat.le_add_right _ _⟩
  refine le_trans (Finset.card_le_card_of_injOn (fun i ↦ (E i).val) ?_ ?_)
    (card_activeEdges_incident_le_two hn hp hh hS hheight hu (subcellFace A (Quot.mk _ z)))
  · intro i hi
    have hcross := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
    have hei : e i ∈ edges m := B.ringEdge_mem_edges hB (j i)
    have hact : voltageSliceCurrent H u (E i).val ≠ 0 :=
      voltageSliceCurrent_ne_zero_ringEdge B hB (H ∘ subcellVertex A) start i hcross
    refine Finset.mem_filter.mpr ⟨(E i).property,hact,?_⟩
    rcases (MissingBlock.edge_incident_gridFace_iff_outerRing hB hz hei).mpr
      (B.ringEdge_outerRing hB (j i)) with hl | hr
    · left
      rw [← subcellFace_leftFace]
      exact congrArg (subcellFace A) hl
    · right
      rw [← subcellFace_rightFace]
      exact congrArg (subcellFace A) hr
  · intro i hi k hk he
    have hiN := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).1
    have hkN := Finset.mem_range.mp (Finset.mem_filter.mp (Finset.mem_coe.mp hk)).1
    have hre : e i = e k := congrArg Subtype.val ((subcellEdge A).injective (Subtype.ext he))
    have hj : start.val + i ≡ start.val + k [MOD B.ringLength] :=
      congrArg Fin.val (B.injective_ringEdge hB hre)
    have hmod := hj.add_left_cancel' start.val
    change i % B.ringLength = k % B.ringLength at hmod
    rwa [Nat.mod_eq_of_lt hiN,Nat.mod_eq_of_lt hkN] at hmod

end AttainmentCarpet
