module

public import AttainmentCarpet.VerticalSlices

/-!
# A voltage level crosses a face at most twice

The half-open tiling counts actual edges, retaining multiplicity even
when two edges have the same endpoints in the dual quotient.
-/

public section

open Set

namespace AttainmentCarpet

/-- Give a cut edge the orientation of increasing stream. -/
@[expose] noncomputable def voltageSliceEnds {n : ℕ} (h : Vertex n → ℝ) (u : ℝ)
    (e : Vertex n × Vertex n) : GridFace n × GridFace n :=
  if 0 < voltageSliceCurrent h u e
    then (rightFace e, leftFace e) else (leftFace e, rightFace e)

theorem voltageSliceEnds_follows {n : ℕ} {h : Vertex n → ℝ} {u : ℝ}
    {e : Vertex n × Vertex n} (he : e ∈ edges n) (ha : voltageSliceCurrent h u e ≠ 0) :
    (dualFaceGraph n).Follows (voltageSliceCurrent h u)
      (voltageSliceEnds h u e).1 (voltageSliceEnds h u e).2 := by
  rcases lt_or_gt_of_ne ha with h | h
  · rw [voltageSliceEnds, ite_eq_right h.not_gt]
    exact ⟨e, he, Or.inr ⟨rfl, rfl, h⟩⟩
  · rw [voltageSliceEnds, ite_eq_left h]
    exact ⟨e, he, Or.inl ⟨rfl, rfl, h⟩⟩

theorem halfOpenTile_of_voltageSliceEnds {n : ℕ} {p : ℝ}
    {h : Vertex n → ℝ} {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    {u v : ℝ} {e : Vertex n × Vertex n} (he : e ∈ edges n)
    (hactive : voltageSliceCurrent h u e ≠ 0)
    (hv : v ∈ Ico (hS.faceValues (voltageSliceEnds h u e).1)
      (hS.faceValues (voltageSliceEnds h u e).2)) :
    (u, v) ∈ halfOpenEdgeTile h S e := by
  refine ⟨(levelStep_sub_ne_zero_iff u (h e.1) (h e.2)).mp hactive, ?_⟩
  have hinc := follows_voltageSliceCurrent_stream_increasing hS (voltageSliceEnds_follows he hactive)
  change v ∈ Ico (min (hS.faceValues (rightFace e)) (hS.faceValues (leftFace e)))
    (max (hS.faceValues (rightFace e)) (hS.faceValues (leftFace e)))
  rcases lt_or_gt_of_ne hactive with hneg | hpos
  · rw [voltageSliceEnds, ite_eq_right hneg.not_gt] at hv hinc
    simpa only [min_eq_right hinc.le, max_eq_left hinc.le] using hv
  · rw [voltageSliceEnds, ite_eq_left hpos] at hv hinc
    simpa only [min_eq_left hinc.le, max_eq_right hinc.le] using hv

private theorem eq_of_two_halfOpenTiles {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 ≤ S 0 (3 ^ n)) {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    {e f : Vertex n × Vertex n} (he : e ∈ edges n) (hf : f ∈ edges n)
    (hte : (u, v) ∈ halfOpenEdgeTile h S e) (htf : (u, v) ∈ halfOpenEdgeTile h S f) :
    e = f := by
  let T := (edges n).filter (fun e ↦ (u, v) ∈ halfOpenEdgeTile h S e)
  have hT : T.card ≤ 1 := by
    rw [show T.card = _ from count_halfOpenEdgeTiles hn hp hh hS hheight hu]
    split_ifs <;> omega
  exact Finset.card_le_one.mp hT _ (Finset.mem_filter.mpr ⟨he, hte⟩) _
    (Finset.mem_filter.mpr ⟨hf, htf⟩)

theorem eq_of_voltageSliceEdges_same_start {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 ≤ S 0 (3 ^ n)) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    {e f : Vertex n × Vertex n} (he : e ∈ edges n) (hf : f ∈ edges n)
    (hae : voltageSliceCurrent h u e ≠ 0) (haf : voltageSliceCurrent h u f ≠ 0)
    (hsame : (voltageSliceEnds h u e).1 = (voltageSliceEnds h u f).1) :
    e = f := by
  have he' := follows_voltageSliceCurrent_stream_increasing hS (voltageSliceEnds_follows he hae)
  have hf' := follows_voltageSliceCurrent_stream_increasing hS (voltageSliceEnds_follows hf haf)
  exact eq_of_two_halfOpenTiles hn hp hh hS hheight hu he hf
    (halfOpenTile_of_voltageSliceEnds hS he hae ⟨le_rfl, he'⟩)
    (halfOpenTile_of_voltageSliceEnds hS hf haf
      ⟨(congrArg hS.faceValues hsame).ge, (congrArg hS.faceValues hsame).trans_lt hf'⟩)

theorem eq_of_voltageSliceEdges_same_end {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 ≤ S 0 (3 ^ n)) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    {e f : Vertex n × Vertex n} (he : e ∈ edges n) (hf : f ∈ edges n)
    (hae : voltageSliceCurrent h u e ≠ 0) (haf : voltageSliceCurrent h u f ≠ 0)
    (hsame : (voltageSliceEnds h u e).2 = (voltageSliceEnds h u f).2) :
    e = f := by
  have he' := follows_voltageSliceCurrent_stream_increasing hS (voltageSliceEnds_follows he hae)
  have hf' := follows_voltageSliceCurrent_stream_increasing hS (voltageSliceEnds_follows hf haf)
  have hEq := congrArg hS.faceValues hsame
  have hV := max_lt he' (hf'.trans_eq hEq.symm)
  exact eq_of_two_halfOpenTiles hn hp hh hS hheight hu he hf
    (halfOpenTile_of_voltageSliceEnds hS he hae ⟨le_max_left _ _, hV⟩)
    (halfOpenTile_of_voltageSliceEnds hS hf haf ⟨le_max_right _ _, hV.trans_eq hEq⟩)

theorem card_activeEdges_incident_le_two {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 ≤ S 0 (3 ^ n)) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1)
    (a : GridFace n) [DecidableEq (GridFace n)] :
    ((edges n).filter (fun e ↦ voltageSliceCurrent h u e ≠ 0 ∧
      (leftFace e = a ∨ rightFace e = a))).card ≤ 2 := by
  classical
  let L := (edges n).filter (fun e ↦ voltageSliceCurrent h u e ≠ 0 ∧
    (voltageSliceEnds h u e).1 = a)
  let R := (edges n).filter (fun e ↦ voltageSliceCurrent h u e ≠ 0 ∧
    (voltageSliceEnds h u e).2 = a)
  have hL : L.card ≤ 1 := Finset.card_le_one.mpr (by
    intro e he f hf
    obtain ⟨he, hae, hse⟩ := Finset.mem_filter.mp he
    obtain ⟨hf, haf, hsf⟩ := Finset.mem_filter.mp hf
    exact eq_of_voltageSliceEdges_same_start hn hp hh hS hheight hu he hf hae haf (hse.trans hsf.symm))
  have hR : R.card ≤ 1 := Finset.card_le_one.mpr (by
    intro e he f hf
    obtain ⟨he, hae, hse⟩ := Finset.mem_filter.mp he
    obtain ⟨hf, haf, hsf⟩ := Finset.mem_filter.mp hf
    exact eq_of_voltageSliceEdges_same_end hn hp hh hS hheight hu he hf hae haf (hse.trans hsf.symm))
  have hsub : (edges n).filter (fun e ↦ voltageSliceCurrent h u e ≠ 0 ∧
      (leftFace e = a ∨ rightFace e = a)) ⊆ L ∪ R := by
    intro e he
    obtain ⟨hem, hne, hface⟩ := Finset.mem_filter.mp he
    have hdir : (voltageSliceEnds h u e).1 = a ∨ (voltageSliceEnds h u e).2 = a := by
      unfold voltageSliceEnds
      split_ifs
      · exact hface.symm
      · exact hface
    exact Finset.mem_union.mpr (hdir.elim (fun h ↦ Or.inl (Finset.mem_filter.mpr ⟨hem, hne, h⟩))
      (fun h ↦ Or.inr (Finset.mem_filter.mpr ⟨hem, hne, h⟩)))
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))

end AttainmentCarpet
