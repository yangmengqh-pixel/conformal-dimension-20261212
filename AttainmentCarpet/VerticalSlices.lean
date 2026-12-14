module

public import AttainmentCarpet.DualCharge
public import AttainmentCarpet.CurrentPaths
public import AttainmentCarpet.TileCounting

/-!
# Current paths at fixed voltage

Thresholded voltage increments give a current on the dual quotient. Their
direction has strictly increasing stream value. The dual charge calculation
continues each active edge to the bottom and top classes.
-/

public section

open Relation Set SimpleGraph

namespace AttainmentCarpet

/-- A face class has a representative in the bottom grid row. -/
@[expose] def IsBottomGridFace {n : ℕ} (a : GridFace n) : Prop :=
  ∃ (i : ℕ) (hi : i ≤ 3 ^ n), Quot.mk _ ⟨(i, 0), hi, Nat.zero_le _⟩ = a

/-- A face class has a representative in the top grid row. -/
@[expose] def IsTopGridFace {n : ℕ} (a : GridFace n) : Prop :=
  ∃ (i : ℕ) (hi : i ≤ 3 ^ n), Quot.mk _ ⟨(i, 3 ^ n), hi, le_rfl⟩ = a

theorem bottom_gridFace_value {n : ℕ} {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S) {a : GridFace n} (ha : IsBottomGridFace a) :
    hS.faceValues a = S 0 0 := by
  obtain ⟨i, hi, rfl⟩ := ha
  rw [IsGridStream.faceValues_mk]
  exact hS.bottom i hi

theorem top_gridFace_value {n : ℕ} {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S) {a : GridFace n} (ha : IsTopGridFace a) :
    hS.faceValues a = S 0 (3 ^ n) := by
  obtain ⟨i, hi, rfl⟩ := ha
  rw [IsGridStream.faceValues_mk]
  exact hS.top i hi

instance (n : ℕ) : Finite (GridFace n) := by
  have : Finite (GridCorner n) := by
    let f (z : GridCorner n) : Fin (3 ^ n + 1) × Fin (3 ^ n + 1) :=
      (⟨z.val.1, Nat.lt_succ_of_le z.property.1⟩, ⟨z.val.2, Nat.lt_succ_of_le z.property.2⟩)
    exact Finite.of_injective f (fun a b h ↦
      Subtype.ext (Prod.ext (congrArg (fun z ↦ z.1.val) h) (congrArg (fun z ↦ z.2.val) h)))
  exact Finite.of_surjective (Quot.mk _) Quot.mk_surjective

/-- The dual current obtained by thresholding at a voltage level `u`. -/
@[expose] noncomputable def voltageSliceCurrent {n : ℕ} (h : Vertex n → ℝ) (u : ℝ)
    (e : Vertex n × Vertex n) : ℝ :=
  levelStep u (h e.2) - levelStep u (h e.1)

theorem follows_voltageSliceCurrent_stream_increasing {n : ℕ} {p : ℝ}
    {h : Vertex n → ℝ} {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    {u : ℝ} {a b : GridFace n} (hab : (dualFaceGraph n).Follows (voltageSliceCurrent h u) a b) :
    hS.faceValues a < hS.faceValues b := by
  obtain ⟨e, he, ⟨ha, hb, hpos⟩ | ⟨ha, hb, hneg⟩⟩ := hab
  · have hlt : h e.1 < h e.2 := by
      by_contra! hle
      rw [voltageSliceCurrent, ← neg_sub, levelStep_sub_of_le hle] at hpos
      split_ifs at hpos <;> norm_num at hpos
    have hs := signedPower_pos (p := p) (sub_pos.mpr hlt)
    have heq := hS.rotatedCurrent_eq he
    change (dualFaceGraph n).right e = a at ha
    change (dualFaceGraph n).left e = b at hb
    rw [← ha, ← hb]
    simp only [dualFaceGraph, leftFace, rightFace, IsGridStream.faceValues_mk]
    exact sub_pos.mp (heq.trans_gt hs)
  · have hlt : h e.2 < h e.1 := by
      by_contra! hle
      rw [voltageSliceCurrent, levelStep_sub_of_le hle] at hneg
      split_ifs at hneg <;> norm_num at hneg
    have hs := signedPower_neg_of_neg (p := p) (sub_neg.mpr hlt)
    have heq := hS.rotatedCurrent_eq he
    rw [← ha, ← hb]
    simp only [dualFaceGraph, leftFace, rightFace, IsGridStream.faceValues_mk]
    exact sub_neg.mp (heq.trans_lt hs)

theorem vertical_current_edge_extends_to_boundary {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hleft : MonotoneOn (S 0) (Iic (3 ^ n))) (hright : MonotoneOn (S (3 ^ n)) (Iic (3 ^ n)))
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) {a b : GridFace n}
    (hab : (dualFaceGraph n).Follows (voltageSliceCurrent h u) a b) :
    ∃ l r : GridFace n, IsBottomGridFace l ∧ IsTopGridFace r ∧
      ReflTransGen ((dualFaceGraph n).Follows (voltageSliceCurrent h u)) l a ∧
      ReflTransGen ((dualFaceGraph n).Follows (voltageSliceCurrent h u)) b r := by
  have hg : HasElectrodeValues (fun x ↦ levelStep u (h x)) := by
    constructor
    · intro a ha
      change levelStep u (h a) = 0
      simp [hh.1 a ha, levelStep, hu.1.not_gt]
    · intro a ha
      change levelStep u (h a) = 1
      simp [hh.2 a ha, levelStep, hu.2]
  have hinc (x y : GridFace n) (hxy : (dualFaceGraph n).Follows (voltageSliceCurrent h u) x y) :
      hS.faceValues x < hS.faceValues y :=
    follows_voltageSliceCurrent_stream_increasing hS hxy
  have hval (x : GridFace n) : hS.faceValues x ∈ Icc (S 0 0) (S 0 (3 ^ n)) := by
    induction x using Quot.ind with
    | mk x =>
      rw [IsGridStream.faceValues_mk]
      exact gridStream_within_boundary hn hp hh hrange hS hleft hright _ x.property.1 _ x.property.2
  have hcharge (x : GridFace n) (hbot : ¬ IsBottomGridFace x) (htop : ¬ IsTopGridFace x) :
      (dualFaceGraph n).faceSum (voltageSliceCurrent h u) x = 0 :=
    dual_charge_eq_zero_of_avoids_rows hn hg x
      (fun i hi heq ↦ hbot ⟨i, hi, heq⟩) (fun i hi heq ↦ htop ⟨i, hi, heq⟩)
  have hbottom (x y : GridFace n) (hxy : (dualFaceGraph n).Follows (voltageSliceCurrent h u) x y)
      (hx : ¬ IsBottomGridFace x) : (dualFaceGraph n).faceSum (voltageSliceCurrent h u) x = 0 := by
    apply hcharge x hx
    intro ht
    exact (hinc x y hxy).not_ge ((hval y).2.trans_eq (top_gridFace_value hS ht).symm)
  have htop (x y : GridFace n) (hxy : (dualFaceGraph n).Follows (voltageSliceCurrent h u) x y)
      (hy : ¬ IsTopGridFace y) : (dualFaceGraph n).faceSum (voltageSliceCurrent h u) y = 0 := by
    refine hcharge y (fun hb ↦ ?_) hy
    exact (hinc x y hxy).not_ge ((bottom_gridFace_value hS hb).trans_le (hval x).1)
  obtain ⟨l, hl, hla⟩ := (dualFaceGraph n).current_path_from_terminal hS.faceValues hinc hbottom hab
  obtain ⟨r, hr, hbr⟩ := (dualFaceGraph n).current_path_to_terminal hS.faceValues hinc htop hab
  exact ⟨l, r, hl, hr, hla, hbr⟩

/-- The undirected support graph of the dual voltage-threshold current. -/
@[expose] def verticalSliceGraph {n : ℕ} (h : Vertex n → ℝ) (u : ℝ) :
    SimpleGraph (GridFace n) where
  Adj a b := a ≠ b ∧ ((dualFaceGraph n).Follows (voltageSliceCurrent h u) a b ∨
    (dualFaceGraph n).Follows (voltageSliceCurrent h u) b a)
  symm := by
    constructor
    exact fun _ _ hab ↦ ⟨hab.1.symm, hab.2.symm⟩
  loopless := by
    constructor
    exact fun _ hab ↦ hab.1 rfl

private theorem halfOpenEdgeTile_of_vertical_step {n : ℕ} {p : ℝ}
    {h : Vertex n → ℝ} {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    {u v : ℝ} {a b : GridFace n} (hab : (dualFaceGraph n).Follows (voltageSliceCurrent h u) a b)
    (hv : v ∈ Ico (hS.faceValues a) (hS.faceValues b)) :
    ∃ e ∈ edges n, (u, v) ∈ halfOpenEdgeTile h S e ∧
      (if 0 < voltageSliceCurrent h u e
        then (rightFace e, leftFace e) else (leftFace e, rightFace e)) = (a, b) := by
  have hlt : hS.faceValues a < hS.faceValues b :=
    follows_voltageSliceCurrent_stream_increasing hS hab
  obtain ⟨e, he, hedir⟩ := hab
  change e ∈ edges n at he
  refine ⟨e, he, ?_, ?_⟩
  · have hne : voltageSliceCurrent h u e ≠ 0 := by
      rcases hedir with ⟨_, _, h⟩ | ⟨_, _, h⟩
      · exact h.ne'
      · exact h.ne
    have hu := (levelStep_sub_ne_zero_iff u (h e.1) (h e.2)).mp hne
    have hv' : v ∈ Ico (min (hS.faceValues (rightFace e)) (hS.faceValues (leftFace e)))
        (max (hS.faceValues (rightFace e)) (hS.faceValues (leftFace e))) := by
      rcases hedir with ⟨ha, hb, _⟩ | ⟨ha, hb, _⟩
      · change rightFace e = a at ha
        change leftFace e = b at hb
        simpa only [ha, hb, min_eq_left hlt.le, max_eq_right hlt.le] using hv
      · change leftFace e = a at ha
        change rightFace e = b at hb
        simpa only [ha, hb, min_eq_right hlt.le, max_eq_left hlt.le] using hv
    refine ⟨hu, ?_⟩
    simpa only [leftFace, rightFace, IsGridStream.faceValues_mk] using hv'
  · rcases hedir with ⟨ha, hb, h⟩ | ⟨ha, hb, h⟩
    · rw [ite_eq_left h]
      exact Prod.ext ha hb
    · rw [ite_eq_right h.not_gt]
      exact Prod.ext ha hb

/-- Every vertical section at voltage in `[0,1)` follows one simple path
through the dual face classes from bottom to top, with strictly increasing
stream. The half-open convention agrees with straddling at regular levels. -/
theorem exists_vertical_slice_path {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 < S 0 (3 ^ n))
    (hleft : MonotoneOn (S 0) (Iic (3 ^ n))) (hright : MonotoneOn (S (3 ^ n)) (Iic (3 ^ n)))
    {u : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    ∃ l r : GridFace n, IsBottomGridFace l ∧ IsTopGridFace r ∧
      ∃ w : (verticalSliceGraph h u).Walk l r, w.IsPath ∧
        ∀ a b, (dualFaceGraph n).Follows (voltageSliceCurrent h u) a b ↔
          ∃ d ∈ w.darts, d.fst = a ∧ d.snd = b := by
  have hcount (v : ℝ) (hv : v ∈ Ico (S 0 0) (S 0 (3 ^ n))) :
      ((edges n).filter (fun e ↦ (u, v) ∈ halfOpenEdgeTile h S e)).card = 1 := by
    simpa only [hv, ite_true] using count_halfOpenEdgeTiles hn hp hh hS hheight.le (v := v) hu
  obtain ⟨e, he⟩ := Finset.card_pos.mp
    (show 0 < ((edges n).filter (fun e ↦ (u, S 0 0) ∈ halfOpenEdgeTile h S e)).card from
      (hcount (S 0 0) ⟨le_rfl, hheight⟩).symm ▸ Nat.one_pos)
  obtain ⟨hem, ht⟩ := Finset.mem_filter.mp he
  have hJ : voltageSliceCurrent h u e ≠ 0 := by
    intro hz
    have heq := threshold_product_eq_tile hp hS hem u (S 0 0)
    change _ * voltageSliceCurrent h u e = _ at heq
    rw [hz, mul_zero, ite_eq_left ht] at heq
    exact zero_ne_one heq
  obtain ⟨a, b, hab⟩ : ∃ a b, (dualFaceGraph n).Follows (voltageSliceCurrent h u) a b := by
    rcases lt_or_gt_of_ne hJ with hneg | hpos
    · exact ⟨leftFace e, rightFace e, e, hem, Or.inr ⟨rfl, rfl, hneg⟩⟩
    · exact ⟨rightFace e, leftFace e, e, hem, Or.inl ⟨rfl, rfl, hpos⟩⟩
  obtain ⟨l, r, hl, hr, hla, hbr⟩ := vertical_current_edge_extends_to_boundary
    hn hp hh hrange hS hleft hright hu hab
  have hinc (x y : GridFace n) (hxy : (dualFaceGraph n).Follows (voltageSliceCurrent h u) x y) :
      hS.faceValues x < hS.faceValues y := follows_voltageSliceCurrent_stream_increasing hS hxy
  have hadj (x y : GridFace n) (hxy : (dualFaceGraph n).Follows (voltageSliceCurrent h u) x y) :
      (verticalSliceGraph h u).Adj x y := ⟨fun hEq ↦ (hinc x y hxy).ne (congrArg _ hEq), Or.inl hxy⟩
  obtain ⟨w, hw⟩ := exists_walk_following_relation hadj (hla.trans (hbr.head hab))
  refine ⟨l, r, hl, hr, w, isPath_of_increasingWalk hS.faceValues w
    (fun e he ↦ hinc _ _ (hw e he)), ?_⟩
  intro x y
  constructor
  · intro hxy
    have hx : hS.faceValues x ∈ Ico (hS.faceValues l) (hS.faceValues r) := by
      rw [bottom_gridFace_value hS hl, top_gridFace_value hS hr]
      have hval (a : GridFace n) : hS.faceValues a ∈ Icc (S 0 0) (S 0 (3 ^ n)) := by
        induction a using Quot.ind with
        | mk a =>
          rw [IsGridStream.faceValues_mk]
          exact gridStream_within_boundary hn hp hh hrange hS hleft hright _
            a.property.1 _ a.property.2
      exact ⟨(hval x).1, (hinc x y hxy).trans_le (hval y).2⟩
    obtain ⟨d, hd, hud⟩ := exists_walk_dart_at_level hS.faceValues w hx
    obtain ⟨e, he, he', hdir⟩ := halfOpenEdgeTile_of_vertical_step hS hxy ⟨le_rfl, hinc x y hxy⟩
    obtain ⟨f, hf, hf', hdir'⟩ := halfOpenEdgeTile_of_vertical_step hS (hw d hd) hud
    have hx' : hS.faceValues x ∈ Ico (S 0 0) (S 0 (3 ^ n)) := by
      simpa only [bottom_gridFace_value hS hl, top_gridFace_value hS hr] using hx
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp (hcount (hS.faceValues x) hx')
    have hem : e ∈ (edges n).filter (fun k ↦ (u, hS.faceValues x) ∈ halfOpenEdgeTile h S k) :=
      Finset.mem_filter.mpr ⟨he, he'⟩
    have hfm : f ∈ (edges n).filter (fun k ↦ (u, hS.faceValues x) ∈ halfOpenEdgeTile h S k) :=
      Finset.mem_filter.mpr ⟨hf, hf'⟩
    rw [hg] at hem hfm
    have hef := (Finset.mem_singleton.mp hem).trans (Finset.mem_singleton.mp hfm).symm
    subst f
    have hEq := hdir'.symm.trans hdir
    exact ⟨d, hd, congrArg Prod.fst hEq, congrArg Prod.snd hEq⟩
  · rintro ⟨d, hd, h₁, h₂⟩
    rw [← h₁, ← h₂]
    exact hw d hd

end AttainmentCarpet
