module

public import AttainmentCarpet.SubcellStream
public import AttainmentCarpet.TileAreaBudget
public import AttainmentCarpet.CellMetric

/-!
# Rectangles of the restricted and rescaled network

The corner labels are inherited from the whole graph. In particular
the formula does not identify distinct exterior wedges of a restriction.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace AttainmentCarpet

/-- A tile defined directly from the voltage and the stream at its two grid corners. -/
@[expose] def cornerTile {n : ℕ} (h : Vertex n → ℝ) (s : ℕ → ℕ → ℝ)
    (e : Vertex n × Vertex n) : Set (ℝ × ℝ) :=
  uIcc (h e.1) (h e.2) ×ˢ
    uIcc (s (rightCorner e).val.1 (rightCorner e).val.2)
      (s (leftCorner e).val.1 (leftCorner e).val.2)

theorem volume_interior_cornerTile {n : ℕ} (h : Vertex n → ℝ) (s : ℕ → ℕ → ℝ)
    (e : Vertex n × Vertex n) : volume (interior (cornerTile h s e)) = volume (cornerTile h s e) :=
  volume_interior_closed_rectangle _ _ _ _

theorem volume_cornerTile {n : ℕ} {p : ℝ} (hp : 0 < p) (h : Vertex n → ℝ) (s : ℕ → ℕ → ℝ)
    (e : Vertex n × Vertex n) (hs : rotatedCurrent s e = signedPower p (h e.2 - h e.1)) :
    volume (cornerTile h s e) = ENNReal.ofReal (|h e.2 - h e.1| ^ p) := by
  change ((volume : Measure ℝ).prod volume) (cornerTile h s e) = _
  unfold cornerTile
  rw [Measure.prod_prod, Real.volume_interval, Real.volume_interval]
  change ENNReal.ofReal |h e.2 - h e.1| * ENNReal.ofReal |rotatedCurrent s e| = _
  rw [hs, ← ENNReal.ofReal_mul (abs_nonneg _), tile_area hp]

private theorem affine_monotone (c : ℝ) {t : ℝ} (ht : 0 < t) :
    Monotone (fun u : ℝ ↦ (u - c) / t) := fun _ _ h ↦
  div_le_div_of_nonneg_right (sub_le_sub_right h c) ht.le

private theorem affine_interval_interior {a b c x t : ℝ} (ht : 0 < t)
    (hx : x ∈ interior (uIcc ((a - c) / t) ((b - c) / t))) :
    t * x + c ∈ interior (uIcc a b) := by
  have H := affine_monotone c ht
  simp only [uIcc, interior_Icc, mem_Ioo] at hx ⊢
  have hm : (min a b - c) / t = min ((a - c) / t) ((b - c) / t) := H.map_min
  have hM : (max a b - c) / t = max ((a - c) / t) ((b - c) / t) := H.map_max
  rw [← hm, ← hM] at hx
  exact ⟨by linarith only [(div_lt_iff₀ ht).mp hx.1], by linarith only [(lt_div_iff₀ ht).mp hx.2]⟩

theorem restricted_cornerTiles_disjoint_interiors {k m : ℕ} (A : Vertex k) (p : ℝ)
    {t : ℝ} (ht : 0 < t) (h₀ S₀ : ℝ) (H : Vertex (k + m) → ℝ) (S : ℕ → ℕ → ℝ)
    (hS : IsGridStream (fun e ↦ signedPower p (H e.2 - H e.1)) S)
    (hd : PairwiseDisjoint (↑(edges (k + m))) (interior ∘ edgeTile H hS.faceValues)) :
    let g (b : Vertex m) := (H (subcellVertex A b) - h₀) / t
    let s (i j : ℕ) := (S (3 ^ m * gridIndex A 0 + i) (3 ^ m * gridIndex A 1 + j) - S₀) / t ^ (p-1)
    PairwiseDisjoint (↑(edges m)) (interior ∘ cornerTile g s) := by
  let g (b : Vertex m) := (H (subcellVertex A b) - h₀) / t
  let s (i j : ℕ) := (S (3 ^ m * gridIndex A 0 + i) (3 ^ m * gridIndex A 1 + j) - S₀) / t ^ (p-1)
  have ht' : 0 < t ^ (p - 1) := Real.rpow_pos_of_pos ht _
  have hmap (e : ↥(edges m)) (z : ℝ × ℝ) (hz : z ∈ interior (cornerTile g s e.val)) :
      (t * z.1 + h₀, t ^ (p - 1) * z.2 + S₀) ∈ interior (edgeTile H hS.faceValues (subcellEdge A e).val) := by
    let r := rightCorner e.val
    let l := leftCorner e.val
    have hr : s r.val.1 r.val.2 =
        (hS.faceValues (rightFace (subcellEdge A e).val) - S₀) / t ^ (p - 1) := by
      change _ = (S (rightCorner (subcellEdge A e).val).val.1 (rightCorner (subcellEdge A e).val).val.2 - S₀) / _
      rw [← subcellCorner_rightCorner]
      rfl
    have hl : s l.val.1 l.val.2 =
        (hS.faceValues (leftFace (subcellEdge A e).val) - S₀) / t ^ (p - 1) := by
      change _ = (S (leftCorner (subcellEdge A e).val).val.1 (leftCorner (subcellEdge A e).val).val.2 - S₀) / _
      rw [← subcellCorner_leftCorner]
      rfl
    rw [cornerTile, interior_prod_eq] at hz
    rw [edgeTile, interior_prod_eq]
    have hz' : z.2 ∈ interior (uIcc (s r.val.1 r.val.2) (s l.val.1 l.val.2)) := hz.2
    rw [hr, hl] at hz'
    exact ⟨affine_interval_interior ht hz.1, affine_interval_interior ht' hz'⟩
  change PairwiseDisjoint (↑(edges m)) (interior ∘ cornerTile g s)
  intro e he f hf hne
  let e' := subcellEdge A ⟨e, he⟩
  let f' := subcellEdge A ⟨f, hf⟩
  have hne' : e'.val ≠ f'.val := fun h ↦ hne ((subcellEdgeEmbedding A).injective h)
  apply Set.disjoint_left.mpr
  intro z hz hw
  exact Set.disjoint_left.mp (hd e'.property f'.property hne') (hmap ⟨e, he⟩ z hz) (hmap ⟨f, hf⟩ z hw)

theorem restricted_cornerTile_volume {k m : ℕ} (A : Vertex k) {p : ℝ} (hp : 0 < p)
    {t : ℝ} (ht : 0 < t) (h₀ S₀ : ℝ) (H : Vertex (k + m) → ℝ) (S : ℕ → ℕ → ℝ)
    (hS : IsGridStream (fun e ↦ signedPower p (H e.2 - H e.1)) S) (e : ↥(edges m)) :
    let g (b : Vertex m) := (H (subcellVertex A b) - h₀) / t
    let s (i j : ℕ) := (S (3 ^ m * gridIndex A 0 + i) (3 ^ m * gridIndex A 1 + j) - S₀) / t ^ (p-1)
    volume (cornerTile g s e.val) = ENNReal.ofReal (|g e.val.2 - g e.val.1| ^ p) :=
  volume_cornerTile hp _ _ _ (rotatedCurrent_rescale_subcell A p ht h₀ S₀ H S
    (fun _ he ↦ hS.rotatedCurrent_eq he) e)

theorem cornerTile_subset_closedBall_of_limits {n : ℕ} {h : Vertex n → ℝ} {S : ℕ → ℕ → ℝ}
    (e : ↥(edges n)) (z : ℝ × ℝ) {ε : ℝ}
    (hU : |h e.val.1 - z.1| ≤ ε ∧ |h e.val.2 - z.1| ≤ ε)
    (hS : ∀ i j : ℕ, i ≤ 1 → j ≤ 1 →
      |S (gridIndex e.val.1 0 + i) (gridIndex e.val.1 1 + j) - z.2| ≤ ε) :
    cornerTile h S e.val ⊆ Metric.closedBall z ε := by
  have hLeft : |S (leftCorner e.val).val.1 (leftCorner e.val).val.2 - z.2| ≤ ε := by
    rcases (Finset.mem_filter.mp e.property).2 with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · change |S e.val.2.val.1.val (e.val.1.val.2.val + 1) - z.2| ≤ ε
      rw [hx]
      exact hS 1 1 (by decide) (by decide)
    · change |S e.val.2.val.1.val (e.val.1.val.2.val + 1) - z.2| ≤ ε
      rw [hx]
      have h := hS 0 1 (by decide) (by decide)
      rw [Nat.add_zero] at h
      exact h
  have hRight : |S (rightCorner e.val).val.1 (rightCorner e.val).val.2 - z.2| ≤ ε := by
    rcases (Finset.mem_filter.mp e.property).2 with ⟨hx, hy⟩ | ⟨hy, hx⟩
    · change |S (e.val.1.val.1.val + 1) e.val.2.val.2.val - z.2| ≤ ε
      rw [hy]
      have h := hS 1 0 (by decide) (by decide)
      rw [Nat.add_zero] at h
      exact h
    · change |S (e.val.1.val.1.val + 1) e.val.2.val.2.val - z.2| ≤ ε
      rw [hy]
      exact hS 1 1 (by decide) (by decide)
  have hInterval {u v w c : ℝ} (hu : |u - c| ≤ ε) (hv : |v - c| ≤ ε)
      (hw : w ∈ uIcc u v) : |w - c| ≤ ε := by
    obtain ⟨hul, huh⟩ := abs_le.mp hu
    obtain ⟨hvl, hvh⟩ := abs_le.mp hv
    have hmin : c - ε ≤ min u v := le_min (by linarith) (by linarith)
    have hmax : max u v ≤ c + ε := max_le (by linarith) (by linarith)
    exact abs_le.mpr ⟨by linarith only [hmin.trans hw.1], by linarith only [hw.2.trans hmax]⟩
  intro w hw
  rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
  exact ⟨hInterval hU.1 hU.2 hw.1, hInterval hRight hLeft hw.2⟩

end AttainmentCarpet
