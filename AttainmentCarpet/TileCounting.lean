module

public import AttainmentCarpet.StreamTransform
public import AttainmentCarpet.EdgeTiles
import AttainmentCarpet.ConjugatePower
import Mathlib.Tactic.Linarith

/-!
# Counting edge rectangles by two thresholds

At a voltage threshold and a stream threshold, the product of the
corresponding increments counts the half-open rectangles through the point.
The finite Green identity makes the sum equal to one inside the half-open box.
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet

/-- The unit step above a real level. -/
@[expose] noncomputable def levelStep (t x : ℝ) : ℝ :=
  if t < x then 1 else 0

theorem levelStep_sub_of_le {x y t : ℝ} (h : x ≤ y) :
    levelStep t y - levelStep t x = if t ∈ Ico x y then 1 else 0 := by
  by_cases hx : t < x
  · have hy : t < y := hx.trans_le h
    simp [levelStep, hx, hy, hx.not_ge]
  · by_cases hy : t < y
    · simp [levelStep, hx, hy, le_of_not_gt hx]
    · simp [levelStep, hx, hy]

theorem levelStep_sub_ne_zero_iff (t x y : ℝ) :
    levelStep t y - levelStep t x ≠ 0 ↔ t ∈ Ico (min x y) (max x y) := by
  rcases le_total x y with hxy | hyx
  · rw [levelStep_sub_of_le hxy, min_eq_left hxy, max_eq_right hxy]
    split_ifs <;> simp_all
  · rw [← neg_sub, levelStep_sub_of_le hyx, min_eq_right hyx, max_eq_left hyx]
    split_ifs <;> simp_all

/-- The edge tile with the lower endpoints included and the upper endpoints
excluded. Degenerate tiles are empty in this convention. -/
@[expose] noncomputable def halfOpenEdgeTile {n : ℕ} (h : Vertex n → ℝ) (S : ℕ → ℕ → ℝ)
    (e : Vertex n × Vertex n) : Set (ℝ × ℝ) :=
  let a := S (rightCorner e).val.1 (rightCorner e).val.2
  let b := S (leftCorner e).val.1 (leftCorner e).val.2
  Ico (min (h e.1) (h e.2)) (max (h e.1) (h e.2)) ×ˢ Ico (min a b) (max a b)

noncomputable instance {n : ℕ} (h : Vertex n → ℝ) (S : ℕ → ℕ → ℝ)
    (e : Vertex n × Vertex n) (z : ℝ × ℝ) : Decidable (z ∈ halfOpenEdgeTile h S e) := by
  unfold halfOpenEdgeTile
  infer_instance

private theorem threshold_product_of_ordered {x y a b u v : ℝ}
    (hxy : x ≤ y) (hab : a ≤ b) :
    (levelStep u y - levelStep u x) * (levelStep v b - levelStep v a) =
      if (u, v) ∈ Ico x y ×ˢ Ico a b then 1 else 0 := by
  rw [levelStep_sub_of_le hxy, levelStep_sub_of_le hab]
  simp only [mem_prod]
  by_cases hu : u ∈ Ico x y <;> by_cases hv : v ∈ Ico a b <;> simp [hu, hv]

theorem threshold_product_eq_tile {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    {e : Vertex n × Vertex n} (he : e ∈ edges n) (u v : ℝ) :
    rotatedCurrent (fun i j ↦ levelStep v (S i j)) e *
      (levelStep u (h e.2) - levelStep u (h e.1)) =
      if (u, v) ∈ halfOpenEdgeTile h S e then 1 else 0 := by
  let a := S (rightCorner e).val.1 (rightCorner e).val.2
  let b := S (leftCorner e).val.1 (leftCorner e).val.2
  have hr : b - a = signedPower p (h e.2 - h e.1) := hS.rotatedCurrent_eq he
  change (levelStep v b - levelStep v a) * (levelStep u (h e.2) - levelStep u (h e.1)) =
    if (u, v) ∈ Ico (min (h e.1) (h e.2)) (max (h e.1) (h e.2)) ×ˢ
      Ico (min a b) (max a b) then 1 else 0
  rcases le_total (h e.1) (h e.2) with hxy | hyx
  · have hab : a ≤ b := by
      apply sub_nonneg.mp
      rw [hr]
      simpa only [signedPower_zero] using
        (strictMono_signedPower hp).monotone (sub_nonneg.mpr hxy)
    rw [mul_comm]
    simpa only [min_eq_left hxy, max_eq_right hxy,
      min_eq_left hab, max_eq_right hab] using
      (threshold_product_of_ordered (u := u) (v := v) hxy hab)
  · have hba : b ≤ a := by
      apply sub_nonpos.mp
      rw [hr]
      simpa only [signedPower_zero] using
        (strictMono_signedPower hp).monotone (sub_nonpos.mpr hyx)
    rw [mul_comm, ← neg_sub (levelStep u (h e.1)), ← neg_sub (levelStep v a), neg_mul_neg]
    simpa only [min_eq_right hyx, max_eq_left hyx,
      min_eq_right hba, max_eq_left hba] using
      (threshold_product_of_ordered (u := u) (v := v) hyx hba)

/-- The half-open voltage-stream tiles cover their half-open box exactly once.
At each voltage in `[0,1)`, there are no half-open tiles outside the stream range. -/
theorem count_halfOpenEdgeTiles {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 ≤ S 0 (3 ^ n)) {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) :
    ((edges n).filter (fun e ↦ (u, v) ∈ halfOpenEdgeTile h S e)).card =
      if v ∈ Ico (S 0 0) (S 0 (3 ^ n)) then 1 else 0 := by
  classical
  have hg : HasElectrodeValues (fun a ↦ levelStep u (h a)) := by
    constructor
    · intro a ha
      change levelStep u (h a) = 0
      rw [hh.1 a ha]
      simp [levelStep, hu.1.not_gt]
    · intro a ha
      change levelStep u (h a) = 1
      rw [hh.2 a ha]
      simp [levelStep, hu.2]
  have hs := (hS.comp (levelStep v)).pairing_eq_height hn hg
  change (∑ e ∈ edges n, rotatedCurrent (fun i j ↦ levelStep v (S i j)) e *
    (levelStep u (h e.2) - levelStep u (h e.1))) = _ at hs
  have hsum : (∑ e ∈ edges n, if (u, v) ∈ halfOpenEdgeTile h S e then (1 : ℝ) else 0) =
      if v ∈ Ico (S 0 0) (S 0 (3 ^ n)) then 1 else 0 := by
    calc
      _ = ∑ e ∈ edges n, rotatedCurrent (fun i j ↦ levelStep v (S i j)) e *
          (levelStep u (h e.2) - levelStep u (h e.1)) :=
        Finset.sum_congr rfl fun e he ↦ (threshold_product_eq_tile hp hS he u v).symm
      _ = _ := hs.trans (levelStep_sub_of_le hheight)
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one] at hsum
  by_cases hv : v ∈ Ico (S 0 0) (S 0 (3 ^ n)) <;>
    simp only [hv, ite_true, ite_false] at hsum ⊢ <;> exact_mod_cast hsum

private theorem halfOpenEdgeTile_stream_range {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 ≤ S 0 (3 ^ n)) {e : Vertex n × Vertex n} (he : e ∈ edges n)
    {u v : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (hm : (u, v) ∈ halfOpenEdgeTile h S e) :
    v ∈ Ico (S 0 0) (S 0 (3 ^ n)) := by
  have hcount := count_halfOpenEdgeTiles hn hp hh hS hheight (v := v) hu
  by_contra hv
  rw [ite_eq_right hv] at hcount
  exact (Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨he, hm⟩⟩).ne' hcount

theorem gridStream_corner_values_of_nonflat_edge {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 ≤ S 0 (3 ^ n)) {e : Vertex n × Vertex n} (he : e ∈ edges n)
    (hne : h e.1 ≠ h e.2) :
    S (rightCorner e).val.1 (rightCorner e).val.2 ∈ Icc (S 0 0) (S 0 (3 ^ n)) ∧
      S (leftCorner e).val.1 (leftCorner e).val.2 ∈ Icc (S 0 0) (S 0 (3 ^ n)) := by
  let a := S (rightCorner e).val.1 (rightCorner e).val.2
  let b := S (leftCorner e).val.1 (leftCorner e).val.2
  have hab : a ≠ b := by
    intro hab
    have hr : b - a = signedPower p (h e.2 - h e.1) := hS.rotatedCurrent_eq he
    rw [hab, sub_self, ← signedPower_zero p] at hr
    have h' := (strictMono_signedPower hp).injective hr
    exact hne (sub_eq_zero.mp h'.symm).symm
  have huv : min (h e.1) (h e.2) < max (h e.1) (h e.2) := min_lt_max.mpr hne
  have hu : min (h e.1) (h e.2) ∈ Ico (0 : ℝ) 1 :=
    ⟨le_min (hrange e.1).1 (hrange e.2).1,
      huv.trans_le (max_le (hrange e.1).2 (hrange e.2).2)⟩
  have hv (v : ℝ) (hv : v ∈ Ico (min a b) (max a b)) : v ∈ Ico (S 0 0) (S 0 (3 ^ n)) :=
    halfOpenEdgeTile_stream_range hn hp hh hS hheight he hu ⟨⟨le_rfl, huv⟩, hv⟩
  have hlo := (hv _ ⟨le_rfl, min_lt_max.mpr hab⟩).1
  have hhi : max a b ≤ S 0 (3 ^ n) := by
    by_contra! h
    have ht : max (min a b) (S 0 (3 ^ n)) ∈ Ico (min a b) (max a b) :=
      ⟨le_max_left _ _, max_lt (min_lt_max.mpr hab) h⟩
    exact (not_lt_of_ge (le_max_right _ _)) (hv _ ht).2
  exact ⟨⟨hlo.trans (min_le_left _ _), (le_max_left _ _).trans hhi⟩,
    ⟨hlo.trans (min_le_right _ _), (le_max_right _ _).trans hhi⟩⟩

theorem gridStream_within_boundary {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hleft : MonotoneOn (S 0) (Iic (3 ^ n)))
    (hright : MonotoneOn (S (3 ^ n)) (Iic (3 ^ n))) :
    ∀ i ≤ 3 ^ n, ∀ j ≤ 3 ^ n, S i j ∈ Icc (S 0 0) (S 0 (3 ^ n)) := by
  classical
  let J : Vertex n × Vertex n → ℝ := fun e ↦ signedPower p (h e.2 - h e.1)
  have hzero : (0 : ℕ) ≤ 3 ^ n := Nat.zero_le _
  have hend : (3 : ℕ) ^ n ∈ Iic (3 ^ n) := mem_Iic.mpr le_rfl
  have hheight : S 0 0 ≤ S 0 (3 ^ n) := hleft (mem_Iic.mpr hzero) hend hzero
  intro i hi j hj
  by_cases hi₀ : i = 0
  · subst i
    exact ⟨hleft (mem_Iic.mpr hzero) (mem_Iic.mpr hj) (Nat.zero_le _),
      hleft (mem_Iic.mpr hj) hend hj⟩
  by_cases him : i = 3 ^ n
  · subst i
    rw [← hS.bottom _ le_rfl, ← hS.top _ le_rfl]
    exact ⟨hright (mem_Iic.mpr hzero) (mem_Iic.mpr hj) (Nat.zero_le _),
      hright (mem_Iic.mpr hj) hend hj⟩
  induction j with
  | zero =>
    rw [hS.bottom _ hi]
    exact ⟨le_rfl, hheight⟩
  | succ j ih =>
    have hjm : j < 3 ^ n := hj
    have hd := hS.upStep i (by omega) (by omega) j hjm
    by_cases hz : S i (j + 1) = S i j
    · rw [hz]
      exact ih hjm.le
    have hne : horizontalCurrent J i j ≠ 0 := by
      intro he
      exact hz (sub_eq_zero.mp (hd.trans he))
    have he : ∃ e ∈ edges n, CrossesUpward e i j := by
      by_contra! he
      exact hne (Finset.sum_eq_zero fun e hm ↦ ite_eq_right (he e hm))
    obtain ⟨e, he, hc⟩ := he
    rw [horizontalCurrent_of_crosses _ he hc] at hd
    have hn' : h e.1 ≠ h e.2 := by
      intro heq
      rw [heq, sub_self, signedPower_zero] at hd
      exact hz (sub_eq_zero.mp hd)
    have hB := (gridStream_corner_values_of_nonflat_edge hn hp hh hrange hS hheight he hn').2
    obtain ⟨_, h₂, h₃, _⟩ := hc
    simpa only [leftCorner, h₂, h₃] using hB

theorem edgeTiles_cover {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 < S 0 (3 ^ n))
    (hleft : MonotoneOn (S 0) (Iic (3 ^ n)))
    (hright : MonotoneOn (S (3 ^ n)) (Iic (3 ^ n))) :
    (⋃ e ∈ edges n, edgeTile h hS.faceValues e) = Icc 0 1 ×ˢ Icc (S 0 0) (S 0 (3 ^ n)) := by
  classical
  have hr := gridStream_within_boundary hn hp hh hrange hS hleft hright
  apply Subset.antisymm
  · refine iUnion₂_subset fun e _ z hz ↦ ?_
    have hL := hr _ (leftCorner e).property.1 _ (leftCorner e).property.2
    have hR := hr _ (rightCorner e).property.1 _ (rightCorner e).property.2
    simp only [edgeTile, leftFace, rightFace, IsGridStream.faceValues_mk, mem_prod, uIcc] at hz
    exact ⟨⟨(le_min (hrange e.1).1 (hrange e.2).1).trans hz.1.1,
        hz.1.2.trans (max_le (hrange e.1).2 (hrange e.2).2)⟩,
      ⟨(le_min hR.1 hL.1).trans hz.2.1, hz.2.2.trans (max_le hR.2 hL.2)⟩⟩
  · have hcover : Ico (0 : ℝ) 1 ×ˢ Ico (S 0 0) (S 0 (3 ^ n)) ⊆
        ⋃ e ∈ edges n, edgeTile h hS.faceValues e := by
      rintro ⟨u, v⟩ ⟨hu, hv⟩
      have hc := count_halfOpenEdgeTiles hn hp hh hS hheight.le (v := v) hu
      rw [ite_eq_left hv] at hc
      obtain ⟨e, he⟩ := Finset.card_pos.mp (by rw [hc]; exact Nat.one_pos)
      obtain ⟨hem, hmem⟩ := Finset.mem_filter.mp he
      refine mem_iUnion₂.mpr ⟨e, hem, ?_⟩
      simp only [edgeTile, leftFace, rightFace, IsGridStream.faceValues_mk, uIcc]
      exact ⟨Ico_subset_Icc_self hmem.1, Ico_subset_Icc_self hmem.2⟩
    have hclosed : IsClosed (⋃ e ∈ edges n, edgeTile h hS.faceValues e) :=
      isClosed_biUnion_finset (fun e _ ↦ (isCompact_edgeTile h hS.faceValues e).isClosed)
    simpa only [closure_prod_eq, closure_Ico (zero_ne_one : (0 : ℝ) ≠ 1),
      closure_Ico hheight.ne] using closure_minimal hcover hclosed

/-- Distinct retained edges give closed rectangles with disjoint interiors. -/
theorem edgeTiles_disjoint_interiors {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 ≤ S 0 (3 ^ n)) {e f : Vertex n × Vertex n}
    (he : e ∈ edges n) (hf : f ∈ edges n) (hef : e ≠ f) :
    Disjoint (interior (edgeTile h hS.faceValues e)) (interior (edgeTile h hS.faceValues f)) := by
  classical
  have open_subset (g : Vertex n × Vertex n) :
      interior (edgeTile h hS.faceValues g) ⊆ halfOpenEdgeTile h S g := by
    intro z hz
    simp only [edgeTile, leftFace, rightFace, IsGridStream.faceValues_mk, interior_prod_eq,
      uIcc, interior_Icc, mem_prod] at hz
    exact ⟨⟨hz.1.1.le, hz.1.2⟩, ⟨hz.2.1.le, hz.2.2⟩⟩
  rw [Set.disjoint_left]
  rintro ⟨u, v⟩ heu hfu
  have hm := open_subset e heu
  have hu : u ∈ Ico (0 : ℝ) 1 := by
    have hcoord : u ∈ Ico (min (h e.1) (h e.2)) (max (h e.1) (h e.2)) := hm.1
    exact ⟨(le_min (hrange e.1).1 (hrange e.2).1).trans hcoord.1,
      hcoord.2.trans_le (max_le (hrange e.1).2 (hrange e.2).2)⟩
  have hv := halfOpenEdgeTile_stream_range hn hp hh hS hheight he hu hm
  have hc := count_halfOpenEdgeTiles hn hp hh hS hheight (v := v) hu
  rw [ite_eq_left hv] at hc
  obtain ⟨g, hg⟩ := Finset.card_eq_one.mp hc
  have he' : e ∈ (edges n).filter (fun g ↦ (u, v) ∈ halfOpenEdgeTile h S g) :=
    Finset.mem_filter.mpr ⟨he, hm⟩
  have hf' : f ∈ (edges n).filter (fun g ↦ (u, v) ∈ halfOpenEdgeTile h S g) :=
    Finset.mem_filter.mpr ⟨hf, open_subset f hfu⟩
  rw [hg] at he' hf'
  exact hef ((Finset.mem_singleton.mp he').trans (Finset.mem_singleton.mp hf').symm)

/-- A minimizing voltage and its stream give a tiling of the box with height
equal to the opposite-column capacity. -/
theorem exists_voltage_edge_tiling {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p) :
    ∃ (h : Vertex n → ℝ) (s : GridFace n → ℝ),
      HasElectrodeValues h ∧ (∀ a, h a ∈ Icc (0 : ℝ) 1) ∧
      voltageEnergy p h = oppositeColumnCapacity n p ∧
      (∀ e ∈ edges n, s (leftFace e) - s (rightFace e) = signedPower p (h e.2 - h e.1)) ∧
      (⋃ e ∈ edges n, edgeTile h s e) = Icc 0 1 ×ˢ Icc 0 (oppositeColumnCapacity n p) ∧
      (∀ e ∈ edges n, ∀ f ∈ edges n, e ≠ f →
        Disjoint (interior (edgeTile h s e)) (interior (edgeTile h s f))) := by
  have hp₀ : 0 ≤ p := (zero_lt_one.trans hp).le
  obtain ⟨h, hh, hrange, henergy⟩ := exists_voltageEnergy_minimizer hn hp₀
  have hmin (g : Vertex n → ℝ) (hg : HasElectrodeValues g) :
      voltageEnergy p h ≤ voltageEnergy p g :=
    henergy.le.trans (oppositeColumnCapacity_le_energy hg)
  obtain ⟨S, hS, hbot, htop, hleft, hright⟩ :=
    exists_normalized_voltage_stream hn hp hh hrange hmin
  have hheight : S 0 0 < S 0 (3 ^ n) := by
    rw [hbot, htop, henergy]
    exact oppositeColumnCapacity_pos hn hp₀
  refine ⟨h, hS.faceValues, hh, hrange, henergy, ?_, ?_, ?_⟩
  · intro e he
    rw [leftFace, rightFace, IsGridStream.faceValues_mk, IsGridStream.faceValues_mk]
    exact hS.rotatedCurrent_eq he
  · simpa only [hbot, htop, henergy] using edgeTiles_cover hn hp hh hrange hS hheight hleft hright
  · intro e he f hf hef
    exact edgeTiles_disjoint_interiors hn hp hh hrange hS hheight.le he hf hef

end AttainmentCarpet
