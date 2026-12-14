module

public import AttainmentCarpet.TileCounting
public import AttainmentCarpet.CurrentPaths
import Mathlib.Tactic.NormNum

/-!
# Current paths at fixed stream height

Thresholding a stream gives a new conservative current. Its active edges
point towards increasing voltage and can be extended in both directions
to the corresponding electrodes.
-/

public section

open Relation Set SimpleGraph

namespace AttainmentCarpet

/-- The current obtained by taking the rotated difference of the stream
threshold at height `v`. -/
@[expose] noncomputable def sliceCurrent {n : ℕ} (S : ℕ → ℕ → ℝ) (v : ℝ)
    (e : Vertex n × Vertex n) : ℝ :=
  rotatedCurrent (fun i j ↦ levelStep v (S i j)) e

theorem sliceCurrent_ne_zero_iff {n : ℕ} (S : ℕ → ℕ → ℝ) (v : ℝ)
    (e : Vertex n × Vertex n) :
    let a := S (rightCorner e).val.1 (rightCorner e).val.2
    let b := S (leftCorner e).val.1 (leftCorner e).val.2
    sliceCurrent S v e ≠ 0 ↔ v ∈ Ico (min a b) (max a b) :=
  levelStep_sub_ne_zero_iff v _ _

theorem follows_sliceCurrent_voltage_increasing {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    {v : ℝ} {a b : Vertex n} (hab : FollowsCurrent (sliceCurrent S v) a b) :
    h a < h b := by
  have hlo {e : Vertex n × Vertex n} (he : e ∈ edges n) (hl : 0 < sliceCurrent S v e) :
      h e.1 < h e.2 := by
    by_contra! hle
    have hs : signedPower p (h e.2 - h e.1) ≤ 0 := by
      simpa only [signedPower_zero] using
        (strictMono_signedPower hp).monotone (sub_nonpos.mpr hle)
    have hr := hS.rotatedCurrent_eq he
    have h' : S (leftCorner e).val.1 (leftCorner e).val.2 ≤
        S (rightCorner e).val.1 (rightCorner e).val.2 := sub_nonpos.mp (hr.trans_le hs)
    rw [sliceCurrent, rotatedCurrent, ← neg_sub, levelStep_sub_of_le h'] at hl
    split_ifs at hl <;> norm_num at hl
  have hhi {e : Vertex n × Vertex n} (he : e ∈ edges n) (hl : sliceCurrent S v e < 0) :
      h e.2 < h e.1 := by
    by_contra! hle
    have hs : 0 ≤ signedPower p (h e.2 - h e.1) := by
      simpa only [signedPower_zero] using
        (strictMono_signedPower hp).monotone (sub_nonneg.mpr hle)
    have hr := hS.rotatedCurrent_eq he
    have h' : S (rightCorner e).val.1 (rightCorner e).val.2 ≤
        S (leftCorner e).val.1 (leftCorner e).val.2 := sub_nonneg.mp (hs.trans_eq hr.symm)
    rw [sliceCurrent, rotatedCurrent, levelStep_sub_of_le h'] at hl
    split_ifs at hl <;> norm_num at hl
  rcases hab with ⟨he, he'⟩ | ⟨he, he'⟩
  · exact hlo he he'
  · exact hhi he he'

theorem horizontal_current_edge_extends_to_electrodes {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    {v : ℝ} {a b : Vertex n} (hab : FollowsCurrent (sliceCurrent S v) a b) :
    ∃ l r : Vertex n, l.val.1.val = 0 ∧ r.val.1.val + 1 = 3 ^ n ∧
      ReflTransGen (FollowsCurrent (sliceCurrent S v)) l a ∧
      ReflTransGen (FollowsCurrent (sliceCurrent S v)) b r := by
  have hT : IsGridStream (sliceCurrent S v) (fun i j ↦ levelStep v (S i j)) :=
    hS.comp (levelStep v)
  have hinc (x y : Vertex n) (hx : FollowsCurrent (sliceCurrent S v) x y) :
      h x < h y := follows_sliceCurrent_voltage_increasing hp hS hx
  have hleft (x y : Vertex n) (hxy : FollowsCurrent (sliceCurrent S v) x y)
      (hx : x.val.1.val ≠ 0) : vertexCharge (sliceCurrent S v) x = 0 := by
    apply hT.charge_eq_zero x hx
    intro hx'
    exact ((hinc x y hxy).not_ge) ((hrange y).2.trans_eq (hh.2 x hx').symm)
  have hright (x y : Vertex n) (hxy : FollowsCurrent (sliceCurrent S v) x y)
      (hy : y.val.1.val + 1 ≠ 3 ^ n) : vertexCharge (sliceCurrent S v) y = 0 := by
    apply hT.charge_eq_zero y _ hy
    intro hy'
    exact ((hinc x y hxy).not_ge) ((hh.1 y hy').trans_le (hrange x).1)
  obtain ⟨l, hl, hla⟩ := current_path_from_electrode h hinc hleft hab
  obtain ⟨r, hr, hbr⟩ := current_path_to_electrode h hinc hright hab
  exact ⟨l, r, hl, hr, hla, hbr⟩

private theorem halfOpenEdgeTile_of_horizontal_step {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    {v u : ℝ} {a b : Vertex n} (hab : FollowsCurrent (sliceCurrent S v) a b)
    (hu : u ∈ Ico (h a) (h b)) :
    ∃ e ∈ edges n, (u, v) ∈ halfOpenEdgeTile h S e ∧
      (if 0 < sliceCurrent S v e then e else e.swap) = (a, b) := by
  have h₀ : levelStep u (h a) = 0 := by simp [levelStep, hu.1.not_gt]
  have h₁ : levelStep u (h b) = 1 := by simp [levelStep, hu.2]
  rcases hab with ⟨he, hpos⟩ | ⟨he, hneg⟩
  · refine ⟨(a, b), he, ?_, ite_eq_left hpos⟩
    by_contra ht
    have heq := threshold_product_eq_tile hp hS he u v
    change sliceCurrent S v (a, b) * (levelStep u (h b) - levelStep u (h a)) = _ at heq
    rw [h₀, h₁, sub_zero, mul_one, ite_eq_right ht] at heq
    exact hpos.ne' heq
  · refine ⟨(b, a), he, ?_, ite_eq_right hneg.not_gt⟩
    by_contra ht
    have heq := threshold_product_eq_tile hp hS he u v
    change sliceCurrent S v (b, a) * (levelStep u (h a) - levelStep u (h b)) = _ at heq
    rw [h₀, h₁, zero_sub, mul_neg_one, ite_eq_right ht, neg_eq_zero] at heq
    exact hneg.ne heq

/-- Every horizontal section in the half-open stream range uses one
voltage-increasing path from the left electrode to the right electrode.
At a stream level distinct from all face values, these are exactly the
edges whose tiles straddle that horizontal line. -/
theorem exists_horizontal_slice_path {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    {v : ℝ} (hv : v ∈ Ico (S 0 0) (S 0 (3 ^ n))) :
    ∃ l r : Vertex n, l.val.1.val = 0 ∧ r.val.1.val + 1 = 3 ^ n ∧
      ∃ w : (sideGraph n).Walk l r, w.IsPath ∧
        ∀ a b, FollowsCurrent (sliceCurrent S v) a b ↔
          ∃ d ∈ w.darts, d.fst = a ∧ d.snd = b := by
  have hheight : S 0 0 ≤ S 0 (3 ^ n) := hv.1.trans hv.2.le
  have hcount (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) :
      ((edges n).filter (fun e ↦ (u, v) ∈ halfOpenEdgeTile h S e)).card = 1 := by
    simpa only [hv, ite_true] using count_halfOpenEdgeTiles hn hp hh hS hheight (v := v) hu
  obtain ⟨e, he⟩ := Finset.card_pos.mp
    (show 0 < ((edges n).filter (fun e ↦ ((0 : ℝ), v) ∈ halfOpenEdgeTile h S e)).card from
      (hcount 0 ⟨le_rfl, zero_lt_one⟩).symm ▸ Nat.one_pos)
  obtain ⟨hem, ht⟩ := Finset.mem_filter.mp he
  have hJ : sliceCurrent S v e ≠ 0 := by
    intro hz
    have heq := threshold_product_eq_tile hp hS hem 0 v
    change sliceCurrent S v e * _ = _ at heq
    rw [hz, zero_mul, ite_eq_left ht] at heq
    exact zero_ne_one heq
  obtain ⟨a, b, hab⟩ : ∃ a b, FollowsCurrent (sliceCurrent S v) a b := by
    rcases lt_or_gt_of_ne hJ with hneg | hpos
    · exact ⟨e.2, e.1, Or.inr ⟨hem, hneg⟩⟩
    · exact ⟨e.1, e.2, Or.inl ⟨hem, hpos⟩⟩
  obtain ⟨l, r, hl, hr, hla, hbr⟩ := horizontal_current_edge_extends_to_electrodes
    hp hh hrange hS hab
  obtain ⟨w, hw⟩ := exists_walk_following_relation
    (fun _ _ hstep ↦ hstep.adj) (hla.trans (hbr.head hab))
  have hinc (x y : Vertex n) (hxy : FollowsCurrent (sliceCurrent S v) x y) :
      h x < h y := follows_sliceCurrent_voltage_increasing hp hS hxy
  refine ⟨l, r, hl, hr, w, isPath_of_increasingWalk h w (fun e he ↦ hinc _ _ (hw e he)), ?_⟩
  intro x y
  constructor
  · intro hxy
    have hu : h x ∈ Ico (0 : ℝ) 1 :=
      ⟨(hrange x).1, (hinc x y hxy).trans_le (hrange y).2⟩
    have hu' : h x ∈ Ico (h l) (h r) := by rw [hh.1 l hl, hh.2 r hr]; exact hu
    obtain ⟨d, hd, hud⟩ := exists_walk_dart_at_level h w hu'
    obtain ⟨e, he, he', hdir⟩ := halfOpenEdgeTile_of_horizontal_step hp hS hxy
      ⟨le_rfl, hinc x y hxy⟩
    obtain ⟨f, hf, hf', hdir'⟩ := halfOpenEdgeTile_of_horizontal_step hp hS (hw d hd) hud
    obtain ⟨g, hg⟩ := Finset.card_eq_one.mp (hcount (h x) hu)
    have hem : e ∈ (edges n).filter (fun k ↦ (h x, v) ∈ halfOpenEdgeTile h S k) :=
      Finset.mem_filter.mpr ⟨he, he'⟩
    have hfm : f ∈ (edges n).filter (fun k ↦ (h x, v) ∈ halfOpenEdgeTile h S k) :=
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
