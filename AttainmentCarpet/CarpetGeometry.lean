module

public import AttainmentCarpet.Target
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Basic plane geometry for P01

The stages lie in the closed unit square, the carpet is compact, and every
point of the original perimeter survives every subdivision.
-/

public section

open Set

namespace AttainmentCarpet

/-- The two sides of each coordinate interval are included. -/
@[expose] def outerPerimeter : Set Plane :=
  {x | x ∈ stage 0 ∧ ∃ i : Fin 2, x i = 0 ∨ x i = 1}

theorem isCompact_unitSquare : IsCompact (stage 0) := by
  have h : IsCompact (univ.pi (fun _ : Fin 2 ↦ Icc (0 : ℝ) 1)) :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  convert (EuclideanSpace.equiv (𝕜 := ℝ) (ι := Fin 2)).toHomeomorph.isCompact_preimage.mpr h
  ext x
  simp only [mem_preimage, mem_pi, mem_univ, true_implies]
  rfl

theorem continuous_similarity (d : Digit) : Continuous (similarity d) := by
  unfold similarity
  have h : Continuous (fun x : Plane ↦ x) := continuous_id
  have hc : Continuous (fun _ : Plane ↦ (WithLp.toLp 2
      ![(d.val.1.val : ℝ), (d.val.2.val : ℝ)] : Plane)) := continuous_const
  exact (h.add hc).const_smul (1 / 3 : ℝ)

theorem isCompact_stage (n : ℕ) : IsCompact (stage n) := by
  induction n with
  | zero => exact isCompact_unitSquare
  | succ n ih =>
    exact isCompact_iUnion fun d : Digit ↦ ih.image (continuous_similarity d)

theorem isCompact_carpet : IsCompact carpet := by
  apply isCompact_unitSquare.of_isClosed_subset
  · exact isClosed_iInter fun n ↦ (isCompact_stage n).isClosed
  · exact iInter_subset stage 0

theorem similarity_mem_unitSquare (d : Digit) {x : Plane} (hx : x ∈ stage 0) :
    similarity d x ∈ stage 0 := by
  have digitBounds (a : Fin 3) : (a.val : ℝ) ∈ Icc 0 2 := by
    exact ⟨Nat.cast_nonneg _, Nat.cast_le.mpr (Nat.le_of_lt_succ a.isLt)⟩
  intro i
  have h := hx i
  fin_cases i
  · change x 0 ∈ Icc (0 : ℝ) 1 at h
    change (1 / 3 : ℝ) * (x 0 + d.val.1.val) ∈ Icc 0 1
    have h' := digitBounds d.val.1
    exact ⟨by linarith [h.1, h'.1], by linarith [h.2, h'.2]⟩
  · change x 1 ∈ Icc (0 : ℝ) 1 at h
    change (1 / 3 : ℝ) * (x 1 + d.val.2.val) ∈ Icc 0 1
    have h' := digitBounds d.val.2
    exact ⟨by linarith [h.1, h'.1], by linarith [h.2, h'.2]⟩

theorem stage_subset_unitSquare (n : ℕ) : stage n ⊆ stage 0 := by
  induction n with
  | zero => exact Subset.rfl
  | succ n ih =>
    intro x hx
    change x ∈ retainedUnion (stage n) at hx
    obtain ⟨d, y, hy, rfl⟩ := mem_iUnion.mp hx
    exact similarity_mem_unitSquare d (ih hy)

private theorem choose_coordinate_digit {x : ℝ} (hx : x ∈ Icc 0 1) :
    ∃ a : Fin 3, 3 * x - (a.val : ℝ) ∈ Icc 0 1 ∧
      (x = 0 → a = 0) ∧ (x = 1 → a = 2) := by
  have h0 := hx.1
  have h1 := hx.2
  by_cases h : x < 1 / 3
  · refine ⟨0, ?_, fun _ ↦ rfl, fun he ↦ False.elim ?_⟩
    · constructor <;> norm_num <;> linarith
    · linarith
  by_cases h' : x ≤ 2 / 3
  · refine ⟨1, ?_, fun he ↦ False.elim ?_, fun he ↦ False.elim ?_⟩
    · constructor <;> norm_num <;> linarith
    · rw [he] at h
      exact h (by norm_num)
    · linarith
  · refine ⟨2, ?_, fun he ↦ False.elim ?_, fun _ ↦ rfl⟩
    · constructor <;> norm_num <;> linarith
    · rw [he] at h'
      exact h' (by norm_num)

private theorem perimeter_preimage {x : Plane} (hx : x ∈ outerPerimeter) :
    ∃ d : Digit, ∃ y ∈ outerPerimeter, similarity d y = x := by
  have hx0 : x 0 ∈ Icc (0 : ℝ) 1 := hx.1 0
  have hx1 : x 1 ∈ Icc (0 : ℝ) 1 := hx.1 1
  obtain ⟨a, ha, ha0, ha1⟩ := choose_coordinate_digit hx0
  obtain ⟨b, hb, hb0, hb1⟩ := choose_coordinate_digit hx1
  obtain ⟨i, hi⟩ := hx.2
  have hd : (a, b) ≠ ((1, 1) : Fin 3 × Fin 3) := by
    intro he
    have hA := congrArg Prod.fst he
    have hB := congrArg Prod.snd he
    fin_cases i
    · rcases hi with h | h
      · exact (by decide : (0 : Fin 3) ≠ 1) ((ha0 h).symm.trans hA)
      · exact (by decide : (2 : Fin 3) ≠ 1) ((ha1 h).symm.trans hA)
    · rcases hi with h | h
      · exact (by decide : (0 : Fin 3) ≠ 1) ((hb0 h).symm.trans hB)
      · exact (by decide : (2 : Fin 3) ≠ 1) ((hb1 h).symm.trans hB)
  let d : Digit := ⟨(a, b), hd⟩
  let y : Plane := WithLp.toLp 2 ![3 * x 0 - (a.val : ℝ), 3 * x 1 - (b.val : ℝ)]
  refine ⟨d, y, ⟨?_, ?_⟩, ?_⟩
  · intro j
    fin_cases j
    · exact ha
    · exact hb
  · refine ⟨i, ?_⟩
    fin_cases i
    · change 3 * x 0 - (a.val : ℝ) = 0 ∨ 3 * x 0 - (a.val : ℝ) = 1
      rcases hi with h | h
      · change x 0 = 0 at h
        left
        norm_num [h, ha0 h]
      · change x 0 = 1 at h
        right
        norm_num [h, ha1 h]
    · change 3 * x 1 - (b.val : ℝ) = 0 ∨ 3 * x 1 - (b.val : ℝ) = 1
      rcases hi with h | h
      · change x 1 = 0 at h
        left
        norm_num [h, hb0 h]
      · change x 1 = 1 at h
        right
        norm_num [h, hb1 h]
  · apply PiLp.ext
    intro j
    fin_cases j
    · change (1 / 3 : ℝ) * (3 * x 0 - (a.val : ℝ) + (a.val : ℝ)) = x 0
      ring
    · change (1 / 3 : ℝ) * (3 * x 1 - (b.val : ℝ) + (b.val : ℝ)) = x 1
      ring

/-- The complete original perimeter belongs to every closed stage. -/
theorem outerPerimeter_subset_stage (n : ℕ) : outerPerimeter ⊆ stage n := by
  induction n with
  | zero => exact fun _ hx ↦ hx.1
  | succ n ih =>
    intro x hx
    obtain ⟨d, y, hy, rfl⟩ := perimeter_preimage hx
    exact mem_iUnion.mpr ⟨d, mem_image_of_mem _ (ih hy)⟩

theorem outerPerimeter_subset_carpet : outerPerimeter ⊆ carpet :=
  subset_iInter outerPerimeter_subset_stage

end AttainmentCarpet
