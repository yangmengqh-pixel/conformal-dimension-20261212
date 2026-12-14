module

public import AttainmentCarpet.UnitFlows
import Mathlib.Tactic.Linarith

/-!
# One family of boundary laws for all side pairs

The opposite-column current and its fold share the same side laws.
Reflections and reversal give a current for every ordered pair of
distinct sides with the same bound on conjugate-power cost.
-/

public section

open Function
open scoped BigOperators

namespace AttainmentCarpet

inductive SquareSide
  | left
  | right
  | bottom
  | top
  deriving DecidableEq

namespace SquareSide

@[expose] def mirror : SquareSide → SquareSide
  | .left => .right
  | .right => .left
  | .bottom => .bottom
  | .top => .top

@[expose] def diagonal : SquareSide → SquareSide
  | .left => .bottom
  | .right => .top
  | .bottom => .left
  | .top => .right

@[expose] def mirrorEquiv (n : ℕ) : Vertex n ≃ Vertex n :=
  ⟨horizontalMirror, horizontalMirror, horizontalMirror_horizontalMirror, horizontalMirror_horizontalMirror⟩

@[expose] def diagonalEquiv (n : ℕ) : Vertex n ≃ Vertex n :=
  ⟨diagonalReflection, diagonalReflection, diagonalReflection_involution, diagonalReflection_involution⟩

/-- Take the named side to the left column. -/
@[expose] def toLeft (n : ℕ) : SquareSide → Vertex n ≃ Vertex n
  | .left => Equiv.refl _
  | .right => mirrorEquiv n
  | .bottom => diagonalEquiv n
  | .top => (diagonalEquiv n).trans (mirrorEquiv n)

@[expose] def Contains {n : ℕ} (s : SquareSide) (a : Vertex n) : Prop :=
  (s.toLeft n a).val.1.val = 0

theorem contains_left_iff {n : ℕ} (a : Vertex n) :
    Contains .left a ↔ a.val.1.val = 0 := Iff.rfl

theorem contains_right_iff {n : ℕ} (a : Vertex n) :
    Contains .right a ↔ a.val.1.val + 1 = 3 ^ n := horizontalMirror_on_left_iff a

theorem contains_bottom_iff {n : ℕ} (a : Vertex n) :
    Contains .bottom a ↔ a.val.2.val = 0 := Iff.rfl

theorem contains_top_iff {n : ℕ} (a : Vertex n) :
    Contains .top a ↔ a.val.2.val + 1 = 3 ^ n := horizontalMirror_on_left_iff (diagonalReflection a)

end SquareSide

private theorem horizontalMirror_comm_verticalMirror {n : ℕ} (a : Vertex n) :
    horizontalMirror (verticalMirror a) = verticalMirror (horizontalMirror a) := rfl

private theorem side_law_diagonal {n : ℕ} (L : Vertex n → ℝ) (s : SquareSide) (a : Vertex n) :
    L (s.diagonal.toLeft n (diagonalReflection a)) = L (s.toLeft n a) := by
  cases s <;> rfl

private theorem side_law_mirror {n : ℕ} (L : Vertex n → ℝ)
    (hL : ∀ a, L (verticalMirror a) = L a) (s : SquareSide) (a : Vertex n) :
    L (s.mirror.toLeft n (horizontalMirror a)) = L (s.toLeft n a) := by
  cases s
  · exact congrArg L (horizontalMirror_horizontalMirror a)
  · rfl
  · exact hL (diagonalReflection a)
  · exact (congrArg L (horizontalMirror_comm_verticalMirror (diagonalReflection a))).trans
      (hL (horizontalMirror (diagonalReflection a)))

private theorem side_probability {n : ℕ} {L : Vertex n → ℝ}
    (hL : IsPortProbability (fun a ↦ a.val.1.val = 0) L) (s : SquareSide) :
    IsPortProbability (SquareSide.Contains s) (fun a ↦ L (s.toLeft n a)) := by
  refine ⟨fun a ↦ hL.nonneg _, fun a h ↦ hL.support _ h, ?_⟩
  exact ((s.toLeft n).sum_comp L).trans hL.total

/-- A current realizing the difference of the prescribed laws on two sides
with a given cost bound. -/
@[expose] def HasSideFlow {n : ℕ} (W : SquareSide → Vertex n → ℝ) (q C : ℝ)
    (s t : SquareSide) : Prop :=
  ∃ J : Vertex n × Vertex n → ℝ,
    (∀ a, vertexCharge J a = W t a - W s a) ∧ ∑ e ∈ edges n, |J e| ^ q ≤ C

namespace HasSideFlow

theorem reverse {n : ℕ} {W : SquareSide → Vertex n → ℝ} {q C : ℝ}
    {s t : SquareSide} (h : HasSideFlow W q C s t) : HasSideFlow W q C t s := by
  obtain ⟨J, hcharge, hcost⟩ := h
  refine ⟨fun e ↦ -J e, fun a ↦ ?_, ?_⟩
  · rw [vertexCharge, FaceGraph.faceSum_neg, ← vertexCharge, hcharge, neg_sub]
  · simpa only [abs_neg] using hcost

theorem mirror {n : ℕ} {W : SquareSide → Vertex n → ℝ} {q C : ℝ}
    (hW : ∀ s a, W s.mirror (horizontalMirror a) = W s a)
    {s t : SquareSide} (h : HasSideFlow W q C s t) : HasSideFlow W q C s.mirror t.mirror := by
  obtain ⟨J, hcharge, hcost⟩ := h
  refine ⟨horizontalMirrorCurrent J, fun a ↦ ?_, (horizontalMirrorCurrent_cost J q).le.trans hcost⟩
  have h := vertexCharge_horizontalMirrorCurrent J (horizontalMirror a)
  have hs := hW s (horizontalMirror a)
  have ht := hW t (horizontalMirror a)
  rw [horizontalMirror_horizontalMirror, hcharge] at h
  rw [horizontalMirror_horizontalMirror] at hs ht
  rwa [← hs, ← ht] at h

theorem diagonal {n : ℕ} {W : SquareSide → Vertex n → ℝ} {q C : ℝ}
    (hW : ∀ s a, W s.diagonal (diagonalReflection a) = W s a)
    {s t : SquareSide} (h : HasSideFlow W q C s t) : HasSideFlow W q C s.diagonal t.diagonal := by
  obtain ⟨J, hcharge, hcost⟩ := h
  refine ⟨diagonalReflectionCurrent J, fun a ↦ ?_, (diagonalReflectionCurrent_cost J q).le.trans hcost⟩
  have h := vertexCharge_diagonalReflectionCurrent J (diagonalReflection a)
  have hs := hW s (diagonalReflection a)
  have ht := hW t (diagonalReflection a)
  rw [diagonalReflection_involution, hcharge] at h
  rw [diagonalReflection_involution] at hs ht
  rwa [← hs, ← ht] at h

end HasSideFlow

theorem exists_common_side_flows {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p) :
    ∃ W : SquareSide → Vertex n → ℝ,
      (∀ s, IsPortProbability (SquareSide.Contains s) (W s)) ∧
      (∀ s a, W s.mirror (horizontalMirror a) = W s a ∧
        W s.diagonal (diagonalReflection a) = W s a) ∧
      ∀ s t, s ≠ t → HasSideFlow W (p / (p - 1))
        ((2 : ℝ) ^ (p / (p - 1) - 1) * oppositeColumnCapacity n p ^ (1 - p / (p - 1))) s t := by
  obtain ⟨J, μL, μR, hL, hR, hcharge, hcost, hLR, hV⟩ :=
    exists_normalized_opposite_flow_with_symmetry hn hp
  let W (s : SquareSide) (a : Vertex n) := μL (s.toLeft n a)
  let q := p / (p - 1)
  let C := (2 : ℝ) ^ (q - 1) * oppositeColumnCapacity n p ^ (1 - q)
  have hq : 1 ≤ q := (le_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith)
  have hWM (s : SquareSide) (a : Vertex n) : W s.mirror (horizontalMirror a) = W s a :=
    side_law_mirror μL (fun a ↦ (hV a).1) s a
  have hWD (s : SquareSide) (a : Vertex n) : W s.diagonal (diagonalReflection a) = W s a :=
    side_law_diagonal μL s a
  have hright (a : Vertex n) : W .right a = μR a := by
    change μL (horizontalMirror a) = μR a
    rw [← hLR, horizontalMirror_horizontalMirror]
  have htop (a : Vertex n) : W .top a = foldedPort μR a := by
    rw [foldedPort_eq_diagonalReflection_of_right hR]
    exact hright (diagonalReflection a)
  have hLR' : HasSideFlow W q C .left .right := by
    refine ⟨J, fun a ↦ by rw [hright]; exact hcharge a, ?_⟩
    rw [hcost]
    exact le_mul_of_one_le_left
      (Real.rpow_nonneg (oppositeColumnCapacity_pos hn (zero_lt_one.trans hp).le).le _)
      (Real.one_le_rpow one_le_two (sub_nonneg.mpr hq))
  have hLT : HasSideFlow W q C .left .top := by
    refine ⟨foldedCurrent J, fun a ↦ ?_, ?_⟩
    · rw [htop, vertexCharge_foldedCurrent]
      simp only [hcharge, Finset.sum_sub_distrib]
      change foldedPort μR a - foldedPort μL a = foldedPort μR a - μL a
      rw [foldedPort_eq_of_left hL]
    · have hcost' : (∑ e ∈ edges n, |J e| ^ q) = oppositeColumnCapacity n p ^ (1 - q) := hcost
      simpa only [C, hcost'] using foldedCurrent_cost_le hq J
  have hRT : HasSideFlow W q C .right .top := hLT.mirror hWM
  have hLB : HasSideFlow W q C .left .bottom := ((hLT.diagonal hWD).mirror hWM).diagonal hWD
  have hRB : HasSideFlow W q C .right .bottom := hLB.mirror hWM
  have hBT : HasSideFlow W q C .bottom .top := hLR'.diagonal hWD
  refine ⟨W, side_probability hL, fun s a ↦ ⟨hWM s a, hWD s a⟩, fun s t hst ↦ ?_⟩
  cases s <;> cases t <;> first
  | exact (hst rfl).elim
  | exact hLR'
  | exact hLR'.reverse
  | exact hLT
  | exact hLT.reverse
  | exact hRT
  | exact hRT.reverse
  | exact hLB
  | exact hLB.reverse
  | exact hRB
  | exact hRB.reverse
  | exact hBT
  | exact hBT.reverse

end AttainmentCarpet
