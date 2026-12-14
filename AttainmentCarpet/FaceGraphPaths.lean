module

public import AttainmentCarpet.DiscreteComparison
import Mathlib.Order.WellFoundedSet
import Mathlib.Tactic.Linarith

/-!
# Paths following a finite current on an incidence graph

Conservation continues a path at an incoming edge. A strictly increasing
potential guarantees termination. The two endpoints of a finite path
can be found this way in either orientation.
-/

public section

open Relation Set
open scoped BigOperators

namespace AttainmentCarpet.FaceGraph

variable {E F : Type*} (D : FaceGraph E F)

/-- Traversing an original edge in the direction of positive current. -/
@[expose] def Follows (J : E → ℝ) (a b : F) : Prop :=
  ∃ e ∈ D.edges,
    (D.right e = a ∧ D.left e = b ∧ 0 < J e) ∨
      (D.left e = a ∧ D.right e = b ∧ J e < 0)

theorem follows_neg_iff {J : E → ℝ} {a b : F} :
    D.Follows (fun e ↦ -J e) a b ↔ D.Follows J b a := by
  constructor <;> rintro ⟨e, he, ⟨h₁, h₂, hs⟩ | ⟨h₁, h₂, hs⟩⟩
  · exact ⟨e, he, Or.inr ⟨h₂, h₁, neg_pos.mp hs⟩⟩
  · exact ⟨e, he, Or.inl ⟨h₂, h₁, neg_lt_zero.mp hs⟩⟩
  · exact ⟨e, he, Or.inr ⟨h₂, h₁, neg_lt_zero.mpr hs⟩⟩
  · exact ⟨e, he, Or.inl ⟨h₂, h₁, neg_pos.mpr hs⟩⟩

theorem faceSum_neg (J : E → ℝ) (a : F) :
    D.faceSum (fun e ↦ -J e) a = -D.faceSum J a := by
  classical
  rw [faceSum, faceSum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro e _
  split_ifs <;> linarith

theorem exists_outgoing_of_incoming {J : E → ℝ} {a b : F}
    (hab : D.Follows J a b) (hb : D.faceSum J b = 0) : ∃ c, D.Follows J b c := by
  classical
  by_contra! hstop
  have hab' : a ≠ b := fun he ↦ hstop b (he ▸ hab)
  let term (e : E) : ℝ := by
    classical
    exact (if D.left e = b then J e else 0) - (if D.right e = b then J e else 0)
  have hnon (e : E) (he : e ∈ D.edges) : 0 ≤ term e := by
    have h₁ : (if D.right e = b then J e else 0) ≤ 0 := by
      by_cases her : D.right e = b
      · rw [ite_eq_left her]
        exact le_of_not_gt (fun h ↦ hstop (D.left e) ⟨e, he, Or.inl ⟨her, rfl, h⟩⟩)
      · rw [ite_eq_right her]
    have h₂ : 0 ≤ (if D.left e = b then J e else 0) := by
      by_cases hel : D.left e = b
      · rw [ite_eq_left hel]
        exact le_of_not_gt (fun h ↦ hstop (D.right e) ⟨e, he, Or.inr ⟨hel, rfl, h⟩⟩)
      · rw [ite_eq_right hel]
    exact sub_nonneg.mpr (h₁.trans h₂)
  obtain ⟨e, he, ⟨hr, hl, hs⟩ | ⟨hl, hr, hs⟩⟩ := hab
  · have hpos : 0 < term e := by simpa [term, hl, hr, hab'] using hs
    exact (Finset.sum_pos' hnon ⟨e, he, hpos⟩).ne' hb
  · have hpos : 0 < term e := by simpa [term, hl, hr, hab'] using hs
    exact (Finset.sum_pos' hnon ⟨e, he, hpos⟩).ne' hb

theorem exists_incoming_of_outgoing {J : E → ℝ} {a b : F}
    (hab : D.Follows J a b) (ha : D.faceSum J a = 0) : ∃ c, D.Follows J c a := by
  have hc : D.faceSum (fun e ↦ -J e) a = 0 := by rw [D.faceSum_neg, ha, neg_zero]
  obtain ⟨c, hc⟩ := D.exists_outgoing_of_incoming (D.follows_neg_iff.mpr hab) hc
  exact ⟨c, D.follows_neg_iff.mp hc⟩

theorem current_path_to_terminal [Finite F] {J : E → ℝ}
    (f : F → ℝ) (hf : ∀ a b, D.Follows J a b → f a < f b)
    {P : F → Prop} (hzero : ∀ a b, D.Follows J a b → ¬ P b → D.faceSum J b = 0)
    {a b : F} (hab : D.Follows J a b) :
    ∃ c, P c ∧ ReflTransGen (D.Follows J) b c := by
  have hwf : WellFounded (fun x y : F ↦ f y < f x) := by
    apply (wellFoundedOn_range (f := fun x ↦ (show ℝᵒᵈ from f x)) (r := (· < ·))).mp
    exact (Set.finite_range _).wellFoundedOn
  induction b using hwf.induction generalizing a with
  | h b ih =>
    by_cases h : P b
    · exact ⟨b, h, ReflTransGen.refl⟩
    obtain ⟨c, hbc⟩ := D.exists_outgoing_of_incoming hab (hzero a b hab h)
    obtain ⟨d, hd, hcd⟩ := ih c (hf b c hbc) hbc
    exact ⟨d, hd, (ReflTransGen.single hbc).trans hcd⟩

theorem current_path_from_terminal [Finite F] {J : E → ℝ}
    (f : F → ℝ) (hf : ∀ a b, D.Follows J a b → f a < f b)
    {P : F → Prop} (hzero : ∀ a b, D.Follows J a b → ¬ P a → D.faceSum J a = 0)
    {a b : F} (hab : D.Follows J a b) :
    ∃ c, P c ∧ ReflTransGen (D.Follows J) c a := by
  have hf' (x y : F) (hxy : D.Follows (fun e ↦ -J e) x y) :
      -f x < -f y := neg_lt_neg (hf y x (D.follows_neg_iff.mp hxy))
  have hzero' (x y : F) (hxy : D.Follows (fun e ↦ -J e) x y) (hy : ¬ P y) :
      D.faceSum (fun e ↦ -J e) y = 0 := by
    rw [D.faceSum_neg, hzero y x (D.follows_neg_iff.mp hxy) hy, neg_zero]
  obtain ⟨c, hc, hac⟩ := D.current_path_to_terminal (fun x ↦ -f x) hf' hzero'
    (D.follows_neg_iff.mpr hab)
  exact ⟨c, hc, reflTransGen_swap.mp (ReflTransGen.mono
    (fun _ _ hxy ↦ D.follows_neg_iff.mp hxy) a c hac)⟩

end AttainmentCarpet.FaceGraph
