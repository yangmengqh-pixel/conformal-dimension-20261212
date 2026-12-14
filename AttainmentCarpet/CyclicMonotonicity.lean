module

public import Mathlib.Data.Finset.Card
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith

/-!
# A cyclic sequence with at most two level crossings

Starting at a minimum, the values along the cycle are nondecreasing up
to a maximum and nonincreasing from the maximum back to the minimum.
-/

public section

open Set

namespace AttainmentCarpet

/-- The levels crossed from an entry of a sequence to the next entry. -/
@[expose] def SequenceCrosses (f : ℕ → ℝ) (u : ℝ) (i : ℕ) : Prop :=
  (f i ≤ u ∧ u < f (i + 1)) ∨ (f (i + 1) ≤ u ∧ u < f i)

noncomputable instance (f : ℕ → ℝ) (u : ℝ) (i : ℕ) : Decidable (SequenceCrosses f u i) :=
  inferInstanceAs (Decidable ((f i ≤ u ∧ u < f (i + 1)) ∨ (f (i + 1) ≤ u ∧ u < f i)))

theorem exists_sequenceCrossing {f : ℕ → ℝ} {a b : ℕ} (hab : a ≤ b) {u : ℝ}
    (h : ¬ (f a ≤ u ↔ f b ≤ u)) : ∃ i ∈ Ico a b, SequenceCrosses f u i := by
  induction b, hab using Nat.le_induction with
  | base => exact (h Iff.rfl).elim
  | succ b hab ih =>
    by_cases hstep : f b ≤ u ↔ f (b + 1) ≤ u
    · obtain ⟨i, hi, hcross⟩ := ih (fun hb ↦ h (hb.trans hstep))
      exact ⟨i, ⟨hi.1, hi.2.trans (Nat.lt_succ_self b)⟩, hcross⟩
    · refine ⟨b, ⟨hab, Nat.lt_succ_self b⟩, ?_⟩
      by_cases hb : f b ≤ u
      · exact Or.inl ⟨hb, lt_of_not_ge (fun hn ↦ hstep (iff_of_true hb hn))⟩
      · exact Or.inr ⟨by
          by_contra hn
          exact hstep (iff_of_false hb hn), lt_of_not_ge hb⟩

theorem not_three_sequenceCrossings {f : ℕ → ℝ} {N a b c d : ℕ} {u : ℝ}
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) (hdN : d ≤ N)
    (hcross : ((Finset.range N).filter (SequenceCrosses f u)).card ≤ 2)
    (h₁ : ¬ (f a ≤ u ↔ f b ≤ u)) (h₂ : ¬ (f b ≤ u ↔ f c ≤ u))
    (h₃ : ¬ (f c ≤ u ↔ f d ≤ u)) : False := by
  obtain ⟨i, hi, hi'⟩ := exists_sequenceCrossing hab h₁
  obtain ⟨j, hj, hj'⟩ := exists_sequenceCrossing hbc h₂
  obtain ⟨k, hk, hk'⟩ := exists_sequenceCrossing hcd h₃
  have hij := hi.2.trans_le hj.1
  have hjk := hj.2.trans_le hk.1
  have hsub : {i, j, k} ⊆ (Finset.range N).filter (SequenceCrosses f u) := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hi.2.trans_le (hbc.trans (hcd.trans hdN))), hi'⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hj.2.trans_le (hcd.trans hdN)), hj'⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hk.2.trans_le hdN), hk'⟩
  have hcard := (Finset.card_le_card hsub).trans hcross
  rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton] at hcard
  · omega
  · simpa only [Finset.mem_singleton] using hjk.ne
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hij.ne, (hij.trans hjk).ne⟩

theorem monotone_arcs_of_at_most_two_level_crossings {f : ℕ → ℝ} {N b : ℕ}
    (hb : b ≤ N) (hclose : f N = f 0)
    (hmin : ∀ i ≤ N, f 0 ≤ f i) (hmax : ∀ i ≤ N, f i ≤ f b)
    (hrange : ∀ i ≤ N, f i ∈ Icc (0 : ℝ) 1)
    (hcuts : ∀ u ∈ Ico (0 : ℝ) 1, ((Finset.range N).filter (SequenceCrosses f u)).card ≤ 2) :
    MonotoneOn f (Icc 0 b) ∧ AntitoneOn f (Icc b N) := by
  constructor
  · intro i hi j hj hij
    by_contra! hv
    let u := (f i + f j) / 2
    have hju : f j < u := by dsimp only [u]; linarith
    have hui : u < f i := by dsimp only [u]; linarith
    have hiN := hi.2.trans hb
    have hjN := hj.2.trans hb
    have h₀ := (hmin j hjN).trans hju.le
    have hb' := hui.trans_le (hmax i hiN)
    have hu : u ∈ Ico (0 : ℝ) 1 :=
      ⟨(hrange j hjN).1.trans hju.le, hui.trans_le (hrange i hiN).2⟩
    exact not_three_sequenceCrossings hi.1 hij hj.2 hb (hcuts u hu)
      (fun he ↦ hui.not_ge (he.mp h₀)) (fun he ↦ hui.not_ge (he.mpr hju.le))
      (fun he ↦ hb'.not_ge (he.mp hju.le))
  · intro i hi j hj hij
    by_contra! hv
    let u := (f i + f j) / 2
    have hiu : f i < u := by dsimp only [u]; linarith
    have huj : u < f j := by dsimp only [u]; linarith
    have hN := (hclose.trans_le (hmin i hi.2)).trans hiu.le
    have hb' := huj.trans_le (hmax j hj.2)
    have hu : u ∈ Ico (0 : ℝ) 1 :=
      ⟨(hrange i hi.2).1.trans hiu.le, huj.trans_le (hrange j hj.2).2⟩
    exact not_three_sequenceCrossings hi.1 hij hj.2 le_rfl (hcuts u hu)
      (fun he ↦ hb'.not_ge (he.mpr hiu.le)) (fun he ↦ huj.not_ge (he.mp hiu.le))
      (fun he ↦ huj.not_ge (he.mpr hN))

end AttainmentCarpet
