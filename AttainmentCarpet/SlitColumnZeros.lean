module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith

/-!
# Propagation of zero columns across slit intervals

A null exceptional set is fixed for the entire rectangle. Each slit
has a constant value and gives a neighborhood in the base on which
the good columns have a single type.
-/

public section

open MeasureTheory Set

namespace AttainmentCarpet

theorem exists_good_in_open_interval {N : Set ℝ} (hN : volume N = 0)
    {a b : ℝ} (hab : a < b) : ∃ t ∈ Ioo a b, t ∉ N := by
  by_contra! h
  have hμ : volume (Ioo a b) ≤ 0 := (measure_mono h).trans_eq hN
  rw [Real.volume_Ioo] at hμ
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).not_ge hμ

theorem good_columns_constant_zero_type
    (H : ℝ × ℝ → ℝ) {a b c d : ℝ} {N : Set ℝ} (hN : volume N = 0)
    (hcol : ∀ t ∈ Ioo a b, t ∉ N → ∀ u ∈ Ioo c d, ∀ v ∈ Ioo c d,
      (H (t,u) = 0 ↔ H (t,v) = 0))
    (hslit : ∀ t ∈ Ioo a b, ∃ l r s : ℝ, t ∈ Ioo l r ∧ s ∈ Ioo c d ∧
      ∀ u ∈ Ioo l r, u ∈ Ioo a b → H (u,s) = H (t,s)) :
    (∀ t ∈ Ioo a b, t ∉ N → ∀ s ∈ Ioo c d, H (t,s) = 0) ∨
    (∀ t ∈ Ioo a b, t ∉ N → ∀ s ∈ Ioo c d, H (t,s) ≠ 0) := by
  let Z (t : ℝ) := ∀ s ∈ Ioo c d, H (t,s) = 0
  let P (t : ℝ) := ∀ s ∈ Ioo c d, H (t,s) ≠ 0
  let region (F : ℝ → Prop) : Set ℝ := {t | t ∈ Ioo a b ∧ ∃ l r : ℝ, t ∈ Ioo l r ∧
    ∀ u ∈ Ioo l r, u ∈ Ioo a b → u ∉ N → F u}
  have hopen (F : ℝ → Prop) : IsOpen (region F) := by
    apply isOpen_iff_forall_mem_open.mpr
    rintro t ⟨ht, l, r, htr, h⟩
    exact ⟨Ioo l r ∩ Ioo a b, (fun u hu ↦ ⟨hu.2, l, r, hu.1, h⟩),
      isOpen_Ioo.inter isOpen_Ioo, ⟨htr, ht⟩⟩
  have hcover : Ioo a b ⊆ region Z ∪ region P := by
    intro t ht
    obtain ⟨l, r, s, htr, hs, h⟩ := hslit t ht
    by_cases hz : H (t,s) = 0
    · exact Or.inl ⟨ht, l, r, htr, fun u hu huv hN' v hv ↦
        (hcol u huv hN' s hs v hv).mp ((h u hu huv).trans hz)⟩
    · exact Or.inr ⟨ht, l, r, htr, fun u hu huv hN' v hv he ↦
        hz ((h u hu huv).symm.trans ((hcol u huv hN' s hs v hv).mpr he))⟩
  have hdisj : Disjoint (region Z) (region P) := by
    apply Set.disjoint_left.mpr
    rintro t ⟨ht, l, r, htr, hZ⟩ ⟨_, l', r', htr', hP⟩
    have hl : max a (max l l') < t := max_lt ht.1 (max_lt htr.1 htr'.1)
    have hr : t < min b (min r r') := lt_min ht.2 (lt_min htr.2 htr'.2)
    obtain ⟨u, hu, hn⟩ := exists_good_in_open_interval hN (hl.trans hr)
    have huI : u ∈ Ioo a b := ⟨(le_max_left _ _).trans_lt hu.1, hu.2.trans_le (min_le_left _ _)⟩
    have hu₁ : u ∈ Ioo l r := ⟨((le_max_left l l').trans (le_max_right _ _)).trans_lt hu.1,
      hu.2.trans_le ((min_le_right _ _).trans (min_le_left r r'))⟩
    have hu₂ : u ∈ Ioo l' r' := ⟨((le_max_right l l').trans (le_max_right _ _)).trans_lt hu.1,
      hu.2.trans_le ((min_le_right _ _).trans (min_le_right r r'))⟩
    obtain ⟨_, _, s, _, hs, _⟩ := hslit t ht
    exact hP u hu₂ huI hn s hs (hZ u hu₁ huI hn s hs)
  rcases isPreconnected_Ioo.subset_or_subset (hopen Z) (hopen P) hdisj hcover with h | h
  · left
    intro t ht hn
    obtain ⟨_, l, r, htr, hh⟩ := h ht
    exact hh t htr ht hn
  · right
    intro t ht hn
    obtain ⟨_, l, r, htr, hh⟩ := h ht
    exact hh t htr ht hn

end AttainmentCarpet
