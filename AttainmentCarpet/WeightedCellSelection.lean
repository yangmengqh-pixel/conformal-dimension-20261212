module

public import AttainmentCarpet.WeightedScales

/-!
# Stopping a block address at a prescribed weight

The first child below a threshold has comparable weight. At each depth
there are at most nine cells that can touch a fixed grid cell.
-/

public section

open Filter Set
open scoped Topology

namespace AttainmentCarpet

theorem exists_blockWeight_first_below {n : ℕ} {r : Vertex n → ℝ} {a b : ℝ} (ha : 0 < a)
    (hr : ∀ i, a ≤ r i ∧ r i ≤ b) (hb : b < 1)
    {x : Carpet} (A : BlockPointAddress n x) {t : ℝ} (ht : 0 < t) (ht₁ : t ≤ 1) :
    ∃ k : ℕ, t ≤ blockWeight r k (A.cell k) ∧ blockWeight r k (A.cell k) < t/a ∧
      a*t ≤ blockWeight r (k+1) (A.cell (k+1)) ∧ blockWeight r (k+1) (A.cell (k+1)) < t := by
  have hb₀ : 0 ≤ b := ha.le.trans ((hr (cornerVertex n)).1.trans (hr (cornerVertex n)).2)
  have he : ∃ k, blockWeight r k (A.cell k) < t := by
    obtain ⟨k,hk⟩ := ((tendsto_pow_atTop_nhds_zero_of_lt_one hb₀ hb).eventually_lt_const ht).exists
    exact ⟨k,(blockWeight_bounds ha hr k (A.cell k)).2.trans_lt hk⟩
  have hk : Nat.find he ≠ 0 := by
    intro heq
    have hh := Nat.find_spec he
    rw [heq] at hh
    exact ht₁.not_gt hh
  obtain ⟨k,hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have hhi : blockWeight r (k+1) (A.cell (k+1)) < t := by
    have h := Nat.find_spec he
    rwa [hk'] at h
  have hlo : t ≤ blockWeight r k (A.cell k) := le_of_not_gt (Nat.find_min he (by omega))
  obtain ⟨d,hd⟩ := A.child k
  have hW : blockWeight r k (A.cell k) * a ≤ blockWeight r (k+1) (A.cell (k+1)) := by
    rw [← hd,blockWeight_child]
    exact mul_le_mul_of_nonneg_left (hr d).1 (ht.le.trans hlo)
  exact ⟨k,hlo,(lt_div_iff₀ ha).mpr (hW.trans_lt hhi),
    (by rw [mul_comm a]; exact (mul_le_mul_of_nonneg_right hlo ha.le).trans hW),hhi⟩

/-- All grid cells with indices within one in each coordinate of the given cell. -/
noncomputable def closeGridCells {n : ℕ} (a : Vertex n) : Finset (Vertex n) := by
  classical
  exact Finset.univ.filter fun b ↦
    ∀ j, gridIndex a j ≤ gridIndex b j + 1 ∧ gridIndex b j ≤ gridIndex a j + 1

theorem mem_closeGridCells {n : ℕ} {a b : Vertex n} :
    b ∈ closeGridCells a ↔ ∀ j, gridIndex a j ≤ gridIndex b j+1 ∧ gridIndex b j ≤ gridIndex a j+1 := by
  classical
  simp [closeGridCells]

theorem card_closeGridCells_le {n : ℕ} (a : Vertex n) : (closeGridCells a).card ≤ 9 := by
  let I (j : Fin 2) := Finset.Icc (gridIndex a j - 1) (gridIndex a j + 1)
  have hI (j : Fin 2) : (I j).card ≤ 3 := by
    change (Finset.Icc (gridIndex a j - 1) (gridIndex a j + 1)).card ≤ 3
    rw [Nat.card_Icc]
    omega
  have hcard : (I 0 ×ˢ I 1).card ≤ 9 := by
    rw [Finset.card_product]
    exact Nat.mul_le_mul (hI _) (hI _)
  refine (Finset.card_le_card_of_injOn (fun a : Vertex n ↦ (gridIndex a 0,gridIndex a 1)) ?_ ?_).trans hcard
  · intro b hb
    rw [Finset.mem_coe, Finset.mem_product]
    constructor
    · change gridIndex b 0 ∈ Finset.Icc (gridIndex a 0-1) (gridIndex a 0+1)
      have h := mem_closeGridCells.mp hb 0
      exact Finset.mem_Icc.mpr ⟨by omega,h.2⟩
    · change gridIndex b 1 ∈ Finset.Icc (gridIndex a 1-1) (gridIndex a 1+1)
      have h := mem_closeGridCells.mp hb 1
      exact Finset.mem_Icc.mpr ⟨by omega,h.2⟩
  · intro b _ c _ h
    exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))

end AttainmentCarpet
