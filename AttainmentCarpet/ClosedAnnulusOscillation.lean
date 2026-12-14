module

public import AttainmentCarpet.ClosedAnnulusGrid
public import AttainmentCarpet.RectangularStreamCore
public import AttainmentCarpet.BufferedCore
import Mathlib.Tactic.Linarith

/-!
# A uniform voltage estimate inside the closed ring

Fine vertices in the interior are off the enclosing current. Its stream
is constant throughout the buffered interior. The unit flux theorem and
Hölder's inequality give the local voltage estimate.
-/

public section

open Function Relation Set
open scoped BigOperators

namespace AttainmentCarpet

/-- Fine vertices strictly between the two opposite outer rows. -/
@[expose] def InsideAnnulus {n : ℕ} (m x y : ℕ) (a : Vertex n) : Prop :=
  3 ^ m * (9 * x + 1) ≤ gridIndex a 0 ∧ gridIndex a 0 < 3 ^ m * (9 * x + 17) ∧
    3 ^ m * (9 * y + 1) ≤ gridIndex a 1 ∧ gridIndex a 1 < 3 ^ m * (9 * y + 17)

/-- Fine corner coordinates separated from the ring by one fine step. -/
@[expose] def AnnulusCore (m x y : ℕ) (i j : ℕ) : Prop :=
  i ∈ Icc (3 ^ m * (9 * x + 1) + 1) (3 ^ m * (9 * x + 17) - 1) ∧
    j ∈ Icc (3 ^ m * (9 * y + 1) + 1) (3 ^ m * (9 * y + 17) - 1)

theorem not_mem_annulusBlock_of_inside {k m x y : ℕ} (Q : Fin 2 × Fin 2 → Vertex k)
    (hx : ∀ q, gridIndex (Q q) 0 = x + q.1.val) (hy : ∀ q, gridIndex (Q q) 1 = y + q.2.val)
    {z : Vertex ((k + 2) + m)} (hz : InsideAnnulus m x y z) (u : Fin 68) :
    z ∉ range (subcellVertex (m := m) (annulusBlock Q u)) := by
  intro h
  have h₀ := (mem_range_subcellVertex_iff (annulusBlock Q u) z).mp h 0
  have h₁ := (mem_range_subcellVertex_iff (annulusBlock Q u) z).mp h 1
  rw [annulusBlock_index_zero Q hx] at h₀
  rw [annulusBlock_index_one Q hy] at h₁
  obtain ⟨hl, hr, hb, ht⟩ := hz
  rcases annulusOffset_boundary u with h | h | h | h
  · rw [h, add_zero, ← Nat.mul_succ] at h₀
    exact h₀.2.not_ge hl
  · rw [h] at h₀
    exact hr.not_ge h₀.1
  · rw [h, add_zero, ← Nat.mul_succ] at h₁
    exact h₁.2.not_ge hb
  · rw [h] at h₁
    exact ht.not_ge h₁.1

theorem offCurrent_of_insideAnnulus {k m x y : ℕ} (Q : Fin 2 × Fin 2 → Vertex k)
    (hx : ∀ q, gridIndex (Q q) 0 = x + q.1.val) (hy : ∀ q, gridIndex (Q q) 1 = y + q.2.val)
    (J : Vertex ((k + 2) + m) × Vertex ((k + 2) + m) → ℝ)
    (hJ : ∀ e, J e ≠ 0 → ∃ u v : Fin 68,
      e.1 ∈ range (subcellVertex (m := m) (annulusBlock Q u)) ∧
      e.2 ∈ range (subcellVertex (m := m) (annulusBlock Q v)))
    {z : Vertex ((k + 2) + m)} (hz : InsideAnnulus m x y z) : OffCurrent J z := by
  intro e _ he
  by_contra hn
  obtain ⟨u, v, hu, hv⟩ := hJ e hn
  exact he.elim (fun h ↦ not_mem_annulusBlock_of_inside Q hx hy hz u (h ▸ hu))
    (fun h ↦ not_mem_annulusBlock_of_inside Q hx hy hz v (h ▸ hv))

theorem annulusCore_center (m x y : ℕ) :
    AnnulusCore m x y (3 ^ m * (9 * x + 9)) (3 ^ m * (9 * y + 9)) := by
  have hw := grid_width_pos m
  unfold AnnulusCore
  simp only [mem_Icc, Nat.mul_add, Nat.mul_one]
  omega

theorem lowerRayFlux_eq_on_annulusCore {k m x y : ℕ} (Q : Fin 2 × Fin 2 → Vertex k)
    (hx : ∀ q, gridIndex (Q q) 0 = x + q.1.val) (hy : ∀ q, gridIndex (Q q) 1 = y + q.2.val)
    (J : Vertex ((k + 2) + m) × Vertex ((k + 2) + m) → ℝ)
    (hcharge : ∀ z, vertexCharge J z = 0)
    (hs : ∀ e, J e ≠ 0 → ∃ u v : Fin 68,
      e.1 ∈ range (subcellVertex (m := m) (annulusBlock Q u)) ∧
      e.2 ∈ range (subcellVertex (m := m) (annulusBlock Q v)))
    {i j i' j' : ℕ} (h : AnnulusCore m x y i j) (h' : AnnulusCore m x y i' j') :
    lowerRayFlux J i j = lowerRayFlux J i' j' := by
  have hRx : 9 * x + 17 < 3 ^ (k + 2) := by
    have h := (annulusBlock Q 17).val.1.isLt
    change gridIndex (annulusBlock Q 17) 0 < _ at h
    rw [annulusBlock_index_zero Q hx] at h
    exact h
  have hRy : 9 * y + 17 < 3 ^ (k + 2) := by
    have h := (annulusBlock Q 34).val.2.isLt
    change gridIndex (annulusBlock Q 34) 1 < _ at h
    rw [annulusBlock_index_one Q hy] at h
    exact h
  have hwidth (a : ℕ) (ha : a ≤ 3 ^ (k + 2)) : 3 ^ m * a - 1 ≤ 3 ^ ((k + 2) + m) := by
    rw [pow_add, mul_comm (3 ^ (k + 2))]
    exact (Nat.sub_le _ _).trans (Nat.mul_le_mul_left _ ha)
  refine lowerRayFlux_eq_on_rectangle J hcharge (hwidth _ hRx.le) (hwidth _ hRy.le)
    ?_ ?_ h.1 h.2 h'.1 h'.2
  · intro u hu v hv
    unfold verticalCurrent
    apply Finset.sum_eq_zero
    intro e he
    split_ifs with hc
    · have hp : InsideAnnulus m x y e.1 := by
        obtain ⟨ha, hb, _, _⟩ := hc
        obtain ⟨hul, hur⟩ := hu
        obtain ⟨hvl, hvr⟩ := hv
        change 3 ^ m * (9 * x + 1) ≤ e.1.val.1.val ∧ e.1.val.1.val < 3 ^ m * (9 * x + 17) ∧
          3 ^ m * (9 * y + 1) ≤ e.1.val.2.val ∧ e.1.val.2.val < 3 ^ m * (9 * y + 17)
        omega
      exact offCurrent_of_insideAnnulus Q hx hy J hs hp e he (Or.inl rfl)
    · rfl
  · intro u hu v hv
    unfold horizontalCurrent
    apply Finset.sum_eq_zero
    intro e he
    split_ifs with hc
    · have hp : InsideAnnulus m x y e.1 := by
        obtain ⟨ha, hb, _, _⟩ := hc
        obtain ⟨hul, hur⟩ := hu
        obtain ⟨hvl, hvr⟩ := hv
        change 3 ^ m * (9 * x + 1) ≤ e.1.val.1.val ∧ e.1.val.1.val < 3 ^ m * (9 * x + 17) ∧
          3 ^ m * (9 * y + 1) ≤ e.1.val.2.val ∧ e.1.val.2.val < 3 ^ m * (9 * y + 17)
        omega
      exact offCurrent_of_insideAnnulus Q hx hy J hs hp e he (Or.inl rfl)
    · rfl

theorem exists_closedAnnulusGrid_current_unit_flux_on_core {k m x y : ℕ} (hm : 0 < m)
    (Q : Fin 2 × Fin 2 → Vertex k)
    (hx : ∀ q, gridIndex (Q q) 0 = x + q.1.val)
    (hy : ∀ q, gridIndex (Q q) 1 = y + q.2.val) {p : ℝ} (hp : 1 < p) :
    let q := p / (p - 1)
    let C := (2 : ℝ) ^ (q - 1) * oppositeColumnCapacity m p ^ (1 - q)
    ∃ J : Vertex ((k + 2) + m) × Vertex ((k + 2) + m) → ℝ,
      (∀ z, vertexCharge J z = 0) ∧ (∑ e ∈ edges ((k + 2) + m), |J e| ^ q) ≤ 68 * (C + 1) ∧
      (∀ i j, AnnulusCore m x y i j → lowerRayFlux J i j = 1) ∧
      ∀ e, J e ≠ 0 → ∃ u v : Fin 68, e.1 ∈ range (subcellVertex (m := m) (annulusBlock Q u)) ∧
        e.2 ∈ range (subcellVertex (m := m) (annulusBlock Q v)) := by
  dsimp only
  let j := 3 ^ m * (9 * y + 9)
  have hj₀ : 3 ^ m * (9 * y + 1) ≤ j := Nat.mul_le_mul_left _ (by omega)
  have hj₁ : j ≤ 3 ^ m * (9 * y + 17) := Nat.mul_le_mul_left _ (by omega)
  obtain ⟨J, hcharge, hcost, hflux, hs⟩ := exists_closedAnnulusGrid_current hm Q hx hy hj₀ hj₁ hp
  refine ⟨J, hcharge, hcost, fun i' j' hj' ↦ ?_, hs⟩
  exact (lowerRayFlux_eq_on_annulusCore Q hx hy J hcharge hs hj' (annulusCore_center m x y)).trans hflux

theorem voltage_sub_le_closedAnnulus_energy {k m x y : ℕ} (hm : 0 < m)
    (Q : Fin 2 × Fin 2 → Vertex k)
    (hx : ∀ q, gridIndex (Q q) 0 = x + q.1.val)
    (hy : ∀ q, gridIndex (Q q) 1 = y + q.2.val)
    {p : ℝ} (hp : 1 < p) {h : Vertex ((k + 2) + m) → ℝ}
    (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    (hmin : ∀ g : Vertex ((k + 2) + m) → ℝ, HasElectrodeValues g →
      voltageEnergy p h ≤ voltageEnergy p g)
    {a b : Vertex ((k + 2) + m)} (ha : AnnulusCore m x y (gridIndex a 0) (gridIndex a 1))
    (hab : ReflTransGen (fun u v ↦ (sideGraph ((k + 2) + m)).Adj u v ∧
      InsideAnnulus m x y u ∧ InsideAnnulus m x y v) a b)
    {s : Finset (Vertex ((k + 2) + m) × Vertex ((k + 2) + m))}
    (hs : s ⊆ edges ((k + 2) + m))
    (hcover : ∀ e ∈ edges ((k + 2) + m), (∃ u : Fin 68,
      e.1 ∈ range (subcellVertex (m := m) (annulusBlock Q u))) → e ∈ s) :
    let q := p / (p - 1)
    let C := (2 : ℝ) ^ (q - 1) * oppositeColumnCapacity m p ^ (1 - q)
    h b - h a ≤ edgeEnergyOn p h s ^ (1 / p) * (68 * (C + 1)) ^ (1 / q) := by
  let q := p / (p - 1)
  let C := (2 : ℝ) ^ (q - 1) * oppositeColumnCapacity m p ^ (1 - q)
  change h b - h a ≤ edgeEnergyOn p h s ^ (1 / p) * (68 * (C + 1)) ^ (1 / q)
  obtain ⟨J, hcharge, hcost, hflux, hsupport⟩ :=
    exists_closedAnnulusGrid_current_unit_flux_on_core hm Q hx hy hp
  have hpath : ReflTransGen (fun u v ↦ (sideGraph ((k + 2) + m)).Adj u v ∧
      OffCurrent J u ∧ OffCurrent J v) a b :=
    ReflTransGen.mono (fun _ _ h ↦ ⟨h.1, offCurrent_of_insideAnnulus Q hx hy J hsupport h.2.1,
      offCurrent_of_insideAnnulus Q hx hy J hsupport h.2.2⟩) a b hab
  have hsupport' (e : Vertex ((k + 2) + m) × Vertex ((k + 2) + m))
      (he : e ∈ edges ((k + 2) + m) \ s) : J e = 0 := by
    by_contra hn
    obtain ⟨u, _, hu, _⟩ := hsupport e hn
    exact (Finset.mem_sdiff.mp he).2 (hcover e (Finset.mem_sdiff.mp he).1 ⟨u, hu⟩)
  have hJ : (∑ e ∈ s, |J e| ^ q) ≤ 68 * (C + 1) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).trans hcost
  have hq : 0 < q := div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)
  have hE : 0 ≤ edgeEnergyOn p h s := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hflux' : 1 ≤ lowerRayFlux J a.val.1.val a.val.2.val := (hflux _ _ ha).ge
  exact (voltage_sub_le_localEnergy_of_enclosing_flux hp hh hrange hmin J hcharge hpath hflux'
    hs hsupport').trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hJ
        (one_div_nonneg.mpr hq.le)) (Real.rpow_nonneg hE _))

end AttainmentCarpet
