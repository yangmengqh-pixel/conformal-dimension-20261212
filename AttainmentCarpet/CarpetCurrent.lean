module

public import AttainmentCarpet.Voltage
public import AttainmentCarpet.GridStream
public import AttainmentCarpet.DiscreteComparison
import Mathlib.Tactic.Ring

/-!
# Current and stream of the retained-square graph

The oriented edge current is extended by zero to the full rectangular grid.
The stream is integrated on grid corners, with zero flux across the top and
bottom exterior sides. Missing primal edges have zero dual increment.
-/

public section

open scoped BigOperators

namespace AttainmentCarpet

/-- The two row and column coordinates of a retained vertex. -/
@[expose] def gridPosition {n : ℕ} (a : Vertex n) : ℕ × ℕ := (a.val.1.val, a.val.2.val)

theorem gridPosition_injective (n : ℕ) : Function.Injective (@gridPosition n) := by
  intro a b hab
  apply Subtype.ext
  exact Prod.ext (Fin.ext (congrArg Prod.fst hab)) (Fin.ext (congrArg Prod.snd hab))

/-- An edge intersects the upward dual unit segment starting at `(i,j)`. -/
@[expose] def CrossesUpward {n : ℕ} (e : Vertex n × Vertex n) (i j : ℕ) : Prop :=
  e.1.val.1.val + 1 = i ∧ e.1.val.2.val = j ∧
    e.2.val.1.val = i ∧ e.2.val.2.val = j

/-- An edge intersects the rightward dual unit segment starting at `(i,j)`. -/
@[expose] def CrossesRightward {n : ℕ} (e : Vertex n × Vertex n) (i j : ℕ) : Prop :=
  e.1.val.2.val + 1 = j ∧ e.1.val.1.val = i ∧
    e.2.val.2.val = j ∧ e.2.val.1.val = i

/-- Current crossing the vertical grid segment from `(i,j)` to `(i,j+1)`. -/
@[expose] noncomputable def horizontalCurrent {n : ℕ} (J : Vertex n × Vertex n → ℝ)
    (i j : ℕ) : ℝ := by
  classical
  exact ∑ e ∈ edges n, if CrossesUpward e i j then J e else 0

/-- Current crossing the horizontal grid segment from `(i,j)` to `(i+1,j)`. -/
@[expose] noncomputable def verticalCurrent {n : ℕ} (J : Vertex n × Vertex n → ℝ)
    (i j : ℕ) : ℝ := by
  classical
  exact ∑ e ∈ edges n, if CrossesRightward e i j then J e else 0

/-- Incoming minus outgoing current on the original edges incident to a vertex. -/
@[expose] noncomputable def vertexCharge {n : ℕ} (J : Vertex n × Vertex n → ℝ) (a : Vertex n) : ℝ :=
  (FaceGraph.mk (edges n) Prod.snd Prod.fst).faceSum J a

/-- The original edges of a minimizing voltage satisfy Kirchhoff's equation
at every vertex outside the two electrodes. -/
theorem vertexCharge_eq_zero {n : ℕ} {p : ℝ} (hp : 1 < p) {h : Vertex n → ℝ}
    (hh : HasElectrodeValues h)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    (a : Vertex n) (ha₀ : a.val.1.val ≠ 0) (ha₁ : a.val.1.val + 1 ≠ 3 ^ n) :
    vertexCharge (fun e ↦ signedPower p (h e.2 - h e.1)) a = 0 := by
  classical
  let ψ : Vertex n → ℝ := fun v ↦ if v = a then 1 else 0
  let J : Vertex n × Vertex n → ℝ := fun e ↦ signedPower p (h e.2 - h e.1)
  let D : FaceGraph (Vertex n × Vertex n) (Vertex n) := ⟨edges n, Prod.snd, Prod.fst⟩
  have hψ₀ (v : Vertex n) (hv : v.val.1.val = 0) : ψ v = 0 := by
    change (if v = a then 1 else 0) = (0 : ℝ)
    exact ite_eq_right (fun (he : v = a) ↦ ha₀ (he ▸ hv))
  have hψ₁ (v : Vertex n) (hv : v.val.1.val + 1 = 3 ^ n) : ψ v = 0 := by
    change (if v = a then 1 else 0) = (0 : ℝ)
    exact ite_eq_right (fun (he : v = a) ↦ ha₁ (he ▸ hv))
  have h := first_variation_eq_zero hp hh hmin hψ₀ hψ₁
  change (∑ e ∈ D.edges, J e * D.increment ψ e) = 0 at h
  rw [D.sum_increment_mul_eq_sum_faceSum] at h
  simpa only [ψ, mul_ite, mul_zero, mul_one, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, D, J, vertexCharge] using h

/-- The net current enters through the right electrode with total equal to
the voltage energy, in the incoming-minus-outgoing convention. -/
theorem sum_right_charge_eq_voltageEnergy {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g) :
    (∑ a : Vertex n, if a.val.1.val + 1 = 3 ^ n then
      vertexCharge (fun e ↦ signedPower p (h e.2 - h e.1)) a else 0) = voltageEnergy p h := by
  classical
  let J : Vertex n × Vertex n → ℝ := fun e ↦ signedPower p (h e.2 - h e.1)
  let D : FaceGraph (Vertex n × Vertex n) (Vertex n) := ⟨edges n, Prod.snd, Prod.fst⟩
  have hsum : (∑ e ∈ D.edges, J e * D.increment h e) = voltageEnergy p h := by
    unfold voltageEnergy
    apply Finset.sum_congr rfl
    intro e _
    exact signedPower_mul_self (zero_lt_one.trans hp) _
  rw [D.sum_increment_mul_eq_sum_faceSum] at hsum
  rw [← hsum]
  apply Finset.sum_congr rfl
  intro a _
  change (if a.val.1.val + 1 = 3 ^ n then D.faceSum J a else 0) = D.faceSum J a * h a
  by_cases ha₁ : a.val.1.val + 1 = 3 ^ n
  · rw [ite_eq_left ha₁, hh.2 a ha₁, mul_one]
  rw [ite_eq_right ha₁]
  by_cases ha₀ : a.val.1.val = 0
  · rw [hh.1 a ha₀, mul_zero]
  change 0 = vertexCharge J a * h a
  rw [vertexCharge_eq_zero hp hh hmin a ha₀ ha₁, zero_mul]

/-- Divergence in the rectangular array equals the original edge divergence
at the same position, including at a missing square. -/
theorem grid_divergence_eq_edge_sum {n : ℕ} (J : Vertex n × Vertex n → ℝ)
    (i j : ℕ) :
    horizontalCurrent J (i + 1) j - horizontalCurrent J i j +
        (verticalCurrent J i (j + 1) - verticalCurrent J i j) =
      ∑ e ∈ edges n, ((if gridPosition e.1 = (i, j) then J e else 0) -
        (if gridPosition e.2 = (i, j) then J e else 0)) := by
  unfold horizontalCurrent verticalCurrent CrossesUpward CrossesRightward
  rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e he
  have hr := (Finset.mem_filter.mp he).2
  rcases hr with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · have hy' := congrArg Fin.val hy
    have h₀ : (e.1.val.1.val + 1 = i + 1 ∧ e.1.val.2.val = j ∧
        e.2.val.1.val = i + 1 ∧ e.2.val.2.val = j) ↔ gridPosition e.1 = (i, j) := by
      simp only [gridPosition, Prod.mk.injEq]
      omega
    have h₁ : (e.1.val.1.val + 1 = i ∧ e.1.val.2.val = j ∧
        e.2.val.1.val = i ∧ e.2.val.2.val = j) ↔ gridPosition e.2 = (i, j) := by
      simp only [gridPosition, Prod.mk.injEq]
      omega
    have hz (k : ℕ) :
        ¬ (e.1.val.2.val + 1 = k ∧ e.1.val.1.val = i ∧
          e.2.val.2.val = k ∧ e.2.val.1.val = i) := by omega
    simp only [h₀, h₁, ite_eq_right (hz _), sub_self, add_zero]
  · have hx' := congrArg Fin.val hx
    have h₀ : (e.1.val.2.val + 1 = j + 1 ∧ e.1.val.1.val = i ∧
        e.2.val.2.val = j + 1 ∧ e.2.val.1.val = i) ↔ gridPosition e.1 = (i, j) := by
      simp only [gridPosition, Prod.mk.injEq]
      omega
    have h₁ : (e.1.val.2.val + 1 = j ∧ e.1.val.1.val = i ∧
        e.2.val.2.val = j ∧ e.2.val.1.val = i) ↔ gridPosition e.2 = (i, j) := by
      simp only [gridPosition, Prod.mk.injEq]
      omega
    have hz (k : ℕ) :
        ¬ (e.1.val.1.val + 1 = k ∧ e.1.val.2.val = j ∧
          e.2.val.1.val = k ∧ e.2.val.2.val = j) := by omega
    simp only [h₀, h₁, ite_eq_right (hz _), sub_self, zero_add]

theorem vertexCharge_eq_neg_grid_divergence {n : ℕ} (J : Vertex n × Vertex n → ℝ)
    (a : Vertex n) :
    vertexCharge J a = -(horizontalCurrent J (a.val.1.val + 1) a.val.2.val -
      horizontalCurrent J a.val.1.val a.val.2.val +
      (verticalCurrent J a.val.1.val (a.val.2.val + 1) -
        verticalCurrent J a.val.1.val a.val.2.val)) := by
  classical
  rw [grid_divergence_eq_edge_sum, ← Finset.sum_neg_distrib]
  unfold vertexCharge FaceGraph.faceSum
  apply Finset.sum_congr rfl
  intro e _
  have h₁ : gridPosition e.1 = (a.val.1.val, a.val.2.val) ↔ e.1 = a :=
    (gridPosition_injective n).eq_iff
  have h₂ : gridPosition e.2 = (a.val.1.val, a.val.2.val) ↔ e.2 = a :=
    (gridPosition_injective n).eq_iff
  simp only [h₁, h₂, neg_sub]
  split_ifs <;> rfl

/-- A minimizing voltage on the retained graph admits a grid-corner stream.
The stream is constant on the bottom and on the top. Its differences across
every internal dual segment equal the assigned current, including zero across
missing primal edges. -/
theorem exists_voltage_stream {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g) :
    let m := (3 : ℕ) ^ n
    let J : Vertex n × Vertex n → ℝ := fun e ↦ signedPower p (h e.2 - h e.1)
    ∃ S : ℕ → ℕ → ℝ,
      (∀ i ≤ m, S i 0 = 0) ∧ (∀ i ≤ m, S i m = S 0 m) ∧
      (∀ i < m, ∀ j ≤ m, S (i + 1) j - S i j = -verticalCurrent J i j) ∧
      (∀ i, 0 < i → i < m → ∀ j < m, S i (j + 1) - S i j = horizontalCurrent J i j) := by
  dsimp only
  let m := (3 : ℕ) ^ n
  let J : Vertex n × Vertex n → ℝ := fun e ↦ signedPower p (h e.2 - h e.1)
  have hm : 1 < m := one_lt_pow₀ (by decide : 1 < (3 : ℕ)) (Nat.ne_of_gt hn)
  have hbot (i : ℕ) : verticalCurrent J i 0 = 0 := by
    unfold verticalCurrent CrossesRightward
    apply Finset.sum_eq_zero
    intro e _
    exact ite_eq_right (by omega)
  have htop (i : ℕ) : verticalCurrent J i m = 0 := by
    unfold verticalCurrent CrossesRightward
    apply Finset.sum_eq_zero
    intro e _
    have hlt : e.2.val.2.val < m := e.2.val.2.isLt
    exact ite_eq_right (by omega)
  have hbalance (i : ℕ) (hi : 0 < i) (him : i + 1 < m) (j : ℕ) (_ : j < m) :
      horizontalCurrent J (i + 1) j - horizontalCurrent J i j +
        (verticalCurrent J i (j + 1) - verticalCurrent J i j) = 0 := by
    rw [grid_divergence_eq_edge_sum]
    by_cases hpos : ∃ a : Vertex n, gridPosition a = (i, j)
    · obtain ⟨a, ha⟩ := hpos
      have hcoord : a.val.1.val = i := congrArg Prod.fst ha
      have heq (b : Vertex n) : gridPosition b = (i, j) ↔ b = a :=
        ⟨fun hb ↦ gridPosition_injective n (hb.trans ha.symm), fun hb ↦ hb.symm ▸ ha⟩
      simp only [heq]
      have hcharge : vertexCharge J a = 0 :=
        vertexCharge_eq_zero hp hh hmin a (by omega) (by omega)
      calc
        _ = -(vertexCharge J a) := by
          unfold vertexCharge FaceGraph.faceSum
          rw [← Finset.sum_neg_distrib]
          apply Finset.sum_congr rfl
          intro e _
          by_cases h₁ : e.1 = a <;> by_cases h₂ : e.2 = a <;>
            simp [h₁, h₂]
        _ = 0 := by rw [hcharge, neg_zero]
    · apply Finset.sum_eq_zero
      intro e _
      simp only [ite_eq_right (fun he ↦ hpos ⟨e.1, he⟩),
        ite_eq_right (fun he ↦ hpos ⟨e.2, he⟩), sub_self]
  obtain ⟨S, h₀, h₁, hx, hy, _, _⟩ :=
    exists_stream_of_balance_off_electrodes (height := m) hm
      (horizontalCurrent J) (verticalCurrent J) hbot htop hbalance
  exact ⟨S, h₀, h₁, hx, hy⟩

end AttainmentCarpet
