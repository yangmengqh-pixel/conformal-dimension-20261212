module

public import AttainmentCarpet.VoltageUniqueness
public import AttainmentCarpet.CarpetCurrent
public import AttainmentCarpet.DiagonalFold
public import AttainmentCarpet.FaceGraphPaths
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Reflection of the minimizing voltage

Reflection reverses ternary coordinates and preserves retained indices.
The edge energy is invariant under the induced permutation of edges.
-/

public section

open Function
open scoped BigOperators

namespace AttainmentCarpet

private theorem reflected_digit {n i k : ℕ} (hi : i < 3 ^ n) (hk : k < n) :
    (3 ^ n - (i + 1)) / 3 ^ k % 3 = 2 - i / 3 ^ k % 3 := by
  induction n generalizing i k with
  | zero => omega
  | succ n ih =>
    have hdiv := div_three_lt_width hi
    have hmod := Nat.mod_lt i (by decide : 0 < 3)
    have hv : 3 ^ (n + 1) - (i + 1) = 3 * (3 ^ n - (i / 3 + 1)) + (2 - i % 3) := by
      rw [pow_succ']
      omega
    cases k with
    | zero =>
      rw [pow_zero, Nat.div_one, Nat.div_one, hv, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    | succ k =>
      rw [hv]
      simp only [pow_succ', ← Nat.div_div_eq_div_mul]
      rw [div_three_append_digit _ _ (by omega)]
      exact ih hdiv (Nat.lt_of_succ_lt_succ hk)

theorem rev_digit_eq_one_iff {n : ℕ} (i : Fin (3 ^ n)) (k : Fin n) :
    i.rev.val / 3 ^ k.val % 3 = 1 ↔ i.val / 3 ^ k.val % 3 = 1 := by
  rw [Fin.val_rev, reflected_digit i.isLt k.isLt]
  have h := Nat.mod_lt (i.val / 3 ^ k.val) (by decide : 0 < 3)
  omega

/-- Reflection in the vertical midline, interchanging left and right. -/
@[expose] def horizontalMirror {n : ℕ} (a : Vertex n) : Vertex n :=
  ⟨(a.val.1.rev, a.val.2), fun k h ↦ a.property k ⟨(rev_digit_eq_one_iff a.val.1 k).mp h.1, h.2⟩⟩

@[simp] theorem horizontalMirror_horizontalMirror {n : ℕ} (a : Vertex n) :
    horizontalMirror (horizontalMirror a) = a :=
  Subtype.ext (Prod.ext (Fin.rev_rev _) rfl)

theorem horizontalMirror_on_right_iff {n : ℕ} (a : Vertex n) :
    (horizontalMirror a).val.1.val + 1 = 3 ^ n ↔ a.val.1.val = 0 := by
  have hi := a.val.1.isLt
  change 3 ^ n - (a.val.1.val + 1) + 1 = 3 ^ n ↔ _
  omega

theorem horizontalMirror_on_left_iff {n : ℕ} (a : Vertex n) :
    (horizontalMirror a).val.1.val = 0 ↔ a.val.1.val + 1 = 3 ^ n := by
  have hi := a.val.1.isLt
  change 3 ^ n - (a.val.1.val + 1) = 0 ↔ _
  omega

/-- The reflected edge in the original positive-coordinate orientation. -/
@[expose] def horizontalMirrorEdge {n : ℕ} (e : Vertex n × Vertex n) : Vertex n × Vertex n :=
  if e.1.val.2 = e.2.val.2 then (horizontalMirror e.2, horizontalMirror e.1)
  else (horizontalMirror e.1, horizontalMirror e.2)

private theorem horizontalMirrorEdge_involutive {n : ℕ} :
    Involutive (@horizontalMirrorEdge n) := by
  rintro ⟨a, b⟩
  by_cases h : a.val.2 = b.val.2
  · have hs : horizontalMirrorEdge (a, b) = (horizontalMirror b, horizontalMirror a) :=
      ite_eq_left h
    rw [hs]
    have h' : (horizontalMirror b).val.2 = (horizontalMirror a).val.2 := h.symm
    rw [horizontalMirrorEdge, ite_eq_left h', horizontalMirror_horizontalMirror,
      horizontalMirror_horizontalMirror]
  · have hs : horizontalMirrorEdge (a, b) = (horizontalMirror a, horizontalMirror b) :=
      ite_eq_right h
    rw [hs]
    have h' : (horizontalMirror a).val.2 ≠ (horizontalMirror b).val.2 := h
    rw [horizontalMirrorEdge, ite_eq_right h', horizontalMirror_horizontalMirror,
      horizontalMirror_horizontalMirror]

theorem horizontalMirrorEdge_maps_edges {n : ℕ} {e : Vertex n × Vertex n}
    (he : e ∈ edges n) : horizontalMirrorEdge e ∈ edges n := by
  rcases e with ⟨a, b⟩
  apply Finset.mem_filter.mpr
  refine ⟨Finset.mem_univ _, ?_⟩
  rcases (show IsSideEdge a b from (Finset.mem_filter.mp he).2) with ⟨hx, hy⟩ | ⟨hy, hx⟩
  · rw [horizontalMirrorEdge, ite_eq_left hy.symm]
    refine Or.inl ⟨?_, hy.symm⟩
    have ha := a.val.1.isLt
    have hb := b.val.1.isLt
    change 3 ^ n - (a.val.1.val + 1) = (3 ^ n - (b.val.1.val + 1)) + 1
    omega
  · have hne : a.val.2 ≠ b.val.2 := by
      intro he
      have h := congrArg Fin.val he
      omega
    rw [horizontalMirrorEdge, ite_eq_right hne]
    exact Or.inr ⟨hy, congrArg Fin.rev hx⟩

private theorem sum_edges_of_involution {n : ℕ} (f : Vertex n × Vertex n → Vertex n × Vertex n)
    (hinv : Involutive f) (hf : ∀ e ∈ edges n, f e ∈ edges n)
    (g : Vertex n × Vertex n → ℝ) :
    (∑ e ∈ edges n, g (f e)) = ∑ e ∈ edges n, g e := by
  classical
  let F : (Vertex n × Vertex n) ↪ (Vertex n × Vertex n) := ⟨f, hinv.injective⟩
  have hF : (edges n).map F = edges n := by
    ext e
    constructor
    · rintro he
      obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp he
      exact hf a ha
    · intro he
      exact Finset.mem_map.mpr ⟨f e, hf e he, hinv e⟩
  exact (Finset.sum_map _ _ _).symm.trans (congrArg (fun s ↦ ∑ e ∈ s, g e) hF)

theorem voltageEnergy_horizontalMirror {n : ℕ} (p : ℝ) (h : Vertex n → ℝ) :
    voltageEnergy p (fun a ↦ h (horizontalMirror a)) = voltageEnergy p h := by
  unfold voltageEnergy
  conv_rhs =>
    rw [← sum_edges_of_involution horizontalMirrorEdge horizontalMirrorEdge_involutive
      (fun _ he ↦ horizontalMirrorEdge_maps_edges he)]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e.1.val.2 = e.2.val.2
  · simp only [horizontalMirrorEdge, he, ite_true, abs_sub_comm]
  · simp only [horizontalMirrorEdge, he, ite_false]

/-- Diagonal reflection preserves the positive orientation of edges. -/
@[expose] def diagonalReflectionEdge {n : ℕ} (e : Vertex n × Vertex n) : Vertex n × Vertex n :=
  (diagonalReflection e.1, diagonalReflection e.2)

private theorem diagonalReflectionEdge_involutive {n : ℕ} : Involutive (@diagonalReflectionEdge n) :=
  fun e ↦ Prod.ext (diagonalReflection_involution e.1) (diagonalReflection_involution e.2)

private theorem diagonalReflectionEdge_maps_edges {n : ℕ} {e : Vertex n × Vertex n}
    (he : e ∈ edges n) : diagonalReflectionEdge e ∈ edges n := by
  have hs : IsSideEdge e.1 e.2 := (Finset.mem_filter.mp he).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs.symm⟩

theorem voltageEnergy_diagonalReflection {n : ℕ} (p : ℝ) (h : Vertex n → ℝ) :
    voltageEnergy p (fun a ↦ h (diagonalReflection a)) = voltageEnergy p h :=
  sum_edges_of_involution diagonalReflectionEdge diagonalReflectionEdge_involutive
    (fun _ he ↦ diagonalReflectionEdge_maps_edges he) (fun e ↦ |h e.2 - h e.1| ^ p)

/-- Reflection exchanging the electrodes complements a minimizing voltage. -/
theorem minimizing_voltage_horizontalMirror {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    (a : Vertex n) : h (horizontalMirror a) = 1 - h a := by
  let g (a : Vertex n) := 1 - h (horizontalMirror a)
  have hg : HasElectrodeValues g := by
    constructor
    · intro a ha
      simp [g, hh.2 _ ((horizontalMirror_on_right_iff a).mpr ha)]
    · intro a ha
      simp [g, hh.1 _ ((horizontalMirror_on_left_iff a).mpr ha)]
  have hEg : voltageEnergy p g = voltageEnergy p h := by
    rw [← voltageEnergy_horizontalMirror p h]
    unfold voltageEnergy
    apply Finset.sum_congr rfl
    intro e _
    have he : g e.2 - g e.1 = h (horizontalMirror e.1) - h (horizontalMirror e.2) := by
      dsimp [g]
      ring
    rw [he, abs_sub_comm]
  have hEq := voltage_eq_of_minimizers hp hh hg hmin (fun z hz ↦ hEg.le.trans (hmin z hz))
  have ha := congrFun hEq a
  change h a = 1 - h (horizontalMirror a) at ha
  linarith

/-- Reflection in the horizontal midline, preserving the left and right columns. -/
@[expose] def verticalMirror {n : ℕ} (a : Vertex n) : Vertex n :=
  diagonalReflection (horizontalMirror (diagonalReflection a))

theorem voltageEnergy_verticalMirror {n : ℕ} (p : ℝ) (h : Vertex n → ℝ) :
    voltageEnergy p (fun a ↦ h (verticalMirror a)) = voltageEnergy p h := by
  change voltageEnergy p (fun a ↦ h (diagonalReflection (horizontalMirror
    (diagonalReflection a)))) = voltageEnergy p h
  rw [voltageEnergy_diagonalReflection p (fun a ↦ h (diagonalReflection (horizontalMirror a))),
    voltageEnergy_horizontalMirror p (fun a ↦ h (diagonalReflection a)),
    voltageEnergy_diagonalReflection]

/-- Reflection preserving the electrodes leaves the minimizing voltage unchanged. -/
theorem minimizing_voltage_verticalMirror {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    (a : Vertex n) : h (verticalMirror a) = h a := by
  let g (a : Vertex n) := h (verticalMirror a)
  have hg : HasElectrodeValues g :=
    ⟨fun a ha ↦ hh.1 (verticalMirror a) ha, fun a ha ↦ hh.2 (verticalMirror a) ha⟩
  have hEg : voltageEnergy p g = voltageEnergy p h := voltageEnergy_verticalMirror p h
  have hEq := voltage_eq_of_minimizers hp hh hg hmin (fun z hz ↦ hEg.le.trans (hmin z hz))
  exact (congrFun hEq a).symm

/-- Reflection transports the signed charges of the reflected voltage.
The reversal of a horizontal edge swaps its two charge incidences. -/
theorem vertexCharge_horizontalMirror_voltage {n : ℕ} (p : ℝ)
    {h g : Vertex n → ℝ} (hrel : ∀ a, g (horizontalMirror a) = h a) (a : Vertex n) :
    vertexCharge (fun e ↦ signedPower p (g e.2 - g e.1)) (horizontalMirror a) =
      vertexCharge (fun e ↦ signedPower p (h e.2 - h e.1)) a := by
  classical
  have hinv : Involutive (@horizontalMirror n) := horizontalMirror_horizontalMirror
  have hinj := hinv.injective
  unfold vertexCharge FaceGraph.faceSum
  conv_lhs =>
    rw [← sum_edges_of_involution horizontalMirrorEdge horizontalMirrorEdge_involutive
      (fun _ he ↦ horizontalMirrorEdge_maps_edges he)]
  apply Finset.sum_congr rfl
  intro e _
  dsimp only [Prod.fst, Prod.snd]
  by_cases he : e.1.val.2 = e.2.val.2
  · simp only [horizontalMirrorEdge, he, ite_true, hinj.eq_iff, hrel]
    rw [← neg_sub (h e.2), signedPower_neg]
    split_ifs <;> ring
  · simp only [horizontalMirrorEdge, he, ite_false, hinj.eq_iff, hrel]
    split_ifs <;> rfl

/-- The reflected left and right electrode charges of a minimizing voltage
have the same magnitude and opposite signs. -/
theorem minimizing_voltage_charge_horizontalMirror {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    (a : Vertex n) :
    vertexCharge (fun e ↦ signedPower p (h e.2 - h e.1)) (horizontalMirror a) =
      -vertexCharge (fun e ↦ signedPower p (h e.2 - h e.1)) a := by
  rw [vertexCharge_horizontalMirror_voltage p (minimizing_voltage_horizontalMirror hp hh hmin)]
  have he :
      (fun e : Vertex n × Vertex n ↦ signedPower p ((1 - h e.2) - (1 - h e.1))) =
        fun e ↦ -signedPower p (h e.2 - h e.1) := by
    funext e
    rw [show (1 - h e.2) - (1 - h e.1) = -(h e.2 - h e.1) by ring, signedPower_neg]
  rw [he, vertexCharge, vertexCharge, FaceGraph.faceSum_neg]

/-- Current transport through diagonal reflection. -/
@[expose] def diagonalReflectionCurrent {n : ℕ} (J : Vertex n × Vertex n → ℝ)
    (e : Vertex n × Vertex n) : ℝ := J (diagonalReflectionEdge e)

/-- Current transport through reflection of the horizontal coordinate.
The sign changes precisely when the ordered edge reverses. -/
@[expose] noncomputable def horizontalMirrorCurrent {n : ℕ} (J : Vertex n × Vertex n → ℝ)
    (e : Vertex n × Vertex n) : ℝ :=
  if e.1.val.2 = e.2.val.2 then -J (horizontalMirrorEdge e) else J (horizontalMirrorEdge e)

theorem vertexCharge_diagonalReflectionCurrent {n : ℕ} (J : Vertex n × Vertex n → ℝ) (a : Vertex n) :
    vertexCharge (diagonalReflectionCurrent J) (diagonalReflection a) = vertexCharge J a := by
  classical
  have hinj := (show Involutive (@diagonalReflection n) from diagonalReflection_involution).injective
  unfold vertexCharge FaceGraph.faceSum
  conv_lhs =>
    rw [← sum_edges_of_involution diagonalReflectionEdge diagonalReflectionEdge_involutive
      (fun _ he ↦ diagonalReflectionEdge_maps_edges he)]
  apply Finset.sum_congr rfl
  rintro ⟨x, y⟩ _
  simp only [diagonalReflectionCurrent, diagonalReflectionEdge, diagonalReflection_involution, hinj.eq_iff]
  split_ifs <;> rfl

theorem vertexCharge_horizontalMirrorCurrent {n : ℕ} (J : Vertex n × Vertex n → ℝ) (a : Vertex n) :
    vertexCharge (horizontalMirrorCurrent J) (horizontalMirror a) = vertexCharge J a := by
  classical
  have hinj := (show Involutive (@horizontalMirror n) from horizontalMirror_horizontalMirror).injective
  unfold vertexCharge FaceGraph.faceSum
  conv_lhs =>
    rw [← sum_edges_of_involution horizontalMirrorEdge horizontalMirrorEdge_involutive
      (fun _ he ↦ horizontalMirrorEdge_maps_edges he)]
  apply Finset.sum_congr rfl
  intro e _
  by_cases he : e.1.val.2 = e.2.val.2
  · have he' : (horizontalMirrorEdge e).1.val.2 = (horizontalMirrorEdge e).2.val.2 := by
      rw [horizontalMirrorEdge, ite_eq_left he]
      exact he.symm
    rw [horizontalMirrorCurrent, ite_eq_left he', horizontalMirrorEdge_involutive]
    simp only [horizontalMirrorEdge, ite_eq_left he, hinj.eq_iff]
    split_ifs <;> ring
  · have he' : (horizontalMirrorEdge e).1.val.2 ≠ (horizontalMirrorEdge e).2.val.2 := by
      rw [horizontalMirrorEdge, ite_eq_right he]
      exact he
    rw [horizontalMirrorCurrent, ite_eq_right he', horizontalMirrorEdge_involutive]
    simp only [horizontalMirrorEdge, ite_eq_right he, hinj.eq_iff]
    split_ifs <;> rfl

theorem diagonalReflectionCurrent_cost {n : ℕ} (J : Vertex n × Vertex n → ℝ) (q : ℝ) :
    (∑ e ∈ edges n, |diagonalReflectionCurrent J e| ^ q) = ∑ e ∈ edges n, |J e| ^ q :=
  sum_edges_of_involution diagonalReflectionEdge diagonalReflectionEdge_involutive
    (fun _ he ↦ diagonalReflectionEdge_maps_edges he) (fun e ↦ |J e| ^ q)

theorem horizontalMirrorCurrent_cost {n : ℕ} (J : Vertex n × Vertex n → ℝ) (q : ℝ) :
    (∑ e ∈ edges n, |horizontalMirrorCurrent J e| ^ q) = ∑ e ∈ edges n, |J e| ^ q := by
  calc
    _ = ∑ e ∈ edges n, |J (horizontalMirrorEdge e)| ^ q := by
      apply Finset.sum_congr rfl
      intro e _
      unfold horizontalMirrorCurrent
      split_ifs <;> simp only [abs_neg]
    _ = _ := sum_edges_of_involution horizontalMirrorEdge horizontalMirrorEdge_involutive
      (fun _ he ↦ horizontalMirrorEdge_maps_edges he) (fun e ↦ |J e| ^ q)

theorem vertexCharge_diagonalReflection_voltage {n : ℕ} (p : ℝ)
    {h g : Vertex n → ℝ} (hrel : ∀ a, g (diagonalReflection a) = h a) (a : Vertex n) :
    vertexCharge (fun e ↦ signedPower p (g e.2 - g e.1)) (diagonalReflection a) =
      vertexCharge (fun e ↦ signedPower p (h e.2 - h e.1)) a := by
  have heq : diagonalReflectionCurrent (fun e ↦ signedPower p (g e.2 - g e.1)) =
      fun e ↦ signedPower p (h e.2 - h e.1) := by
    funext e
    simp only [diagonalReflectionCurrent, diagonalReflectionEdge, hrel]
  have he := vertexCharge_diagonalReflectionCurrent
    (fun e ↦ signedPower p (g e.2 - g e.1)) (diagonalReflection a)
  rw [diagonalReflection_involution, heq] at he
  exact he.symm

/-- The reflection fixing both electrodes leaves their charge laws unchanged. -/
theorem minimizing_voltage_charge_verticalMirror {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    (a : Vertex n) :
    vertexCharge (fun e ↦ signedPower p (h e.2 - h e.1)) (verticalMirror a) =
      vertexCharge (fun e ↦ signedPower p (h e.2 - h e.1)) a := by
  let g (x : Vertex n) := h (diagonalReflection x)
  let f (x : Vertex n) := g (horizontalMirror x)
  have hg (x : Vertex n) : h (diagonalReflection x) = g x := rfl
  have hf (x : Vertex n) : g (horizontalMirror x) = f x := rfl
  have hrel (x : Vertex n) : f (diagonalReflection x) = h x :=
    minimizing_voltage_verticalMirror hp hh hmin x
  rw [verticalMirror, vertexCharge_diagonalReflection_voltage p hg,
    vertexCharge_horizontalMirror_voltage p hf, vertexCharge_diagonalReflection_voltage p hrel]

end AttainmentCarpet
