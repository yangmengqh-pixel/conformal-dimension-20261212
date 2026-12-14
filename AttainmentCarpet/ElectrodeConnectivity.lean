module

public import AttainmentCarpet.VoltageLevels

/-!
# Complete electrode columns and connected voltage cuts

The two exterior columns have no deleted squares. Together with escape to
the electrodes, their paths give the connected sublevel and superlevel sets
used for the alternating-endpoints argument in Lemma 2.1.
-/

public section

open SimpleGraph Relation

namespace AttainmentCarpet

private theorem rightmost_digit {n k : ℕ} (hk : k < n) :
    ((3 ^ n - 1) / 3 ^ k) % 3 = 2 := by
  induction n generalizing k with
  | zero => omega
  | succ n ih =>
    have hw := grid_width_pos n
    have hlast : (3 : ℕ) ^ (n + 1) - 1 = 3 * (3 ^ n - 1) + 2 := by
      rw [pow_succ']
      omega
    cases k with
    | zero => simp [hlast]
    | succ k =>
      rw [hlast, pow_succ', ← Nat.div_div_eq_div_mul, div_three_append_digit _ _ (by decide)]
      exact ih (Nat.lt_of_succ_lt_succ hk)

theorem electrode_digit_ne_one {n x : ℕ} (hx : x = 0 ∨ x + 1 = 3 ^ n)
    (k : Fin n) : (x / 3 ^ k.val) % 3 ≠ 1 := by
  rcases hx with rfl | hx
  · simp
  · have heq : x = 3 ^ n - 1 := by omega
    rw [heq, rightmost_digit k.isLt]
    decide

/-- The vertex in row `y` of either electrode column. -/
@[expose] def columnVertex {n : ℕ} (x y : Fin (3 ^ n))
    (hx : x.val = 0 ∨ x.val + 1 = 3 ^ n) : Vertex n :=
  ⟨(x, y), fun k h ↦ electrode_digit_ne_one hx k h.1⟩

/-- In a fixed electrode column, all vertices can be joined using only
vertices of that column. -/
theorem electrode_column_path {n : ℕ} (a b : Vertex n)
    (ha : a.val.1.val = 0 ∨ a.val.1.val + 1 = 3 ^ n) (hab : a.val.1 = b.val.1) :
    ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧
      u.val.1 = a.val.1 ∧ v.val.1 = a.val.1) a b := by
  let R (u v : Vertex n) := (sideGraph n).Adj u v ∧ u.val.1 = a.val.1 ∧ v.val.1 = a.val.1
  have hsymm {u v} (h : R u v) : R v u := ⟨h.1.symm, h.2.2, h.2.1⟩
  have reverse {u v} (hw : ReflTransGen R u v) : ReflTransGen R v u := by
    induction hw with
    | refl => exact .refl
    | tail _ hstep ih => exact (ReflTransGen.single (hsymm hstep)).trans ih
  let V (y : ℕ) (hy : y < 3 ^ n) := columnVertex a.val.1 ⟨y, hy⟩ ha
  have up (i k : ℕ) (hi : i < 3 ^ n) (hk : i + k < 3 ^ n) :
      ReflTransGen R (V i hi) (V (i + k) hk) := by
    induction k with
    | zero => simpa only [Nat.add_zero] using
        (ReflTransGen.refl : ReflTransGen R (V i hi) (V i hi))
    | succ k ih =>
      have hprev : i + k < 3 ^ n := by omega
      exact (ih hprev).tail ⟨Or.inl (Or.inr ⟨rfl, rfl⟩), rfl, rfl⟩
  have join (i j : ℕ) (hi : i < 3 ^ n) (hj : j < 3 ^ n) (hij : i ≤ j) :
      ReflTransGen R (V i hi) (V j hj) := by
    have hidx : i + (j - i) < 3 ^ n := by omega
    have hV : V (i + (j - i)) hidx = V j hj := by
      apply Subtype.ext
      exact Prod.ext rfl (Fin.ext (show i + (j - i) = j by omega))
    rw [← hV]
    exact up i (j - i) hi hidx
  have hea : V a.val.2.val a.val.2.isLt = a := rfl
  have heb : V b.val.2.val b.val.2.isLt = b := by
    apply Subtype.ext
    exact Prod.ext hab rfl
  change ReflTransGen R a b
  rw [← hea, ← heb]
  rcases le_total a.val.2.val b.val.2.val with h | h
  · exact join _ _ a.val.2.isLt b.val.2.isLt h
  · exact reverse (join _ _ b.val.2.isLt a.val.2.isLt h)

private theorem restricted_path_of_step {n : ℕ} {a b : Vertex n} (P : Vertex n → Prop)
    (ha : P a) (hw : ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ P v) a b) :
    P b ∧ ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ P u ∧ P v) a b := by
  induction hw with
  | refl => exact ⟨ha, .refl⟩
  | tail _ hstep ih => exact ⟨hstep.2, ih.2.tail ⟨hstep.1, ih.1, hstep.2⟩⟩

private theorem reverse_restricted_path {n : ℕ} {a b : Vertex n} (P : Vertex n → Prop)
    (hw : ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ P u ∧ P v) a b) :
    ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ P u ∧ P v) b a := by
  induction hw with
  | refl => exact .refl
  | tail _ hstep ih => exact (ReflTransGen.single ⟨hstep.1.symm, hstep.2.2, hstep.2.1⟩).trans ih

/-- The strict low set of the minimizing voltage is connected for `0 < t < 1`. -/
theorem sublevel_connected {n : ℕ} {p : ℝ} (hp : 1 < p) {h : Vertex n → ℝ}
    (hh : HasElectrodeValues h)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) {a b : Vertex n}
    (ha : h a < t) (hb : h b < t) :
    ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ h u < t ∧ h v < t) a b := by
  obtain ⟨c, hc, hac⟩ := exists_left_sublevel_path hp hh hmin ha ht₁
  obtain ⟨d, hd, hbd⟩ := exists_left_sublevel_path hp hh hmin hb ht₁
  let P (v : Vertex n) := h v < t
  have hac' := (restricted_path_of_step P ha
    (ReflTransGen.mono (fun _ _ hstep ↦ ⟨hstep.1, hstep.2.trans_lt ha⟩) a c hac)).2
  have hbd' := (restricted_path_of_step P hb
    (ReflTransGen.mono (fun _ _ hstep ↦ ⟨hstep.1, hstep.2.trans_lt hb⟩) b d hbd)).2
  have hcd : c.val.1 = d.val.1 := Fin.ext (hc.trans hd.symm)
  have hcol := electrode_column_path c d (Or.inl hc) hcd
  have hcd' : ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ P u ∧ P v) c d :=
    ReflTransGen.mono (fun u v hstep ↦
      ⟨hstep.1, (hh.1 u (hstep.2.1 ▸ hc)).trans_lt ht₀,
        (hh.1 v (hstep.2.2 ▸ hc)).trans_lt ht₀⟩) c d hcol
  exact hac'.trans (hcd'.trans (reverse_restricted_path P hbd'))

/-- The strict high set of the minimizing voltage is connected for `0 < t < 1`. -/
theorem superlevel_connected {n : ℕ} {p : ℝ} (hp : 1 < p) {h : Vertex n → ℝ}
    (hh : HasElectrodeValues h)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    {t : ℝ} (ht₀ : 0 < t) (ht₁ : t < 1) {a b : Vertex n}
    (ha : t < h a) (hb : t < h b) :
    ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ t < h u ∧ t < h v) a b := by
  obtain ⟨c, hc, hac⟩ := exists_right_superlevel_path hp hh hmin ht₀ ha
  obtain ⟨d, hd, hbd⟩ := exists_right_superlevel_path hp hh hmin ht₀ hb
  let P (v : Vertex n) := t < h v
  have hac' := (restricted_path_of_step P ha
    (ReflTransGen.mono (fun _ _ hstep ↦ ⟨hstep.1, ha.trans_le hstep.2⟩) a c hac)).2
  have hbd' := (restricted_path_of_step P hb
    (ReflTransGen.mono (fun _ _ hstep ↦ ⟨hstep.1, hb.trans_le hstep.2⟩) b d hbd)).2
  have hcd : c.val.1 = d.val.1 := Fin.ext (by omega)
  have hcol := electrode_column_path c d (Or.inr hc) hcd
  have hcd' : ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ P u ∧ P v) c d :=
    ReflTransGen.mono (fun u v hstep ↦
      ⟨hstep.1, ht₁.trans_eq (hh.2 u (hstep.2.1 ▸ hc)).symm,
        ht₁.trans_eq (hh.2 v (hstep.2.2 ▸ hc)).symm⟩) c d hcol
  exact hac'.trans (hcd'.trans (reverse_restricted_path P hbd'))

end AttainmentCarpet
