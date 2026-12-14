module

public import AttainmentCarpet.MarkedHorizontalTiles
public import AttainmentCarpet.SidePorts

/-!
# Walking between corner labels at a vertex

The four incident corner labels are joined across missing steps or
across original edges touching the vertex. At an electrode column the
other three steps still connect the four labels.
-/

public section

open Set Relation

namespace AttainmentCarpet

/-- Two stream values occur at the endpoints of an edge touching a vertex. -/
@[expose] def IncidentVertexStreamStep {n : ℕ} (a : Vertex n) (S : ℕ → ℕ → ℝ) (s t : ℝ) : Prop :=
  ∃ e ∈ edges n, a ∈ ({e.1,e.2} : Set (Vertex n)) ∧
    uIcc (S (rightCorner e).val.1 (rightCorner e).val.2) (S (leftCorner e).val.1 (leftCorner e).val.2) =
      uIcc s t

theorem incidentVertexStreamStep_symm {n : ℕ} (a : Vertex n) (S : ℕ → ℕ → ℝ) :
    Std.Symm (IncidentVertexStreamStep a S) := by
  constructor
  intro s t h
  obtain ⟨e,he,ha,hs⟩ := h
  exact ⟨e,he,ha,hs.trans (uIcc_comm _ _)⟩

private theorem incidentVertexStreamStep_up {n : ℕ} {a : Vertex n} {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S) {i j : ℕ}
    (hi : 0 < i) (hI : i < 3 ^ n) (hj : j < 3 ^ n)
    (hinc : ∀ e ∈ edges n, CrossesUpward e i j → a ∈ ({e.1,e.2} : Set (Vertex n))) :
    ReflTransGen (IncidentVertexStreamStep a S) (S i j) (S i (j+1)) := by
  by_cases hk : ∃ e ∈ edges n, CrossesUpward e i j
  · obtain ⟨e,he,hcross⟩ := hk
    have h := hinc e he hcross
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hcross
    refine .single ⟨e,he,h,?_⟩
    simp only [rightCorner,leftCorner,h₁,h₂,h₃,h₄]
  · have hJ : horizontalCurrent J i j = 0 := Finset.sum_eq_zero
      fun e he ↦ ite_eq_right (fun hc ↦ hk ⟨e,he,hc⟩)
    have h := hS.upStep i hi hI j hj
    rw [hJ,sub_eq_zero] at h
    rw [h]

private theorem incidentVertexStreamStep_right {n : ℕ} {a : Vertex n} {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S) {i j : ℕ}
    (hi : i < 3 ^ n) (hj : j ≤ 3 ^ n)
    (hinc : ∀ e ∈ edges n, CrossesRightward e i j → a ∈ ({e.1,e.2} : Set (Vertex n))) :
    ReflTransGen (IncidentVertexStreamStep a S) (S i j) (S (i+1) j) := by
  by_cases hk : ∃ e ∈ edges n, CrossesRightward e i j
  · obtain ⟨e,he,hcross⟩ := hk
    have h := hinc e he hcross
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hcross
    refine .single ⟨e,he,h,?_⟩
    simp only [rightCorner,leftCorner,h₁,h₂,h₃,h₄,uIcc_comm]
  · have hJ : verticalCurrent J i j = 0 := Finset.sum_eq_zero
      fun e he ↦ ite_eq_right (fun hc ↦ hk ⟨e,he,hc⟩)
    have h := hS.rightStep i hi j hj
    rw [hJ,neg_zero,sub_eq_zero] at h
    rw [h]

theorem incidentVertexStreamSteps {n : ℕ} (hn : 0 < n) {J : Vertex n × Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S) (a : Vertex n)
    {i j u v : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) (hu : u ≤ 1) (hv : v ≤ 1) :
    ReflTransGen (IncidentVertexStreamStep a S) (S (a.val.1.val+i) (a.val.2.val+j))
      (S (a.val.1.val+u) (a.val.2.val+v)) := by
  let x := a.val.1.val
  let y := a.val.2.val
  let Q := IncidentVertexStreamStep a S
  have hsym := symmetric_reflTransGen_of_symmetric (incidentVertexStreamStep_symm a S)
  have hlo : ReflTransGen Q (S x y) (S (x+1) y) := by
    apply incidentVertexStreamStep_right hS a.val.1.isLt a.val.2.isLt.le
    intro e _ hc
    have h₂ : e.2 = a := gridPosition_injective n (Prod.ext hc.2.2.2 hc.2.2.1)
    exact Or.inr h₂.symm
  have hhi : ReflTransGen Q (S x (y+1)) (S (x+1) (y+1)) := by
    apply incidentVertexStreamStep_right hS a.val.1.isLt a.val.2.isLt
    intro e _ hc
    have h₁ : e.1 = a := gridPosition_injective n (Prod.ext hc.2.1 (Nat.add_right_cancel hc.1))
    exact Or.inl h₁.symm
  have hside : ReflTransGen Q (S x y) (S x (y+1)) := by
    by_cases h : 0 < x
    · apply incidentVertexStreamStep_up hS h a.val.1.isLt a.val.2.isLt
      intro e _ hc
      have h₂ : e.2 = a := gridPosition_injective n (Prod.ext hc.2.2.1 hc.2.2.2)
      exact Or.inr h₂.symm
    · have h₀ : x = 0 := Nat.eq_zero_of_not_pos h
      have hw : x+1 < 3 ^ n := by
        rw [h₀,zero_add]
        exact one_lt_pow₀ (by decide : 1 < (3 : ℕ)) hn.ne'
      have hE : ReflTransGen Q (S (x+1) y) (S (x+1) (y+1)) := by
        apply incidentVertexStreamStep_up hS (Nat.succ_pos _) hw a.val.2.isLt
        intro e _ hc
        have h₁ : e.1 = a := gridPosition_injective n (Prod.ext (Nat.add_right_cancel hc.1) hc.2.1)
        exact Or.inl h₁.symm
      exact hlo.trans (hE.trans (hsym.symm _ _ hhi))
  have hfrom (k l : ℕ) (hk : k ≤ 1) (hl : l ≤ 1) : ReflTransGen Q (S x y) (S (x+k) (y+l)) := by
    have hk' : k = 0 ∨ k = 1 := by omega
    have hl' : l = 0 ∨ l = 1 := by omega
    rcases hk' with rfl | rfl <;> rcases hl' with rfl | rfl
    · exact .refl
    · exact hside
    · exact hlo
    · exact hside.trans hhi
  exact (hsym.symm _ _ (hfrom i j hi hj)).trans (hfrom u v hu hv)

end AttainmentCarpet
