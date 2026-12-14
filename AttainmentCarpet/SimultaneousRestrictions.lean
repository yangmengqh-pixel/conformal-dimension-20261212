module

public import AttainmentCarpet.RestrictedModelEnergy
public import AttainmentCarpet.NormalizedProfileRestriction

/-!
# Simultaneous rows for two sequences of retained cells

For each pair of cells choose one sufficiently fine original row.
Its accuracy is set using both requested normalization scales.
The two restricted graphs have exactly the same remaining depth.
-/

public section

open Set Filter MeasureTheory Function
open scoped ENNReal BigOperators Topology

namespace AttainmentCarpet

namespace ModelTilingSource

variable {p : ℝ} {M : ℕ → ℕ} (W : ModelTilingSource p M)

theorem incidentLimit_of_uniform_profile_and_errors {m : ℕ → ℕ}
    (R : ModelTilingSource p m) (Fj : ℕ → Carpet → ℝ × ℝ) (F : Carpet → ℝ × ℝ)
    (hF : TendstoUniformly Fj F atTop)
    (hV : ∀ j (x : Carpet) (u : Vertex (m j)), x ∈ gridCellInCarpet u →
      |R.voltageLabel j u-(Fj j x).1| < 1/((j:ℝ)+1))
    (hS : ∀ j (x : Carpet) (u : Vertex (m j)) (f : GridFace (m j)),
      x ∈ gridCellInCarpet u → CellTouchesFace u f →
      |R.streamLabel j f-(Fj j x).2| < 1/((j:ℝ)+1)) :
    R.IncidentLimit F := by
  let r (j : ℕ) := 1/((j:ℝ)+1)
  have hlim : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have pair (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, r j < ε/2 ∧
      ∀ x : Carpet, |(Fj j x).1-(F x).1| < ε/2 ∧ |(Fj j x).2-(F x).2| < ε/2 := by
    filter_upwards [hlim.eventually_lt_const (half_pos hε),Metric.tendstoUniformly_iff.mp hF (ε/2) (half_pos hε)]
      with j hj hconv
    refine ⟨hj,fun x ↦ ?_⟩
    have hh := hconv x
    rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,abs_sub_comm (F x).1,abs_sub_comm (F x).2] at hh
    exact hh
  constructor
  · intro ε hε
    filter_upwards [pair ε hε] with j hj x u hxu
    have hh := hV j x u hxu
    have htri := dist_triangle (R.voltageLabel j u) (Fj j x).1 (F x).1
    simp only [Real.dist_eq] at htri
    linarith only [htri,hh,hj.1,(hj.2 x).1]
  · intro ε hε
    filter_upwards [pair ε hε] with j hj x u f hxu huf
    have hh := hS j x u f hxu huf
    have htri := dist_triangle (R.streamLabel j f) (Fj j x).2 (F x).2
    simp only [Real.dist_eq] at htri
    linarith only [htri,hh,hj.1,(hj.2 x).2]

theorem exists_simultaneous_restrictions
    (hM : Tendsto M atTop atTop) {K : Set Carpet} (F : Carpet → ℝ × ℝ)
    (hV : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ x ∈ K, ∀ u : Vertex (M j),
      x ∈ gridCellInCarpet u → |W.voltageLabel j u-(F x).1| < ε)
    (hS : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ x ∈ K, ∀ u : Vertex (M j), ∀ f : GridFace (M j),
      x ∈ gridCellInCarpet u → CellTouchesFace u f → |W.streamLabel j f-(F x).2| < ε)
    (n : ℕ → ℕ) (a : Fin 2 → ∀ j, Vertex (n j))
    (ha : ∀ i j, gridCellInCarpet (a i j) ⊆ K)
    (v s t : Fin 2 → ℕ → ℝ) (ht : ∀ i j, 0 < t i j)
    (G : Fin 2 → Carpet → ℝ × ℝ)
    (hG : ∀ i, TendstoUniformly (fun j x ↦ (((F (gridMapOnCarpet (a i j) x)).1-v i j)/t i j,
      ((F (gridMapOnCarpet (a i j) x)).2-s i j)/(t i j)^(p-1))) (G i) atTop)
    (Good : ℕ → ℕ → Prop) (hGood : ∀ j, ∀ᶠ N in atTop, Good j N) :
    ∃ (σ m : ℕ → ℕ) (he : ∀ j, n j+m j = M (σ j)),
      StrictMono σ ∧ (∀ j, j+1 ≤ m j) ∧ (∀ j, Good j (σ j)) ∧
      ∀ i : Fin 2, (W.restrictNormalized σ n m he (a i) (v i) (s i) (t i) (ht i)).IncidentLimit (G i) := by
  let r (j : ℕ) := 1/((j:ℝ)+1)
  have hr (j : ℕ) : 0 < r j := by dsimp [r]; positivity
  let δ (j : ℕ) := min (min (r j*t 0 j) (r j*t 1 j))
    (min (r j*(t 0 j)^(p-1)) (r j*(t 1 j)^(p-1)))
  have hδ (j : ℕ) : 0 < δ j := lt_min (lt_min (mul_pos (hr j) (ht 0 j)) (mul_pos (hr j) (ht 1 j)))
    (lt_min (mul_pos (hr j) (Real.rpow_pos_of_pos (ht 0 j) _))
      (mul_pos (hr j) (Real.rpow_pos_of_pos (ht 1 j) _)))
  have hδV (i : Fin 2) (j : ℕ) : δ j ≤ r j*t i j := by
    fin_cases i
    · exact (min_le_left _ _).trans (min_le_left _ _)
    · exact (min_le_left _ _).trans (min_le_right _ _)
  have hδS (i : Fin 2) (j : ℕ) : δ j ≤ r j*(t i j)^(p-1) := by
    fin_cases i
    · exact (min_le_right _ _).trans (min_le_left _ _)
    · exact (min_le_right _ _).trans (min_le_right _ _)
  have htake (j : ℕ) : ∃ᶠ N in atTop, (n j+(j+1) ≤ M N ∧ Good j N) ∧
      (∀ x ∈ K, ∀ u : Vertex (M N), x ∈ gridCellInCarpet u → |W.voltageLabel N u-(F x).1| < δ j) ∧
      (∀ x ∈ K, ∀ u : Vertex (M N), ∀ f : GridFace (M N), x ∈ gridCellInCarpet u →
        CellTouchesFace u f → |W.streamLabel N f-(F x).2| < δ j) :=
    (((hM.eventually (eventually_ge_atTop (n j+(j+1)))).and (hGood j)).and
      ((hV (δ j) (hδ j)).and (hS (δ j) (hδ j)))).frequently
  obtain ⟨σ,hσ,hσ'⟩ := extraction_forall_of_frequently htake
  let m (j : ℕ) := M (σ j)-n j
  have hn (j : ℕ) : n j ≤ M (σ j) := (Nat.le_add_right _ _).trans (hσ' j).1.1
  have he (j : ℕ) : n j+m j = M (σ j) := Nat.add_sub_of_le (hn j)
  refine ⟨σ,m,he,hσ,fun j ↦ by have hh := (hσ' j).1.1; dsimp [m]; omega,
    fun j ↦ (hσ' j).1.2,?_⟩
  intro i
  have hl (j : ℕ) := W.restrictNormalized_incident_error σ n m he (a i) (v i) (s i) (t i) (ht i) F j
    (ε := r j)
    (fun x u hx hxu ↦ ((hσ' j).2.1 x (ha i j hx) u hxu).trans_le (hδV i j))
    (fun x u f hx hxu huf ↦ ((hσ' j).2.2 x (ha i j hx) u f hxu huf).trans_le (hδS i j))
  exact incidentLimit_of_uniform_profile_and_errors _ _ _ (hG i)
    (fun j ↦ (hl j).1) (fun j ↦ (hl j).2)

end ModelTilingSource

end AttainmentCarpet
