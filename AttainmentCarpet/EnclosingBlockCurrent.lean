module

public import AttainmentCarpet.BlockRouting
public import AttainmentCarpet.SeamRayFlux

/-!
# A cycle of blocks with one seam below the ray endpoint

Only the selected seam contributes to the ray through the enclosed
region. The assembled cycle has zero charge and unit ray flux.
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet

/-- The two coarse positions allow an eastward crossing below the ray endpoint. -/
@[expose] def CoarseRayCrossing {k : ℕ} (m : ℕ) (a b : Vertex k) (i j : ℕ) : Prop :=
  gridIndex a 0 + 1 = i ∧ gridIndex b 0 = i ∧ gridIndex a 1 = gridIndex b 1 ∧
    3 ^ m * gridIndex a 1 < j

private theorem lowerRayFlux_add {n : ℕ} (J K : Vertex n × Vertex n → ℝ) (i j : ℕ) :
    lowerRayFlux (fun e ↦ J e + K e) i j = lowerRayFlux J i j + lowerRayFlux K i j := by
  classical
  simp_rw [lowerRayFlux_eq_sum_edges]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro e _
  by_cases h : CrossesLowerRay e i j <;> simp [h]

private theorem lowerRayFlux_eq_zero_of_supportedBetween {k m : ℕ} {a b : Vertex k}
    (J : Vertex (k + m) × Vertex (k + m) → ℝ) (hJ : SupportedBetween (m := m) a b J)
    {i j : ℕ} (h₁ : ¬ CoarseRayCrossing m a b i j) (h₂ : ¬ CoarseRayCrossing m b a i j) :
    lowerRayFlux J (3 ^ m * i) j = 0 := by
  apply lowerRayFlux_eq_zero_of_no_crossing
  intro e _ he
  by_contra hn
  rcases hJ e hn with ⟨ha, hb⟩ | ⟨hb, ha⟩
  · exact h₁ (coarse_indices_of_crossesLowerRay ha hb he)
  · exact h₂ (coarse_indices_of_crossesLowerRay hb ha he)

theorem exists_cycleCurrent_with_unit_ray_flux {k m : ℕ} {ι : Type*} [Fintype ι]
    (a : ι ↪ Vertex k) (next : ι ≃ ι) (hnext : ∀ i, next i ≠ i) (hnext₂ : ∀ i, next (next i) ≠ i)
    (s t : ι → SquareSide) (hst : ∀ i, s i ≠ t i)
    (hjoin : ∀ i, JoinedPorts (a i) (t i) (a (next i)) (s (next i)))
    (W : SquareSide → Vertex m → ℝ)
    (hW : ∀ side, IsPortProbability side.Contains (W side))
    (hM : ∀ side z, W side.mirror (horizontalMirror z) = W side z)
    (hD : ∀ side z, W side.diagonal (diagonalReflection z) = W side z)
    {q C : ℝ} (hq : 1 ≤ q) (hflows : ∀ s t, s ≠ t → HasSideFlow W q C s t)
    {i j : ℕ} (hit : ι)
    (hx : gridIndex (a (next hit)) 0 = gridIndex (a hit) 0 + 1)
    (hcol : gridIndex (a (next hit)) 0 = i)
    (hrow : 3 ^ m * (gridIndex (a hit) 1 + 1) ≤ j)
    (havoid : ∀ u, u ≠ hit → ¬ CoarseRayCrossing m (a u) (a (next u)) i j ∧
      ¬ CoarseRayCrossing m (a (next u)) (a u) i j) :
    ∃ J : Vertex (k + m) × Vertex (k + m) → ℝ,
      (∀ z, vertexCharge J z = 0) ∧
      (∑ e ∈ edges (k + m), |J e| ^ q) ≤ (Fintype.card ι : ℝ) * (C + 1) ∧
      lowerRayFlux J (3 ^ m * i) j = 1 ∧
      ∀ e, J e ≠ 0 → ∃ u v : ι, e.1 ∈ range (subcellVertex (m := m) (a u)) ∧
        e.2 ∈ range (subcellVertex (m := m) (a v)) := by
  classical
  obtain ⟨J, hcharge, hcost, hs, K, L, hsum, hK, hL, hleg⟩ :=
    exists_cycleCurrent_with_legs a next hnext hnext₂ s t hst hjoin W hW hM hD hq hflows
  refine ⟨J, hcharge, hcost, ?_, hs⟩
  have hlo (u : ι) : ¬ CoarseRayCrossing m (a u) (a u) i j := by
    rintro ⟨h₁, h₂, _, _⟩
    omega
  have hK' (u : ι) : lowerRayFlux (K u) (3 ^ m * i) j = 0 :=
    lowerRayFlux_eq_zero_of_supportedBetween (K u) (hK u) (hlo u) (hlo u)
  have hL' (u : ι) (hu : u ≠ hit) : lowerRayFlux (L u) (3 ^ m * i) j = 0 :=
    lowerRayFlux_eq_zero_of_supportedBetween (L u) (hL u) (havoid u hu).1 (havoid u hu).2
  rw [show J = (fun e ↦ (∑ u, K u e) + ∑ u, L u e) from funext hsum,
    lowerRayFlux_add, lowerRayFlux_sum, lowerRayFlux_sum]
  simp only [hK', Finset.sum_const_zero, zero_add]
  rw [Finset.sum_eq_single_of_mem hit (Finset.mem_univ _)]
  · rw [← hcol]
    exact lowerRayFlux_east_seam_eq_one hx hrow (L hit) (hL hit)
      (W (t hit)) (W (s (next hit))) (hleg hit) (hW _).total
  · exact fun u _ hu ↦ hL' u hu

end AttainmentCarpet
