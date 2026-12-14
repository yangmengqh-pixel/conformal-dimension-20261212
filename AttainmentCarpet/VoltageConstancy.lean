module

public import AttainmentCarpet.InteriorCellRoutes
public import AttainmentCarpet.RouteVoltageBound

/-!
# Local vanishing voltage energy forces a constant limit

Separate two neighborhoods of unequal voltage. A coarse route inside
the open model supplies bounded-cost port tests on every fine graph.
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet

theorem voltage_constant_of_arbitrarily_small_local_energy {p κ : ℝ} (hp : 1 < p)
    (hκ : 0 < κ) (hcap : ∀ m > 0, κ ≤ oppositeColumnCapacity m p)
    (G : Carpet → ℝ) (hG : Continuous G)
    (hsmall : ∀ (C : Set Carpet), IsCompact C → C ⊆ gridCellInterior (cornerVertex 0) →
      ∀ (k : ℕ) (ε : ℝ), 0 < ε → ∃ (m : ℕ) (g : Vertex (k+m) → ℝ)
        (P : Finset (Vertex (k+m) × Vertex (k+m))),
        0 < m ∧ P ⊆ edges (k+m) ∧ (∑ e ∈ P, |g e.2-g e.1|^p) < ε ∧
        (∀ e ∈ edges (k+m), ∀ c : Vertex k, gridCellInCarpet c ⊆ C →
          e.1 ∈ range (subcellVertex (m := m) c) → e ∈ P) ∧
        ∀ (c : Vertex k), gridCellInCarpet c ⊆ C →
          ∀ z : Vertex m, ∀ x ∈ gridCellInCarpet (subcellVertex c z), |g (subcellVertex c z)-G x| < ε) :
    ∀ x y, G x = G y := by
  intro x y
  wlog hxy : G x ≤ G y generalizing x y with hswap
  · exact (hswap y x (le_of_not_ge hxy)).symm
  by_contra hne
  have hlt : G x < G y := lt_of_le_of_ne hxy hne
  let gap := (G y-G x)/4
  have hgap : 0 < gap := div_pos (sub_pos.mpr hlt) (by norm_num)
  let U := {z | G z < G x+gap}
  let V := {z | G y-gap < G z}
  have hU : IsOpen U := isOpen_lt hG continuous_const
  have hV : IsOpen V := isOpen_lt continuous_const hG
  have hxU : x ∈ U := lt_add_of_pos_right _ hgap
  have hyV : y ∈ V := sub_lt_self _ hgap
  obtain ⟨C,hC,hCO,k,a,b,haU,hbV,haC,hbC,hr⟩ :=
    exists_interior_side_route U V hU hV ⟨x,hxU⟩ ⟨y,hyV⟩
  let K := {a : Vertex k | gridCellInCarpet a ⊆ C}
  obtain ⟨B,hB,hroute⟩ := exists_route_voltage_bound K hr hp hκ hcap
  let r := gap/(B+1)
  have hB₀ : 0 < B+1 := by linarith only [hB]
  have hr₀ : 0 < r := div_pos hgap hB₀
  let ε := min (gap/4) (r^p)
  have hε : 0 < ε := lt_min (div_pos hgap (by norm_num)) (Real.rpow_pos_of_pos hr₀ _)
  obtain ⟨m,g,P,hm,hP,hE,hP',hg⟩ := hsmall C hC hCO k ε hε
  obtain ⟨w,hw,hpair⟩ := hroute m hm
  have hpair' := hpair g P hP (fun e he z hz ↦ hP' e he z hz)
  have hupper : (∑ e ∈ P, |g e.2-g e.1|^p)^(1/p) ≤ r := by
    have h := Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      (hE.le.trans (min_le_right _ _)) (div_nonneg zero_le_one (zero_lt_one.trans hp).le)
    rw [← Real.rpow_mul hr₀.le,mul_one_div,div_self (zero_lt_one.trans hp).ne',
      Real.rpow_one] at h
    exact h
  have hpairGap : |(∑ z, w z*g (subcellVertex b z))-(∑ z, w z*g (subcellVertex a z))| ≤ gap :=
    hpair'.trans ((mul_le_mul_of_nonneg_left hupper hB).trans
      ((mul_le_mul_of_nonneg_right (show B ≤ B+1 by linarith only) hr₀.le).trans_eq (by
        dsimp only [r]
        rw [mul_comm]
        exact div_mul_cancel₀ _ hB₀.ne')))
  have hsample (u : Vertex k) (hu : gridCellInCarpet u ⊆ C) (z : Vertex m) :
      ∃ x ∈ gridCellInCarpet u, |g (subcellVertex u z)-G x| < ε := by
    have hex : (gridCellInCarpet (subcellVertex u z)).Nonempty := by
      rw [← range_gridMapOnCarpet]
      exact ⟨_,mem_range_self x⟩
    obtain ⟨x,hx⟩ := hex
    have hx' : x ∈ gridCellInCarpet u := gridCellInCarpet_subcell_subset u z hx
    exact ⟨x,hx',hg u hu z x hx⟩
  have haAvg : (∑ z, w z*g (subcellVertex a z)) ≤ G x+gap+ε := by
    calc
      _ ≤ ∑ z, w z*(G x+gap+ε) := by
        apply Finset.sum_le_sum
        intro z _
        obtain ⟨u,hu,hu'⟩ := hsample a haC z
        have h := haU hu
        change G u < G x+gap at h
        exact mul_le_mul_of_nonneg_left (by linarith only [h,(abs_lt.mp hu').2]) (hw.nonneg z)
      _ = _ := by rw [← Finset.sum_mul,hw.total,one_mul]
  have hbAvg : G y-gap-ε ≤ ∑ z, w z*g (subcellVertex b z) := by
    calc
      _ = ∑ z, w z*(G y-gap-ε) := by rw [← Finset.sum_mul,hw.total,one_mul]
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro z _
        obtain ⟨u,hu,hu'⟩ := hsample b hbC z
        have h := hbV hu
        change G y-gap < G u at h
        exact mul_le_mul_of_nonneg_left (by linarith only [h,(abs_lt.mp hu').1]) (hw.nonneg z)
  dsimp only [gap] at hpairGap haAvg hbAvg
  have hεgap := min_le_left (gap/4) (r^p)
  change ε ≤ gap/4 at hεgap
  dsimp only [gap] at hεgap
  linarith only [haAvg,hbAvg,(abs_le.mp hpairGap).2,hεgap,hlt]

end AttainmentCarpet
