module

public import AttainmentCarpet.CrossingDensityEnergy
public import AttainmentCarpet.DisjointCellSelection
public import AttainmentCarpet.LocalCrossingDensity
public import AttainmentCarpet.MixedCoverGeometry

/-!
# The cost of a mixed-depth cover

For fixed quasisymmetry control, the sum of the critical powers of cell
diameters over a finite cover of a fine generation has a positive
lower bound. The fine generation is chosen after all cover depths.
-/

public section

open Set SimpleGraph
open scoped NNReal BigOperators

namespace AttainmentCarpet

local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ

private theorem gridCell_subset_window_of_close {k : ℕ} {a b : Vertex k}
    (h : b ∈ closeGridCells a) : gridCellInCarpet b ⊆ GridWindow a 2 := by
  intro x hx j
  have hc := gridCellInCarpet_subset_gridWindow b hx j
  obtain ⟨hl,hr⟩ := mem_closeGridCells.mp h j
  have hl' : (gridIndex a j : ℝ) ≤ gridIndex b j+1 := by exact_mod_cast hl
  have hr' : (gridIndex b j : ℝ) ≤ gridIndex a j+1 := by exact_mod_cast hr
  obtain ⟨h₁,h₂⟩ := abs_le.mp hc
  change |(3:ℝ)^k*x.val j-(gridIndex a j:ℝ)| ≤ 2
  exact abs_le.mpr ⟨by linarith only [h₁,hl'],by linarith only [h₂,hr']⟩

private theorem exists_localCrossingDensity_atDepth {k n : ℕ} (hk : 2 ≤ k) (hkn : k < n)
    {p : ℝ} (hp : 0 < p) (a : Vertex k) :
    ∃ g : Vertex n → ℝ, (∀ u, 0 ≤ g u) ∧
      (∀ u, 0 < g u → gridCellInCarpet u ⊆ GridWindow a 2) ∧
      (∑ u, g u ^ p) ≤ 36 * oppositeColumnCapacity (n-k) p ∧
      ∀ (u v : Vertex n), u.val.1.val = 0 → v.val.1.val+1 = 3^n →
        ∀ w : (sideGraph n).Walk u v, (∃ z ∈ w.support, IsGridAncestor a z) →
          1 ≤ ∑ z ∈ w.support.toFinset, g z := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hkn.le
  obtain ⟨g,hg,hout,hcost,hwalk⟩ := exists_localCrossingDensity (m := m) hk (by omega) hp a
  have hprefix (u : Vertex (k+m)) : IsGridAncestor (fineBlockPrefix u) u := by
    refine ⟨Nat.le_add_right _ _,fun j ↦ ?_⟩
    rw [Nat.add_sub_cancel_left,gridIndex_fineBlockPrefix]
  simp only [Nat.add_sub_cancel_left]
  refine ⟨g,hg,?_,hcost,?_⟩
  · intro u hu
    have hc : fineBlockPrefix u ∈ closeGridCells a := by
      by_contra hn
      exact hu.ne' (hout _ hn)
    exact (hprefix u).cell_subset.trans (gridCell_subset_window_of_close hc)
  · intro u v hu hv w
    rintro ⟨z,hz,hza⟩
    exact hwalk u v hu hv w ⟨z,hz,ancestor_eq_of_gridIndex (hprefix z) hza⟩

private theorem exists_late_record_bound (I : ℕ → ℝ) {κ : ℝ} (hκ : 0 < κ)
    (hI : ∀ n > 0, κ ≤ I n) :
    ∃ C > (0:ℝ), ∀ M : ℕ, ∃ n > M, ∀ m > 0, m ≤ n → I m ≤ C*I n := by
  classical
  by_cases hb : BddAbove (I '' Ioi (0:ℕ))
  · obtain ⟨B,hB⟩ := hb
    have hκB : κ ≤ B := (hI 1 Nat.one_pos).trans (hB ⟨1,Nat.one_pos,rfl⟩)
    refine ⟨B/κ,div_pos (hκ.trans_le hκB) hκ,fun M ↦ ⟨M+1,by omega,?_⟩⟩
    intro m hm _
    have h := mul_le_mul_of_nonneg_left (hI (M+1) (by omega)) (div_nonneg (hκ.trans_le hκB).le hκ.le)
    rw [div_mul_cancel₀ _ hκ.ne'] at h
    exact (hB ⟨m,hm,rfl⟩).trans h
  · refine ⟨1,zero_lt_one,fun M ↦ ?_⟩
    let B := (Finset.range (M+1)).sup' ⟨0,Finset.mem_range.mpr (by omega)⟩ I
    have he : ∃ n : ℕ, 0 < n ∧ B < I n := by
      by_contra! h
      exact hb ⟨B,by rintro _ ⟨n,hn,rfl⟩; exact h n hn⟩
    let n := Nat.find he
    have hn := Nat.find_spec he
    have hnM : M < n := by
      by_contra! h
      exact hn.2.not_ge (Finset.le_sup' I (Finset.mem_range.mpr (by omega : n < M+1)))
    refine ⟨n,hnM,fun m hm hmn ↦ ?_⟩
    rw [one_mul]
    rcases hmn.eq_or_lt with rfl | h
    · exact le_rfl
    · exact (le_of_not_gt fun hh ↦ Nat.find_min he h ⟨hm,hh⟩).trans hn.2.le

private theorem exists_fixedControl_shallow_diameter (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : StrictMono η) :
    ∃ δ > (0:ℝ), ∀ θ : MetricSpace Carpet, HasQuasisymmetryControl η θ →
      @Metric.diam Carpet pMetric[θ] (univ : Set Carpet) = 1 →
      ∀ (k : ℕ) (u : Vertex k), k < 2 → δ ≤ carpetCellDiameter θ u := by
  obtain ⟨δ,hδ,hsep⟩ := fixedControl_exists_dist_lower η hη (δ := 1/6) (by norm_num)
  refine ⟨δ,hδ,fun θ hθ hd k u hk ↦ ?_⟩
  obtain ⟨x,y,hx,hy,hxy,_⟩ := euclidean_cell_interior_ball u
  have hs : (1:ℝ)/6 ≤ dist x y := by
    have he : k = 0 ∨ k = 1 := by omega
    rcases he with rfl | rfl <;> norm_num at hxy ⊢ <;> linarith only [hxy]
  exact (hsep θ hθ hd x y hs).trans
    (@Metric.dist_le_diam_of_mem Carpet _ _ _ pMetric[θ]
      (@IsCompact.isBounded Carpet pMetric[θ] _
        ((hθ.quasisymmetric hη).isCompact (isCompact_gridCellInCarpet u))) hx hy)

theorem exists_fixedControl_mixedCover_lower (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : StrictMono η)
    {p κ : ℝ} (hp : 1 ≤ p) (hκ : 0 < κ) (hI : ∀ n > 0, κ ≤ oppositeColumnCapacity n p) :
    ∃ c ∈ Ioc (0:ℝ) 1, ∀ θ : MetricSpace Carpet, HasQuasisymmetryControl η θ →
      @Metric.diam Carpet pMetric[θ] (univ : Set Carpet) = 1 →
      ∀ (M : ℕ) (P : Finset CarpetGridNode), (∀ a ∈ P, a.1 ≤ M) →
        (∀ n ≥ M, ∀ v : Vertex n, ∃ a ∈ P, IsGridAncestor a.2 v) →
        c ≤ ∑ a ∈ P, carpetCellDiameter θ a.2 ^ p := by
  classical
  have hp₀ : 0 < p := zero_lt_one.trans_le hp
  obtain ⟨C,hC,hrec⟩ := exists_late_record_bound (fun n ↦ oppositeColumnCapacity n p) hκ hI
  obtain ⟨δ,hδ,hsmall⟩ := exists_fixedControl_shallow_diameter η hη
  obtain ⟨s,hs,hcross⟩ := exists_fixedControl_crossing_cover_cost η hη
  let A := 18 * (2:ℝ)^(p-1) / s^p
  let B := A*(36*C)
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  let c := min 1 (min (δ^p) B⁻¹)
  have hc : 0 < c := lt_min zero_lt_one (lt_min (Real.rpow_pos_of_pos hδ _) (inv_pos.mpr hB))
  refine ⟨c,⟨hc,min_le_left _ _⟩,fun θ hθ hd M P hP hcov ↦ ?_⟩
  let D (a : CarpetGridNode) := carpetCellDiameter θ a.2
  have hD (a : CarpetGridNode) : 0 ≤ D a := @Metric.diam_nonneg Carpet _ pMetric[θ]
  by_cases hshallow : ∃ a ∈ P, a.1 < 2
  · obtain ⟨a,ha,ha'⟩ := hshallow
    calc
      c ≤ δ^p := (min_le_right _ _).trans (min_le_left _ _)
      _ ≤ D a ^ p := Real.rpow_le_rpow hδ.le (hsmall θ hθ hd a.1 a.2 ha') hp₀.le
      _ ≤ _ := Finset.single_le_sum (fun b _ ↦ Real.rpow_nonneg (hD b) _) ha
  push Not at hshallow
  obtain ⟨n,hn,hN⟩ := hrec M
  have hn₀ : 0 < n := by omega
  have hPne : P.Nonempty := by
    obtain ⟨a,ha,_⟩ := hcov n hn.le (cornerVertex n)
    exact ⟨a,ha⟩
  have he (a : P) := exists_localCrossingDensity_atDepth (hshallow a a.2)
    ((hP a a.2).trans_lt hn) hp₀ a.val.2
  choose q hq hqwin hqcost hqwalk using he
  let W (a : P) (u : Vertex n) := D a * q a u
  let g (u : Vertex n) := P.attach.sup' (by simpa using hPne) (fun a ↦ W a u)
  have hW (a : P) (u : Vertex n) : 0 ≤ W a u := mul_nonneg (hD a) (hq a u)
  have hg (u : Vertex n) : 0 ≤ g u := by
    obtain ⟨a,ha⟩ := hPne
    exact (hW ⟨a,ha⟩ u).trans (Finset.le_sup' (fun a ↦ W a u) (Finset.mem_attach P ⟨a,ha⟩))
  have hgpow (u : Vertex n) : g u ^ p ≤ ∑ a ∈ P.attach, (W a u)^p := by
    obtain ⟨a,ha,he⟩ := Finset.exists_mem_eq_sup' (s := P.attach) (by simpa using hPne)
      (fun a ↦ W a u)
    change g u = W a u at he
    rw [he]
    exact Finset.single_le_sum (fun b _ ↦ Real.rpow_nonneg (hW b u) _) ha
  have hcost : (∑ u, g u ^ p) ≤ (36*C*oppositeColumnCapacity n p) * ∑ a ∈ P, D a ^ p := by
    refine (Finset.sum_le_sum (fun u _ ↦ hgpow u)).trans ?_
    rw [Finset.sum_comm,Finset.mul_sum]
    conv_rhs => rw [← Finset.sum_attach]
    apply Finset.sum_le_sum
    intro a _
    have ha := hN (n-a.val.1) (by have := hP a a.2; omega) (Nat.sub_le _ _)
    have hsum := (hqcost a).trans (mul_le_mul_of_nonneg_left ha (by norm_num : (0:ℝ) ≤ 36))
    simp only [W,Real.mul_rpow (hD _) (hq _ _),← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg (hD a) _)).trans_eq (by ring)
  have hadm (u v : Vertex n) (hu : u.val.1.val = 0) (hv : v.val.1.val+1 = 3^n)
      (w : (sideGraph n).Walk u v) : s ≤ ∑ z ∈ w.support.toFinset, g z := by
    let S (a : P) := GridWindow a.val.2 2
    let R := P.attach.filter (fun a ↦ ∃ z ∈ w.support, IsGridAncestor a.val.2 z)
    have hS (a : P) : (S a).Nonempty := by
      obtain ⟨x,_,hx,_,_,_⟩ := euclidean_cell_interior_ball a.val.2
      exact ⟨x,gridWindow_mono _ (by norm_num) (gridCellInCarpet_subset_gridWindow _ hx)⟩
    obtain ⟨T,hT,hdis,hsel⟩ := exists_pairwiseDisjoint_subcover R S
      (fun a ↦ -(a.val.1 : ℤ)) (fun a _ ↦ hS a)
    let T' : Finset CarpetGridNode := T.map ⟨Subtype.val,Subtype.val_injective⟩
    have hcover (z : Vertex n) (hz : z ∈ w.support) :
        ∃ b ∈ T', gridCellInCarpet z ⊆ GridWindow b.2 8 := by
      obtain ⟨a,ha,hza⟩ := hcov n hn.le z
      have ha' : (⟨a,ha⟩ : P) ∈ R := Finset.mem_filter.mpr
        ⟨Finset.mem_attach _ _,z,hz,hza⟩
      obtain ⟨b,hb,hsize,hinter⟩ := hsel _ ha'
      have hdepth : b.val.1 ≤ a.1 := by
        have hcast : (b.val.1 : ℤ) ≤ a.1 := neg_le_neg_iff.mp hsize
        exact_mod_cast hcast
      exact ⟨b,Finset.mem_map.mpr ⟨b,hb,rfl⟩,
        hza.cell_subset.trans (gridCell_subset_enlarged_of_window_meets a.2 b.val.2 hdepth hinter)⟩
    have hspan := hcross θ hθ hd hu hv w T' hcover
    change s ≤ ∑ a ∈ T', D a at hspan
    rw [Finset.sum_map] at hspan
    have hvisit (a : P) (ha : a ∈ T) : 1 ≤ ∑ z ∈ w.support.toFinset, q a z :=
      hqwalk a u v hu hv w (Finset.mem_filter.mp (hT ha)).2
    have hcharge (z : Vertex n) : (∑ a ∈ T, W a z) ≤ g z := by
      by_cases hz : ∃ a ∈ T, 0 < W a z
      · obtain ⟨a,ha,haz⟩ := hz
        have hqa : 0 < q a z := by
          by_contra! hn
          exact haz.not_ge (mul_nonpos_of_nonneg_of_nonpos (hD a) hn)
        rw [Finset.sum_eq_single a]
        · exact Finset.le_sup' (fun a ↦ W a z) (Finset.mem_attach P a)
        · intro b hb hba
          apply (hW b z).antisymm'
          by_contra! hn
          have hqb : 0 < q b z := by
            by_contra! hh
            exact hn.not_ge (mul_nonpos_of_nonneg_of_nonpos (hD b) hh)
          obtain ⟨x,_,hx,_,_,_⟩ := euclidean_cell_interior_ball z
          exact (hdis ha hb hba.symm).ne_of_mem (hqwin a z hqa hx) (hqwin b z hqb hx) rfl
        · exact fun h ↦ False.elim (h ha)
      · push Not at hz
        exact (Finset.sum_nonpos hz).trans (hg z)
    calc
      s ≤ ∑ a ∈ T, D a := hspan
      _ ≤ ∑ a ∈ T, ∑ z ∈ w.support.toFinset, W a z := by
        apply Finset.sum_le_sum
        intro a ha
        dsimp only [W]
        rw [← Finset.mul_sum]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hvisit a ha) (hD a)
      _ = ∑ z ∈ w.support.toFinset, ∑ a ∈ T, W a z := Finset.sum_comm
      _ ≤ _ := Finset.sum_le_sum (fun z _ ↦ hcharge z)
  have hE := oppositeColumnCapacity_le_crossingDensityEnergy hn₀ hp hs g hg hadm
  have hE' := hE.trans (mul_le_mul_of_nonneg_left hcost hA.le)
  change oppositeColumnCapacity n p ≤ A*((36*C*oppositeColumnCapacity n p) *
    ∑ a ∈ P, D a ^ p) at hE'
  rw [show A*((36*C*oppositeColumnCapacity n p)*(∑ a ∈ P, D a ^ p)) =
      (B*(∑ a ∈ P, D a ^ p))*oppositeColumnCapacity n p by dsimp [B]; ring] at hE'
  have hone : 1 ≤ B*(∑ a ∈ P, D a ^ p) :=
    (mul_le_mul_iff_left₀ (hκ.trans_le (hI n hn₀))).mp (by simpa only [one_mul] using hE')
  exact ((min_le_right _ _).trans (min_le_right _ _)).trans
    ((inv_eq_one_div B) ▸ (div_le_iff₀ hB).mpr (by rwa [mul_comm]))

end AttainmentCarpet
