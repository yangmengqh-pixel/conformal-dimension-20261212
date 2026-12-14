module

public import AttainmentCarpet.FixedControlCells
public import AttainmentCarpet.BlockAddresses

/-!
# Comparable cells meeting a metric ball

Choose a cell through the center whose diameter is comparable to the ball
radius. Inverse ratio control confines the ball to a bounded Euclidean
window at that generation. Forward control bounds the metric diameter of
every cell in the same generation which meets the ball.
-/

public section

open Set
open scoped ENNReal NNReal

namespace AttainmentCarpet

local notation "dCarpet" => euclideanCarpetMetric
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]

theorem carpetCellDiameter_vertexDepthEquiv {n m : ℕ} (e : n = m) (θ : MetricSpace Carpet)
    (a : Vertex n) : carpetCellDiameter θ (vertexDepthEquiv e a) = carpetCellDiameter θ a := by
  subst m
  rfl

theorem carpetCellDiameter_corner_zero (θ : MetricSpace Carpet) :
    carpetCellDiameter θ (cornerVertex 0) = diamIn[θ] (univ : Set Carpet) := by
  have he : gridCellInCarpet (cornerVertex 0) = univ := by
    ext x
    simp [gridCellInCarpet, gridCell, gridMap_depth_zero]
  rw [carpetCellDiameter, he]

theorem exists_fixedControl_blockChild_diameter_lower (η : ℝ≥0 ≃ₜ ℝ≥0)
    (hη : StrictMono η) (n : ℕ) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ θ : MetricSpace Carpet, HasQuasisymmetryControl η θ →
      ∀ k (u : BlockVertex n k) (v : Vertex n),
        a * carpetCellDiameter θ u ≤ carpetCellDiameter θ (blockChildEquiv n k (u,v)) := by
  obtain ⟨ε,hε,hsep⟩ := fixedControl_exists_dist_lower η hη
    (δ := ((3 : ℝ)^n)⁻¹ / 2) (by positivity)
  let a := min (1/2) ε
  refine ⟨a, lt_min (by norm_num) hε, (min_le_left _ _).trans_lt (by norm_num),
    fun θ hθ k u v ↦ ?_⟩
  have hqs := hθ.quasisymmetric hη
  have hu : 0 < diamIn[θ] (gridCellInCarpet u) := carpetCellDiameter_pos hqs u
  let m := normalizedGridMetric θ u hu
  obtain ⟨x,y,hx,hy,hxy,_⟩ := euclidean_cell_interior_ball v
  have hd := hsep m (hθ.normalizedGridMetric hη u hu) (diam_normalizedGridMetric hqs u hu)
    x y hxy
  have hcmp := @Metric.dist_le_diam_of_mem Carpet _ x y pMetric[m]
    (@IsCompact.isBounded Carpet pMetric[m] _ ((hθ.normalizedGridMetric hη u hu).quasisymmetric hη
      |>.isCompact (isCompact_gridCellInCarpet v))) hx hy
  have hh : a ≤ carpetCellDiameter m v := (min_le_right _ _).trans (hd.trans hcmp)
  rw [carpetCellDiameter_subcell hqs u v hu] at hh
  have hchild :
      carpetCellDiameter θ (blockChildEquiv n k (u,v)) =
        carpetCellDiameter θ (subcellVertex u v) :=
    carpetCellDiameter_vertexDepthEquiv (Nat.succ_mul k n).symm θ (subcellVertex u v)
  rw [hchild]
  exact (le_div_iff₀ hu).mp hh

/-- All indices within the indicated integer coordinate distance. -/
@[expose] noncomputable def gridCellsWithin {n : ℕ} (a : Vertex n) (R : ℕ) : Finset (Vertex n) := by
  classical
  exact Finset.univ.filter fun b ↦
    ∀ j, gridIndex a j ≤ gridIndex b j + R ∧ gridIndex b j ≤ gridIndex a j + R

theorem mem_gridCellsWithin {n R : ℕ} {a b : Vertex n} :
    b ∈ gridCellsWithin a R ↔
      ∀ j, gridIndex a j ≤ gridIndex b j + R ∧ gridIndex b j ≤ gridIndex a j + R := by
  classical
  simp [gridCellsWithin]

theorem card_gridCellsWithin_le {n : ℕ} (a : Vertex n) (R : ℕ) :
    (gridCellsWithin a R).card ≤ (2*R+1)^2 := by
  let I (j : Fin 2) := Finset.Icc (gridIndex a j - R) (gridIndex a j + R)
  have hI (j : Fin 2) : (I j).card ≤ 2*R+1 := by
    change (Finset.Icc (gridIndex a j - R) (gridIndex a j + R)).card ≤ 2*R+1
    rw [Nat.card_Icc]
    omega
  have hcard : (I 0 ×ˢ I 1).card ≤ (2*R+1)^2 := by
    rw [Finset.card_product, pow_two]
    exact Nat.mul_le_mul (hI _) (hI _)
  apply (Finset.card_le_card_of_injOn (fun a : Vertex n ↦ (gridIndex a 0,gridIndex a 1)) ?_ ?_).trans hcard
  · intro b hb
    rw [Finset.mem_coe, Finset.mem_product]
    have h (j : Fin 2) : gridIndex b j ∈ I j := by
      have hh := mem_gridCellsWithin.mp hb j
      exact Finset.mem_Icc.mpr ⟨by omega,hh.2⟩
    exact ⟨h 0,h 1⟩
  · intro b _ c _ h
    exact gridPosition_injective _ h

theorem plane_dist_le_two_mul_of_coord_bounds {x y : Plane} {d : ℝ} (hd : 0 ≤ d)
    (h : ∀ j : Fin 2, |x j - y j| ≤ d) : dist x y ≤ 2*d := by
  have hh (j : Fin 2) : (x j - y j)^2 ≤ d^2 := by
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) hd).mpr (h j)
  apply (sq_le_sq₀ dist_nonneg (mul_nonneg zero_le_two hd)).mp
  rw [EuclideanSpace.dist_sq_eq]
  simp only [Fin.sum_univ_two, Real.dist_eq, sq_abs]
  nlinarith only [hh 0, hh 1, sq_nonneg d]

theorem exists_fixedControl_ball_cover_at_comparable_depth
    (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : StrictMono η) {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 0 < N ∧
      ∀ θ : MetricSpace Carpet, HasQuasisymmetryControl η θ →
        ∀ {k : ℕ} (u : Vertex k) (x : Carpet) (r : ℝ), 0 < r →
          x ∈ gridCellInCarpet u →
          a*r ≤ carpetCellDiameter θ u → carpetCellDiameter θ u ≤ r →
          ∃ T : Finset (Vertex k), T.card ≤ N ∧
            (∀ b : Vertex k, (gridCellInCarpet b ∩ ballIn[θ] x r).Nonempty → b ∈ T) ∧
            (∀ b ∈ T, carpetCellDiameter θ b ≤ C*r) := by
  classical
  have hη₀ : η 0 = 0 := by
    obtain ⟨w, hw⟩ := η.surjective 0
    exact le_antisymm ((hη.monotone (show 0 ≤ w from zero_le)).trans_eq hw) zero_le
  obtain ⟨t, ht⟩ := η.surjective ⟨a/8, by positivity⟩
  have ht₀ : 0 < (t : ℝ) := by
    have hh : t ≠ 0 := by
      intro he
      rw [he, hη₀] at ht
      have h := congrArg NNReal.toReal ht
      change (0 : ℝ) = a/8 at h
      linarith
    exact_mod_cast (pos_iff_ne_zero.mpr hh)
  have ht₁ : (η t : ℝ) = a/8 := congrArg NNReal.toReal ht
  let B := 2/(t : ℝ)
  let L : ℕ := ⌈B⌉₊ + 1
  let s : ℝ≥0 := ⟨8*((L : ℝ)+1), by positivity⟩
  let C := 1+2*(η s : ℝ)
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one
    (mul_nonneg zero_le_two (η s).coe_nonneg)
  refine ⟨C,hC,(2*L+1)^2,by positivity,fun θ hθ k u x r hr hx hlo hhi ↦ ?_⟩
  let D := carpetCellDiameter θ u
  let l := ((3:ℝ)^k)⁻¹
  have hl : 0 < l := by dsimp [l]; positivity
  have hD : 0 < D := (mul_pos ha hr).trans_le hlo
  have hQ := hθ.quasisymmetric hη
  have hdistle {v : Vertex k} {y z : Carpet} (hy : y ∈ gridCellInCarpet v)
      (hz : z ∈ gridCellInCarpet v) : distIn[θ] y z ≤ carpetCellDiameter θ v :=
    @Metric.dist_le_diam_of_mem Carpet _ y z pMetric[θ]
      (@IsCompact.isBounded Carpet pMetric[θ] _ (hQ.isCompact (isCompact_gridCellInCarpet v)))
      hy hz
  have hfar : ∃ z ∈ gridCellInCarpet u, D/4 < distIn[θ] x z := by
    by_contra! h
    have hh := @Metric.diam_le_of_forall_dist_le Carpet (gridCellInCarpet u) pMetric[θ]
      (D/2) (by positivity) (fun y hy z hz ↦ by
        have htri := @dist_triangle Carpet pMetric[θ] y x z
        rw [@dist_comm Carpet pMetric[θ] y x] at htri
        linarith only [htri,h y hy,h z hz])
    change D ≤ D/2 at hh
    linarith only [hh,hD]
  obtain ⟨z,hz,hzfar⟩ := hfar
  have hnear (y : Carpet) (hy : y ∈ ballIn[θ] x r) : dist x y ≤ B*l := by
    by_contra! h
    have hB : 0 < B := div_pos zero_lt_two ht₀
    have hxy : x ≠ y := by
      intro he
      rw [he,dist_self] at h
      exact (mul_pos hB hl).not_gt h
    have hdist : dist x z ≤ 2*l := dist_le_two_mul_gridSide_of_mem_cells hx hz
    have he : (t : ℝ)*(B*l) = 2*l := by dsimp [B]; field_simp [ht₀.ne']
    have hv := hθ.dist_le_mul hη x z y t hxy
      (hdist.trans (he ▸ mul_le_mul_of_nonneg_left h.le ht₀.le))
    have hy' : distIn[θ] x y < r :=
      (@dist_comm Carpet pMetric[θ] x y).trans_lt hy
    rw [ht₁] at hv
    have hh := mul_le_mul_of_nonneg_left hy'.le (by positivity : 0 ≤ a/8)
    linarith only [hv, hh, hzfar, hlo, mul_pos ha hr]
  let T := gridCellsWithin u L
  refine ⟨T,card_gridCellsWithin_le u L,?_ ,?_⟩
  · intro b ⟨y,hy,hy'⟩
    apply mem_gridCellsWithin.mpr
    intro j
    have hxy : |x.val j-y.val j| ≤ B*l := (PiLp.dist_apply_le x.val y.val j).trans (hnear _ hy')
    have h : (3:ℝ)^k * (B*l) = B := by dsimp [l]; field_simp
    have hdist := mul_le_mul_of_nonneg_left hxy (show (0:ℝ) ≤ 3^k by positivity)
    rw [h, ← abs_of_nonneg (show (0:ℝ) ≤ 3^k by positivity), ← abs_mul, mul_sub] at hdist
    have hB : B ≤ (L : ℝ)-1 := by
      change B ≤ ((⌈B⌉₊+1 : ℕ) : ℝ)-1
      push_cast
      linarith [Nat.le_ceil B]
    have hux := mem_gridSquare_iff.mp (gridCell_subset_gridSquare u hx) j
    have hby := mem_gridSquare_iff.mp (gridCell_subset_gridSquare b hy) j
    have hcoord : (gridIndex u j : ℝ) ≤ gridIndex b j + L ∧
        (gridIndex b j : ℝ) ≤ gridIndex u j + L :=
      ⟨by linarith only [(abs_le.mp hdist).2, hB, hux.1, hby.2],
        by linarith only [(abs_le.mp hdist).1, hB, hux.2, hby.1]⟩
    exact_mod_cast hcoord
  · intro b hb
    obtain ⟨y,z,hy,hz,hsep,_⟩ := euclidean_cell_interior_ball u
    have hFar : ∃ z ∈ gridCellInCarpet u, l/4 ≤ dist x z := by
      by_cases h : l/4 ≤ dist x y
      · exact ⟨y,hy,h⟩
      · refine ⟨z,hz,?_⟩
        have htri := dist_triangle y x z
        rw [dist_comm y x] at htri
        have hs' : l/2 ≤ dist y z := hsep
        linarith only [htri,hs',lt_of_not_ge h]
    obtain ⟨y,hy,hyfar⟩ := hFar
    have hxy : x ≠ y := by
      intro he
      rw [he,dist_self] at hyfar
      exact (by positivity : 0 < l/4).not_ge hyfar
    have hcmp (z : Carpet) (hz : z ∈ gridCellInCarpet b) :
        distIn[θ] x z ≤ (η s : ℝ)*r := by
      have hb' (j : Fin 2) : |x.val j-z.val j| ≤ ((L:ℝ)+1)*l := by
        have hux := mem_gridSquare_iff.mp (gridCell_subset_gridSquare u hx) j
        have hbz := mem_gridSquare_iff.mp (gridCell_subset_gridSquare b hz) j
        have hidx := mem_gridCellsWithin.mp hb j
        have h₁ : (gridIndex u j : ℝ) ≤ gridIndex b j + L := by exact_mod_cast hidx.1
        have h₂ : (gridIndex b j : ℝ) ≤ gridIndex u j + L := by exact_mod_cast hidx.2
        apply (mul_le_mul_iff_right₀ (show (0:ℝ) < 3^k by positivity)).mp
        have he : (3:ℝ)^k*(((L:ℝ)+1)*l) = (L:ℝ)+1 := by dsimp [l]; field_simp
        rw [he, ← abs_of_nonneg (show (0:ℝ) ≤ 3^k by positivity), ← abs_mul, mul_sub]
        exact abs_le.mpr ⟨by linarith only [hux.1,hbz.2,h₂],by linarith only [hux.2,hbz.1,h₁]⟩
      have hd : dist x z ≤ (s : ℝ)*dist x y := by
        have hdz : dist x z ≤ 2*(((L:ℝ)+1)*l) :=
          plane_dist_le_two_mul_of_coord_bounds (by positivity) hb'
        change _ ≤ (8*((L:ℝ)+1))*dist x y
        exact hdz.trans (by
          have h := mul_le_mul_of_nonneg_left hyfar (by positivity : (0:ℝ) ≤ 8*((L:ℝ)+1))
          nlinarith only [h, mul_nonneg (by positivity : (0:ℝ) ≤ (L:ℝ)+1) hl.le])
      exact (hθ.dist_le_mul hη x z y s hxy hd).trans
        (mul_le_mul_of_nonneg_left ((hdistle hx hy).trans hhi) (η s).coe_nonneg)
    apply @Metric.diam_le_of_forall_dist_le Carpet _ pMetric[θ] _ (mul_pos hC hr).le
    intro y hy z hz
    have htri := @dist_triangle Carpet pMetric[θ] y x z
    rw [@dist_comm Carpet pMetric[θ] y x] at htri
    dsimp only [C]
    nlinarith only [htri,hcmp y hy,hcmp z hz,hr]

end AttainmentCarpet
