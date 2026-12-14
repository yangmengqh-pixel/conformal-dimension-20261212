module

public import AttainmentCarpet.AnnulusLatticeCore
public import AttainmentCarpet.LatticeSeparation
public import AttainmentCarpet.TerminalPathVariation
public import AttainmentCarpet.ClosedBufferedVoltage

/-!
# Buffered voltage when the ring ends against a hole

A closed lattice walk obtained from a terminal path meets the minimizing
voltage cuts. The added vertices lie in missing blocks, so both hits
occur on the real path. The path decomposition pays for their voltage
difference.
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet

private theorem annulus_width_le {k m x : ℕ} (hx₀ : 0 < x) (hx : x < 3 ^ k) :
    3 ^ m * (9 * (x - 1) + 18) ≤ 3 ^ ((k + 2) + m) := by
  rw [pow_add, pow_add 3 k 2, mul_comm _ (3 ^ m)]
  apply Nat.mul_le_mul_left
  norm_num only [Nat.reducePow]
  omega

private theorem annulusRank_inAnnulusSquare {k m x y : ℕ} {start : Fin 4} {i : Fin 68}
    {a : Vertex ((k + 2) + m)}
    (ha : AnnulusRank (3 ^ m) (9 * x) (9 * y) start i (gridPosition a)) :
    InAnnulusSquare m x y a := by
  have hb := (latticeBlock_iff_bounds (grid_width_pos m) _ _).mp ha
  have hr := ha.bounds (grid_width_pos m)
  exact ⟨(Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans hb.1, hr.1,
    (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans hb.2.2.1, hr.2⟩

private theorem subcellWeight_nonneg_of_probability {k m : ℕ} (a : Vertex k) {μ : Vertex m → ℝ}
    (hμ : ∀ z, 0 ≤ μ z) (z : Vertex (k + m)) : 0 ≤ subcellWeight a μ z := by
  by_cases hz : z ∈ range (subcellVertex (m := m) a)
  · obtain ⟨w, rfl⟩ := hz
    rw [subcellWeight_at_subcellVertex]
    exact hμ w
  · rw [subcellWeight_of_not_mem_range a μ hz]

private theorem subcellWeight_ne_zero_has_port {k m : ℕ} (a : Vertex k)
    {μ : Vertex m → ℝ} {S : SquareSide} (hμ : IsPortProbability S.Contains μ)
    {z : Vertex (k + m)} (hz : subcellWeight a μ z ≠ 0) :
    ∃ b, S.Contains b ∧ subcellVertex a b = z := by
  have hr : z ∈ range (subcellVertex (m := m) a) := by
    by_contra hn
    exact hz (subcellWeight_of_not_mem_range a μ hn)
  obtain ⟨b, rfl⟩ := hr
  refine ⟨b, ?_, rfl⟩
  by_contra hn
  rw [subcellWeight_at_subcellVertex, hμ.support b hn] at hz
  exact hz rfl

private theorem offsetNeighbors_of_sideEdge {n : ℕ} {a b : Vertex n} (h : IsSideEdge a b) :
    OffsetNeighbors (gridPosition a) (gridPosition b) := by
  rcases h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨h₁, congrArg Fin.val h₂⟩
  · exact Or.inr (Or.inl ⟨h₁, congrArg Fin.val h₂⟩)

theorem voltage_sub_le_partialAnnulus_energy {k m x y : ℕ} (hm : 0 < m)
    (hx₀ : 0 < x) (hx : x < 3 ^ k) (hy₀ : 0 < y) (hy : y < 3 ^ k)
    (start : Fin 4) (two : Bool)
    (hchunk : ∀ i : Fin 68,
      IsRetained (quadrantGrid x y hx₀ hx hy₀ hy (annulusQuadrant (annulusShift start i))) ↔
        i.val < partialAnnulusLength two)
    {p : ℝ} (hp : 1 < p) {h : Vertex ((k + 2) + m) → ℝ}
    (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    (hmin : ∀ g : Vertex ((k + 2) + m) → ℝ, HasElectrodeValues g →
      voltageEnergy p h ≤ voltageEnergy p g)
    {u v : Vertex ((k + 2) + m)}
    (hu : AnnulusCore m (x - 1) (y - 1) (gridIndex u 0) (gridIndex u 1))
    (hv : AnnulusCore m (x - 1) (y - 1) (gridIndex v 0) (gridIndex v 1)) :
    let q := p / (p - 1)
    let C := (2 : ℝ) ^ (q - 1) * oppositeColumnCapacity m p ^ (1 - q)
    h v - h u ≤ edgeEnergyOn p h (annulusSquareEdges k m (x - 1) (y - 1)) ^ (1 / p) *
      (68 * (C + 1)) ^ (1 / q) := by
  classical
  let n := (k + 2) + m
  let len := partialAnnulusLength two
  let first : Fin len := ⟨0, zero_lt_one.trans (partialAnnulusLength_bounds two).1⟩
  let last : Fin len := ⟨len - 1,
    Nat.sub_lt (zero_lt_one.trans (partialAnnulusLength_bounds two).1) Nat.one_pos⟩
  let retained (i : Fin 68) (hi : i.val < len) := (hchunk i).mpr hi
  let A := partialAnnulusBlock hx₀ hx hy₀ hy start two retained
  let q := p / (p - 1)
  let C := (2 : ℝ) ^ (q - 1) * oppositeColumnCapacity m p ^ (1 - q)
  let s := annulusSquareEdges k m (x - 1) (y - 1)
  change h v - h u ≤ edgeEnergyOn p h s ^ (1 / p) * (68 * (C + 1)) ^ (1 / q)
  obtain ⟨μ, ν, J, hμ, hν, hcharge, hcost, hsupp⟩ :=
    exists_partialAnnulus_chainCurrent hm hx₀ hx hy₀ hy start two retained hp
  have hpos : 0 < oppositeColumnCapacity m p := oppositeColumnCapacity_pos hm (zero_lt_one.trans hp).le
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg (by norm_num) _) (Real.rpow_nonneg hpos.le _)
  have hlen : (len : ℝ) ≤ 68 := by exact_mod_cast (partialAnnulusLength_bounds two).2.le
  have hlen' : ((len - 1 : ℕ) : ℝ) ≤ 68 :=
    (Nat.cast_le.mpr (Nat.sub_le len 1)).trans hlen
  have hcost' : (∑ e ∈ edges n, |J e| ^ q) ≤ 68 * (C + 1) := by
    calc
      _ ≤ (len : ℝ) * C + ((len - 1 : ℕ) : ℝ) := hcost
      _ ≤ 68 * C + 68 := add_le_add (mul_le_mul_of_nonneg_right hlen hC) hlen'
      _ = _ := by ring
  have hrank {z : Vertex n} {i : Fin len} (hz : z ∈ range (subcellVertex (m := m) (A i))) :
      AnnulusRank (3 ^ m) (9 * (x - 1)) (9 * (y - 1)) start
        ⟨i.val, i.isLt.trans (partialAnnulusLength_bounds two).2⟩ (gridPosition z) :=
    lifted_retainedAnnulusBlock_latticeBlock hx₀ hx hy₀ hy _ _ hz
  have hsupport (e : Vertex n × Vertex n) (he : e ∈ edges n \ s) : J e = 0 := by
    by_contra hn
    obtain ⟨i, _, hi, _⟩ := hsupp e hn
    exact (Finset.mem_sdiff.mp he).2 (Finset.mem_filter.mpr
      ⟨(Finset.mem_sdiff.mp he).1, Or.inl (annulusRank_inAnnulusSquare (hrank hi))⟩)
  have hq : 0 < q := div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)
  have hs : s ⊆ edges n := Finset.filter_subset _ _
  have hqcost : (∑ e ∈ s, |J e| ^ q) ≤ 68 * (C + 1) :=
    (Finset.sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)).trans hcost'
  have hE : 0 ≤ edgeEnergyOn p h s := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hfinal : 0 ≤ edgeEnergyOn p h s ^ (1 / p) * (68 * (C + 1)) ^ (1 / q) :=
    mul_nonneg (Real.rpow_nonneg hE _) (Real.rpow_nonneg (by positivity) _)
  by_cases huv : h u < h v
  · have hvar : h v - h u ≤ ∑ e ∈ edges n, |h e.2 - h e.1| * |J e| := by
      apply voltage_sub_le_terminalCurrentVariation hcharge
        (subcellWeight_nonneg_of_probability (A first) hμ.nonneg)
        (subcellWeight_nonneg_of_probability (A last) hν.nonneg)
        ((sum_subcellWeight _ _).trans hμ.total) ((sum_subcellWeight _ _).trans hν.total) h
      intro D P hPs hPt hPJ
      obtain ⟨a, ha, hea⟩ := subcellWeight_ne_zero_has_port (A first) hμ hPs
      obtain ⟨b, hb, heb⟩ := subcellWeight_ne_zero_has_port (A last) hν hPt
      have hex (i : ℕ) (hi : i ≤ P.length) : ∃ j : Fin len,
          P.vertex i ∈ range (subcellVertex (m := m) (A j)) := by
        rcases lt_or_eq_of_le hi with hlt | rfl
        · let t : Fin P.length := ⟨i, hlt⟩
          obtain ⟨j, l, hj, hl⟩ := hsupp (P.edge t) (hPJ t)
          rcases P.orientation t with ⟨h, _⟩ | ⟨h, _⟩
          · exact ⟨j, h ▸ hj⟩
          · exact ⟨l, h ▸ hl⟩
        · exact ⟨last, b, heb⟩
      let I (i : ℕ) : Fin len := if hi : i ≤ P.length then (hex i hi).choose else first
      let R (i : ℕ) : Fin 68 := ⟨(I i).val, (I i).isLt.trans (partialAnnulusLength_bounds two).2⟩
      have hR (i : ℕ) (hi : i ≤ P.length) :
          AnnulusRank (3 ^ m) (9 * (x - 1)) (9 * (y - 1)) start (R i) (gridPosition (P.vertex i)) ∧
            (R i).val < len := by
        refine ⟨hrank (i := I i) ?_, (I i).isLt⟩
        simpa only [I, dite_eq_left hi] using (hex i hi).choose_spec
      have hstep (i : ℕ) (hi : i < P.length) :
          OffsetNeighbors (gridPosition (P.vertex i)) (gridPosition (P.vertex (i + 1))) := by
        let j : Fin P.length := ⟨i, hi⟩
        have hE := offsetNeighbors_of_sideEdge (Finset.mem_filter.mp (P.edge_mem j)).2
        rcases P.orientation j with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · exact h₁ ▸ h₂ ▸ hE
        · exact h₁ ▸ h₂ ▸ hE.symm
      have hfirst : gridPosition (P.vertex 0) =
          latticeBlockVertex (annulusBlockPosition (9 * (x - 1)) (9 * (y - 1)) (annulusShift start 0)) a := by
        rw [← hea]
        exact gridPosition_lifted_retainedAnnulusBlock hx₀ hx hy₀ hy _ _ a
      have hlast : gridPosition (P.vertex P.length) = latticeBlockVertex
          (annulusBlockPosition (9 * (x - 1)) (9 * (y - 1)) (partialAnnulusIndex start two last)) b := by
        rw [← heb]
        exact gridPosition_lifted_retainedAnnulusBlock hx₀ hx hy₀ hy _ _ b
      obtain ⟨L, hflux, hL, hsplit⟩ := exists_enclosingLoop_of_annulus_path
        (width := 3 ^ n) (height := 3 ^ n) (annulus_width_le hx₀ hx) (annulus_width_le hy₀ hy)
        start two ha hb (gridPosition ∘ P.vertex) R hfirst hlast hR hstep
      obtain ⟨S, hrows, hcols, hdx, hdy⟩ := L.exists_stream
      have hcx : 3 ^ m * (9 * (x - 1) + 9) ≤ 3 ^ n :=
        (Nat.mul_le_mul_left _ (by omega : 9 * (x - 1) + 9 ≤ 9 * (x - 1) + 18)).trans
          (annulus_width_le hx₀ hx)
      have hcy : 3 ^ m * (9 * (y - 1) + 9) ≤ 3 ^ n :=
        (Nat.mul_le_mul_left _ (by omega : 9 * (y - 1) + 9 ≤ 9 * (y - 1) + 18)).trans
          (annulus_width_le hy₀ hy)
      have hS : S (3 ^ m * (9 * (x - 1) + 9)) (3 ^ m * (9 * (y - 1) + 9)) = 1 :=
        (L.stream_eq_rayFlux (fun i hi ↦ (hrows i hi).1) hdy _ hcx _ hcy).trans hflux
      have hz (z : Vertex n) (hz : AnnulusCore m (x - 1) (y - 1) (gridIndex z 0) (gridIndex z 1)) :
          S z.val.1.val z.val.2.val ≠ 0 := by
        change S (gridIndex z 0) (gridIndex z 1) ≠ 0
        rw [L.stream_eq_center_on_annulus_core start (annulus_width_le hx₀ hx) (annulus_width_le hy₀ hy)
          hL hdx hdy hz, hS]
        exact one_ne_zero
      have hits (z : Vertex n) (hz : ∃ i ≤ L.length, L.vertex i = gridPosition z) :
          ∃ j ≤ P.length, P.vertex j = z := by
        obtain ⟨i, hi, he⟩ := hz
        rcases hsplit i hi with ⟨j, hj, hd⟩ | ⟨j, hj, hd⟩
        · exact ⟨j, hj, gridPosition_injective n (hd.symm.trans he)⟩
        · have hn := not_annulusRank_of_missingQuadrant hx₀ hx hy₀ hy
            (fun h ↦ (not_lt_of_ge hj) ((hchunk j).mp h)) z
          exact (hn (he ▸ hd)).elim
      obtain ⟨c, d, hc, hd, hc', hd'⟩ := L.hits_voltage_levels_of_nonzero_stream hp hh hrange hmin
        hdx hdy (fun j hj ↦ (hcols j hj).1) (fun j hj ↦ (hcols j hj).2) huv (hz u hu) (hz v hv)
      obtain ⟨i, hi, rfl⟩ := hits c hc'
      obtain ⟨j, hj, rfl⟩ := hits d hd'
      exact ⟨i, j, hi, hj, hc, hd⟩
    exact (hvar.trans (currentVariation_le_localEnergy hp h J hs hsupport)).trans
      (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
          hqcost (one_div_nonneg.mpr hq.le)) (Real.rpow_nonneg hE _))
  · exact (sub_nonpos.mpr (le_of_not_gt huv)).trans hfinal

end AttainmentCarpet
