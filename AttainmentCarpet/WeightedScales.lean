module

public import AttainmentCarpet.BlockDistances

/-!
# Comparing weighted distances with address weights

At the Euclidean separation scale, the bump of a child of the cell
through the first point separates the pair. At the previous depth the
two points are in overlapping cells; their diameter bounds give the
reverse estimate.
-/

public section

open Set

namespace AttainmentCarpet

theorem exists_blockChild_contains {n k : ℕ} (a : BlockVertex n k)
    {x : Carpet} (hx : x ∈ gridCellInCarpet a) :
    ∃ b : Vertex n, x ∈ gridCellInCarpet (blockChildEquiv n k (a,b)) := by
  obtain ⟨b,hb⟩ := exists_blockDescendant_contains a hx 1
  let d : Vertex n := vertexDepthEquiv (Nat.one_mul n) b
  have he : blockChildEquiv n k (a,d) = blockConcatEquiv n k 1 (a,b) := by
    apply Subtype.ext
    apply Prod.ext
    · apply Fin.ext
      change gridIndex (blockChildEquiv n k (a,d)) 0 = gridIndex (blockConcatEquiv n k 1 (a,b)) 0
      simp only [gridIndex_blockChildEquiv,gridIndex_blockConcatEquiv,Nat.one_mul,d,gridIndex_vertexDepthEquiv]
    · apply Fin.ext
      change gridIndex (blockChildEquiv n k (a,d)) 1 = gridIndex (blockConcatEquiv n k 1 (a,b)) 1
      simp only [gridIndex_blockChildEquiv,gridIndex_blockConcatEquiv,Nat.one_mul,d,gridIndex_vertexDepthEquiv]
  exact ⟨d,he ▸ hb⟩

/-- A nested block address through the indicated point. -/
structure BlockPointAddress (n : ℕ) (x : Carpet) where
  cell : ∀ k : ℕ, BlockVertex n k
  contains : ∀ k, x ∈ gridCellInCarpet (cell k)
  child : ∀ k, ∃ d : Vertex n, blockChildEquiv n k (cell k,d) = cell (k+1)

theorem nonempty_blockPointAddress (n : ℕ) (x : Carpet) : Nonempty (BlockPointAddress n x) := by
  classical
  let A (k : ℕ) := {a : BlockVertex n k // x ∈ gridCellInCarpet a}
  let letter (k : ℕ) (a : A k) : Vertex n := (exists_blockChild_contains a.val a.property).choose
  let next (k : ℕ) (a : A k) : A (k+1) :=
    ⟨blockChildEquiv n k (a.val,letter k a),(exists_blockChild_contains a.val a.property).choose_spec⟩
  let start : A 0 := ⟨sampleCell (0*n) x,mem_sampleCell _ x⟩
  let u : ∀ k, A k := Nat.rec start next
  exact ⟨⟨fun k ↦ (u k).val,fun k ↦ (u k).property,fun k ↦ ⟨letter k (u k),rfl⟩⟩⟩

theorem blockPointAddress_weight_bounds {n : ℕ} {r : Vertex n → ℝ} {a b : ℝ} (ha : 0 < a)
    (hr : ∀ i, a ≤ r i ∧ r i ≤ b) {x : Carpet} (A : BlockPointAddress n x) (j l : ℕ) :
    blockWeight r j (A.cell j) * a ^ l ≤ blockWeight r (j+l) (A.cell (j+l)) ∧
      blockWeight r (j+l) (A.cell (j+l)) ≤ blockWeight r j (A.cell j) * b ^ l := by
  induction l with
  | zero =>
    change blockWeight r j (A.cell j) * a ^ 0 ≤ blockWeight r j (A.cell j) ∧
      blockWeight r j (A.cell j) ≤ blockWeight r j (A.cell j) * b ^ 0
    simp
  | succ l ih =>
    obtain ⟨d,hd⟩ := A.child (j+l)
    change _ ≤ blockWeight r ((j+l)+1) (A.cell ((j+l)+1)) ∧
      blockWeight r ((j+l)+1) (A.cell ((j+l)+1)) ≤ _
    rw [← hd,blockWeight_child,pow_succ,pow_succ,← mul_assoc,← mul_assoc]
    have h₀ (k : ℕ) : 0 ≤ blockWeight r k (A.cell k) :=
      (pow_nonneg ha.le _).trans (blockWeight_bounds ha hr k (A.cell k)).1
    exact ⟨mul_le_mul ih.1 (hr d).1 ha.le (h₀ _),mul_le_mul ih.2 (hr d).2 (ha.le.trans (hr d).1)
      (mul_nonneg (h₀ _) (pow_nonneg (ha.le.trans ((hr d).1.trans (hr d).2)) _))⟩

theorem weightedDistance_ge_of_scale {n : ℕ} (hn : 0 < n) {r : Vertex n → ℝ}
    (F : BlockBumpSystem r) (hr : ∀ i, 0 < r i ∧ r i < 1)
    {a : ℝ} (ha : ∀ i, a ≤ r i) {k : ℕ} {u : BlockVertex n k} {x y : Carpet}
    (hx : x ∈ gridCellInCarpet u) (hxy : blockSide n k ≤ gridSupDistance x y) :
    a * blockWeight r k u ≤ weightedDistance F x y := by
  obtain ⟨d,hd⟩ := exists_blockChild_contains u hx
  let w := blockChildEquiv n k (u,d)
  let v : BlockVertex n (k+1) := sampleCell ((k+1)*n) y
  have hv : y ∈ gridCellInCarpet v := mem_sampleCell _ y
  have hbase : 2 < blockBase n := by
    have h := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 3) (Nat.succ_le_of_lt hn)
    exact (by norm_num : (2 : ℝ) < 3).trans_le (by simpa only [blockBase,pow_one] using h)
  have hD : Disjoint (gridCellInCarpet w) (gridCellInCarpet v) := by
    by_contra hD
    obtain ⟨z,hzw,hzv⟩ := Set.not_disjoint_iff_nonempty_inter.mp hD
    have hdist := (gridSupDistance_triangle x z y).trans
      (add_le_add (gridSupDistance_le_blockSide_of_mem_cell hd hzw)
        (gridSupDistance_le_blockSide_of_mem_cell hzv hv))
    have hlt : blockSide n (k+1) + blockSide n (k+1) < blockSide n k := by
      rw [← blockBase_mul_blockSide_succ n k,← two_mul]
      exact mul_lt_mul_of_pos_right hbase (blockSide_pos _ _)
    exact hxy.not_gt (hdist.trans_lt hlt)
  have hterm : weightedBumpTerm F x y ⟨k+1,w⟩ = blockWeight r k u * r d := by
    change blockWeight r (k+1) w * |F.value (k+1) w x - F.value (k+1) w y| = _
    rw [F.one (k+1) w x hd,F.zero (k+1) w v hD y hv,sub_zero,abs_one,mul_one]
    exact blockWeight_child r u d
  calc
    _ ≤ blockWeight r k u * r d := by
      rw [mul_comm a]
      exact mul_le_mul_of_nonneg_left (ha d) (blockWeight_pos_le_one hr _ _).1.le
    _ = _ := hterm.symm
    _ ≤ _ := weightedBumpTerm_le_weightedDistance F hr x y ⟨k+1,w⟩

theorem weightedDistance_le_of_scale {n : ℕ} {r : Vertex n → ℝ}
    (F : BlockBumpSystem r) (hr : ∀ i, 0 < r i ∧ r i < 1)
    {a M : ℝ} (ha : 0 < a) (har : ∀ i, a ≤ r i) (hM : 0 ≤ M)
    (hclose : ∀ j (a b : BlockVertex n j), (gridCellInCarpet a ∩ gridCellInCarpet b).Nonempty →
      blockWeight r j a ≤ M * blockWeight r j b)
    {x y : Carpet} (A : BlockPointAddress n x) (k : ℕ)
    (hxy : gridSupDistance x y < blockBase n * blockSide n k) :
    weightedDistance F x y ≤ max 1 (M*(1+M)/a) * blockWeight r k (A.cell k) := by
  cases k with
  | zero =>
    change weightedDistance F x y ≤ max 1 (M*(1+M)/a) * 1
    rw [mul_one]
    exact (weightedDistance_le_one F hr x y).trans (le_max_left _ _)
  | succ k =>
    rw [blockBase_mul_blockSide_succ] at hxy
    let u := A.cell k
    let v : BlockVertex n k := sampleCell (k*n) y
    have hu : x ∈ gridCellInCarpet u := A.contains k
    have hv : y ∈ gridCellInCarpet v := mem_sampleCell _ y
    obtain ⟨z,hzu,hzv⟩ := gridCell_overlap_of_gridSupDistance_lt hu hv hxy
    have hxz := weightedDistance_le_of_mem_cell F hr hM hclose u hu hzu
    have hzy := weightedDistance_le_of_mem_cell F hr hM hclose v hzv hv
    have hR := hclose k v u ⟨z,hzv,hzu⟩
    have hR₀ : 0 ≤ blockWeight r k u := (blockWeight_pos_le_one hr _ _).1.le
    have hR₁ : 0 ≤ blockWeight r (k+1) (A.cell (k+1)) := (blockWeight_pos_le_one hr _ _).1.le
    obtain ⟨d,hd⟩ := A.child k
    have hparent : blockWeight r k u ≤ blockWeight r (k+1) (A.cell (k+1)) / a := by
      apply (le_div_iff₀ ha).mpr
      rw [← hd,blockWeight_child]
      exact mul_le_mul_of_nonneg_left (har d) hR₀
    calc
      _ ≤ weightedDistance F x z + weightedDistance F z y := weightedDistance_triangle F hr x z y
      _ ≤ M * blockWeight r k u + M * (M * blockWeight r k u) :=
        add_le_add hxz (hzy.trans (mul_le_mul_of_nonneg_left hR hM))
      _ = M*(1+M) * blockWeight r k u := by ring
      _ ≤ M*(1+M) * (blockWeight r (k+1) (A.cell (k+1)) / a) :=
        mul_le_mul_of_nonneg_left hparent (by positivity)
      _ = (M*(1+M)/a) * blockWeight r (k+1) (A.cell (k+1)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) hR₁

/-- The metric determined by the weighted bump system. -/
@[expose, instance_reducible] noncomputable def weightedCarpetMetric {n : ℕ} (hn : 0 < n)
    {r : Vertex n → ℝ} (F : BlockBumpSystem r) (hr : ∀ i, 0 < r i ∧ r i < 1) : MetricSpace Carpet where
  dist := weightedDistance F
  dist_self := weightedDistance_self F
  dist_comm := weightedDistance_comm F
  dist_triangle := weightedDistance_triangle F hr
  eq_of_dist_eq_zero := by
    intro x y he
    by_contra hxy
    obtain ⟨a,b,ha,_,_,hab⟩ := exists_cellWeight_bounds r hr
    obtain ⟨k,hk,_⟩ := exists_block_scale hn (gridSupDistance_pos hxy) (gridSupDistance_le_one x y)
    let u : BlockVertex n k := sampleCell (k*n) x
    have hl := weightedDistance_ge_of_scale hn F hr (fun i ↦ (hab i).1) (mem_sampleCell (k*n) x) hk
    have hp : 0 < a * blockWeight r k u := mul_pos ha (blockWeight_pos_le_one hr k u).1
    exact hp.not_ge (hl.trans_eq he)

end AttainmentCarpet
