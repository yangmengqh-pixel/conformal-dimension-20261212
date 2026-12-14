module

public import AttainmentCarpet.HoleBoundarySamples

/-!
# Physical size of fine hole rings

Every deleted block is an iterated refinement of one center deletion.
Each retained fine cell in its ring meets the physical perimeter.
-/

public section

open Set

namespace AttainmentCarpet

theorem MissingBlock.refineTo_succ {n d : ℕ} (B : MissingBlock n) (h : n ≤ d) :
    B.refineTo (h.trans (Nat.le_succ d)) = (B.refineTo h).inherited :=
  Nat.leRecOn_succ h B

theorem MissingBlock.exists_birth {n : ℕ} (B : MissingBlock n) (hB : B.Valid) :
    ∃ (d : ℕ) (a : Vertex d) (h : d+1 ≤ n), B = (MissingBlock.center a.val).refineTo h := by
  induction B with
  | center p =>
    exact ⟨_,⟨p,hB⟩,le_rfl,(Nat.leRecOn_self _).symm⟩
  | inherited B ih =>
    obtain ⟨d,a,h,hEq⟩ := ih hB
    exact ⟨d,a,h.trans (Nat.le_succ _),
      (congrArg MissingBlock.inherited hEq).trans ((MissingBlock.center a.val).refineTo_succ h).symm⟩

theorem MissingBlock.width_refineTo {n d : ℕ} (B : MissingBlock n) (h : n ≤ d) :
    ((B.refineTo h).bounds.width : ℝ) / (3 : ℝ)^d = (B.bounds.width : ℝ) / (3 : ℝ)^n := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [B.refineTo_add,B.refine_bounds,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
  have hl : (3 : ℝ)^l ≠ 0 := by positivity
  have hn : (3 : ℝ)^n ≠ 0 := by positivity
  field_simp [hl,hn]

theorem MissingBlock.isClosed_perimeter {n : ℕ} (B : MissingBlock n) : IsClosed B.perimeter := by
  let X (z : Carpet) := (3 : ℝ)^n * z.val 0
  let Y (z : Carpet) := (3 : ℝ)^n * z.val 1
  have hX : Continuous X := continuous_const.mul ((PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal)
  have hY : Continuous Y := continuous_const.mul ((PiLp.continuous_apply 2 _ 1).comp continuous_subtypeVal)
  exact (isClosed_le continuous_const hX).inter ((isClosed_le hX continuous_const).inter
    ((isClosed_le continuous_const hY).inter ((isClosed_le hY continuous_const).inter
      ((isClosed_eq hX continuous_const).union ((isClosed_eq hX continuous_const).union
        ((isClosed_eq hY continuous_const).union (isClosed_eq hY continuous_const)))))))

theorem MissingBlock.exists_perimeter_point_in_ring_cell {n : ℕ} (B : MissingBlock n)
    {a : Vertex n} (ha : B.OuterRing a.val) : (B.perimeter ∩ gridCellInCarpet a).Nonempty := by
  let d := B.bounds
  let i := gridIndex a 0
  let j := gridIndex a 1
  change d.x-1 ≤ i ∧ i ≤ d.x+d.width ∧ d.y-1 ≤ j ∧ j ≤ d.y+d.width ∧
    (i = d.x-1 ∨ i = d.x+d.width ∨ j = d.y-1 ∨ j = d.y+d.width) at ha
  have ⟨_,hx,_,hy,_⟩ := B.bounds_strictly_inside
  change 0 < d.x at hx
  change 0 < d.y at hy
  let u := max d.x i
  let v := max d.y j
  have hu : i ≤ u ∧ u ≤ i+1 ∧ d.x ≤ u ∧ u ≤ d.x+d.width := by
    dsimp only [u]
    omega
  have hv : j ≤ v ∧ v ≤ j+1 ∧ d.y ≤ v ∧ v ≤ d.y+d.width := by
    dsimp only [v]
    omega
  let z : Plane := WithLp.toLp 2 ![(u : ℝ)/(3:ℝ)^n,(v : ℝ)/(3:ℝ)^n]
  have hz₀ : (3 : ℝ)^n * z 0 = u := mul_div_cancel₀ _ (by positivity)
  have hz₁ : (3 : ℝ)^n * z 1 = v := mul_div_cancel₀ _ (by positivity)
  have hzQ : z ∈ gridSquare a := mem_gridSquare_iff.mpr (fun k ↦ by
    fin_cases k
    · change (i : ℝ) ≤ (3 : ℝ)^n * z 0 ∧ (3 : ℝ)^n * z 0 ≤ (i : ℝ)+1
      rw [hz₀]
      exact_mod_cast (show i ≤ u ∧ u ≤ i+1 from ⟨hu.1,hu.2.1⟩)
    · change (j : ℝ) ≤ (3 : ℝ)^n * z 1 ∧ (3 : ℝ)^n * z 1 ≤ (j : ℝ)+1
      rw [hz₁]
      exact_mod_cast (show j ≤ v ∧ v ≤ j+1 from ⟨hv.1,hv.2.1⟩))
  have hside : (u = i+1 ∧ u = d.x) ∨ (u = i ∧ u = d.x+d.width) ∨
      (v = j+1 ∧ v = d.y) ∨ (v = j ∧ v = d.y+d.width) := by
    have h := ha.2.2.2.2
    dsimp only [u,v]
    omega
  have hzR : z ∈ gridPerimeter a := by
    refine mem_gridPerimeter_iff.mpr ⟨hzQ,?_⟩
    rcases hside with h | h | h | h
    · exact ⟨0,Or.inr (hz₀.trans (by exact_mod_cast h.1))⟩
    · exact ⟨0,Or.inl (hz₀.trans (by exact_mod_cast h.1))⟩
    · exact ⟨1,Or.inr (hz₁.trans (by exact_mod_cast h.1))⟩
    · exact ⟨1,Or.inl (hz₁.trans (by exact_mod_cast h.1))⟩
  have hzC := gridPerimeter_subset_gridCell a hzR
  have hzK : z ∈ carpet := by
    rw [gridCell_eq_carpet_inter_gridSquare] at hzC
    exact hzC.1
  refine ⟨⟨z,hzK⟩,?_,hzC⟩
  change (d.x : ℝ) ≤ (3:ℝ)^n*z 0 ∧ (3:ℝ)^n*z 0 ≤ (d.x : ℝ)+d.width ∧
    (d.y : ℝ) ≤ (3:ℝ)^n*z 1 ∧ (3:ℝ)^n*z 1 ≤ (d.y : ℝ)+d.width ∧ _
  rw [hz₀,hz₁]
  refine ⟨by exact_mod_cast hu.2.2.1,by exact_mod_cast hu.2.2.2,
    by exact_mod_cast hv.2.2.1,by exact_mod_cast hv.2.2.2,?_⟩
  rcases hside with h | h | h | h
  · exact Or.inl (by exact_mod_cast h.2)
  · exact Or.inr (Or.inl (by exact_mod_cast h.2))
  · exact Or.inr (Or.inr (Or.inl (by exact_mod_cast h.2)))
  · exact Or.inr (Or.inr (Or.inr (by exact_mod_cast h.2)))

end AttainmentCarpet
