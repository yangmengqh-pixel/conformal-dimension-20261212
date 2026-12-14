module

public import AttainmentCarpet.HoleBoundarySamples
public import AttainmentCarpet.HoleRingOrder

/-!
# A perimeter traversal and its ordered ring samples

The parameter traverses the bottom, right, top and left sides in
that order. Sampling at any refinement takes the corresponding
outward fine cell, respecting the ring order.
-/

public section

open Set

namespace AttainmentCarpet

private noncomputable def clampUnit (x : ℝ) : ℝ := max 0 (min 1 x)

private theorem clampUnit_of_nonpos {x : ℝ} (h : x ≤ 0) : clampUnit x = 0 :=
  max_eq_left ((min_le_right _ _).trans h)

private theorem clampUnit_of_unit {x : ℝ} (h₀ : 0 ≤ x) (h₁ : x ≤ 1) : clampUnit x = x := by
  rw [clampUnit,min_eq_right h₁,max_eq_right h₀]

private theorem clampUnit_of_one_le {x : ℝ} (h : 1 ≤ x) : clampUnit x = 1 := by
  rw [clampUnit,min_eq_left h,max_eq_right zero_le_one]

private theorem continuous_clampUnit : Continuous clampUnit :=
  continuous_const.max (continuous_const.min continuous_id)

private noncomputable def unitLoopX (t : ℝ) : ℝ := clampUnit t - clampUnit (t-2)
private noncomputable def unitLoopY (t : ℝ) : ℝ := clampUnit (t-1) - clampUnit (t-3)

private theorem unitLoop_bottom {t : ℝ} (ht : t ∈ Icc 0 1) :
    unitLoopX t = t ∧ unitLoopY t = 0 := by
  obtain ⟨hl,hh⟩ := ht
  simp only [unitLoopX,unitLoopY,clampUnit_of_unit hl hh,
    clampUnit_of_nonpos (show t-2 ≤ 0 by linarith only [hh]),
    clampUnit_of_nonpos (sub_nonpos.mpr hh),
    clampUnit_of_nonpos (show t-3 ≤ 0 by linarith only [hh]),sub_zero,and_self]

private theorem unitLoop_right {t : ℝ} (ht : t ∈ Icc 1 2) :
    unitLoopX t = 1 ∧ unitLoopY t = t-1 := by
  obtain ⟨hl,hh⟩ := ht
  simp only [unitLoopX,unitLoopY,clampUnit_of_one_le hl,
    clampUnit_of_nonpos (sub_nonpos.mpr hh),
    clampUnit_of_unit (sub_nonneg.mpr hl) (show t-1 ≤ 1 by linarith only [hh]),
    clampUnit_of_nonpos (show t-3 ≤ 0 by linarith only [hh]),sub_zero,and_self]

private theorem unitLoop_top {t : ℝ} (ht : t ∈ Icc 2 3) :
    unitLoopX t = 1-(t-2) ∧ unitLoopY t = 1 := by
  obtain ⟨hl,hh⟩ := ht
  simp only [unitLoopX,unitLoopY,clampUnit_of_one_le (show 1 ≤ t by linarith only [hl]),
    clampUnit_of_unit (sub_nonneg.mpr hl) (show t-2 ≤ 1 by linarith only [hh]),
    clampUnit_of_one_le (show 1 ≤ t-1 by linarith only [hl]),
    clampUnit_of_nonpos (sub_nonpos.mpr hh),sub_zero,and_self]

private theorem unitLoop_left {t : ℝ} (ht : t ∈ Icc 3 4) :
    unitLoopX t = 0 ∧ unitLoopY t = 1-(t-3) := by
  obtain ⟨hl,hh⟩ := ht
  simp only [unitLoopX,unitLoopY,clampUnit_of_one_le (show 1 ≤ t by linarith only [hl]),
    clampUnit_of_one_le (show 1 ≤ t-2 by linarith only [hl]),
    clampUnit_of_one_le (show 1 ≤ t-1 by linarith only [hl]),
    clampUnit_of_unit (sub_nonneg.mpr hl) (show t-3 ≤ 1 by linarith only [hh]),sub_self,and_self]

/-- Traverse the physical perimeter of the deleted square on the interval [0,4]. -/
noncomputable def MissingBlock.perimeterLoop {n : ℕ} (B : MissingBlock n) (t : ℝ) : Plane :=
  WithLp.toLp 2 ![((B.bounds.x : ℝ) + B.bounds.width * unitLoopX t) / (3 : ℝ)^n,
    ((B.bounds.y : ℝ) + B.bounds.width * unitLoopY t) / (3 : ℝ)^n]

theorem MissingBlock.continuous_perimeterLoop {n : ℕ} (B : MissingBlock n) :
    Continuous B.perimeterLoop := by
  have hx : Continuous unitLoopX :=
    continuous_clampUnit.sub (continuous_clampUnit.comp (continuous_id.sub continuous_const))
  have hy : Continuous unitLoopY :=
    (continuous_clampUnit.comp (continuous_id.sub continuous_const)).sub
      (continuous_clampUnit.comp (continuous_id.sub continuous_const))
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp
  apply continuous_pi
  intro j
  fin_cases j
  · exact (continuous_const.add (continuous_const.mul hx)).div_const _
  · exact (continuous_const.add (continuous_const.mul hy)).div_const _

private theorem perimeterLoop_scaled {n : ℕ} (B : MissingBlock n) (t : ℝ) :
    (3 : ℝ)^n * B.perimeterLoop t 0 = B.bounds.x + B.bounds.width * unitLoopX t ∧
    (3 : ℝ)^n * B.perimeterLoop t 1 = B.bounds.y + B.bounds.width * unitLoopY t :=
  ⟨mul_div_cancel₀ _ (show (3 : ℝ)^n ≠ 0 by positivity),
    mul_div_cancel₀ _ (show (3 : ℝ)^n ≠ 0 by positivity)⟩

theorem MissingBlock.refineTo_perimeterLoop {n d : ℕ} (B : MissingBlock n) (h : n ≤ d) :
    (B.refineTo h).perimeterLoop = B.perimeterLoop := by
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le h
  rw [B.refineTo_add]
  funext t
  apply PiLp.ext
  intro j
  have h₃ : ∀ q : ℕ, (3 : ℝ)^q ≠ 0 := fun _ ↦ by positivity
  have he (z w : ℕ) (u : ℝ) :
      ((3^l * z : ℕ) + (3^l * w : ℕ) * u) / (3 : ℝ)^(n+l) =
        ((z : ℝ) + w*u) / (3 : ℝ)^n := by
    rw [Nat.cast_mul,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,pow_add]
    field_simp [h₃ n,h₃ l]
  fin_cases j
  · change ((↑(B.refine l).bounds.x : ℝ) + (B.refine l).bounds.width * unitLoopX t) / (3 : ℝ)^(n+l) = _
    rw [B.refine_bounds]
    exact he _ _ _
  · change ((↑(B.refine l).bounds.y : ℝ) + (B.refine l).bounds.width * unitLoopY t) / (3 : ℝ)^(n+l) = _
    rw [B.refine_bounds]
    exact he _ _ _

private noncomputable def perimeterSide (t : ℝ) : ℕ := min ⌊t⌋₊ 3

private theorem perimeterSide_bounds {t : ℝ} (ht : t ∈ Icc 0 4) :
    perimeterSide t ≤ 3 ∧ (perimeterSide t : ℝ) ≤ t ∧ t ≤ (perimeterSide t : ℝ)+1 := by
  refine ⟨min_le_right _ _,?_,?_⟩
  · exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le ht.1)
  · rcases le_total ⌊t⌋₊ 3 with h | h
    · rw [perimeterSide,min_eq_left h]
      exact (Nat.lt_floor_add_one t).le
    · rw [perimeterSide,min_eq_right h]
      norm_num
      exact ht.2

private noncomputable def ringOffset (w : ℕ) (t : ℝ) : ℕ :=
  min ⌊(t - (perimeterSide t : ℝ)) * w⌋₊ (w-1)

private theorem ringOffset_bounds {w : ℕ} (hw : 0 < w) {t : ℝ} (ht : t ∈ Icc 0 4) :
    ringOffset w t < w ∧
      (ringOffset w t : ℝ) ≤ (t-(perimeterSide t : ℝ))*w ∧
      (t-(perimeterSide t : ℝ))*w ≤ (ringOffset w t : ℝ)+1 := by
  let u := (t-(perimeterSide t : ℝ))*w
  have hside := perimeterSide_bounds ht
  have hu₀ : 0 ≤ u := mul_nonneg (sub_nonneg.mpr hside.2.1) (Nat.cast_nonneg w)
  have hu₁ : u ≤ w := by
    change (t-(perimeterSide t : ℝ))*w ≤ w
    exact (mul_le_mul_of_nonneg_right (show t-(perimeterSide t : ℝ) ≤ 1 by linarith only [hside.2.2])
      (Nat.cast_nonneg _)).trans_eq (one_mul _)
  refine ⟨(min_le_right _ _).trans_lt (by omega),?_,?_⟩
  · exact (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hu₀)
  · change u ≤ ((min ⌊u⌋₊ (w-1) : ℕ) : ℝ)+1
    rcases le_total ⌊u⌋₊ (w-1) with hlo | hhi
    · rw [min_eq_left hlo]
      exact (Nat.lt_floor_add_one u).le
    · rw [min_eq_right hhi]
      exact hu₁.trans_eq (by exact_mod_cast (show w=w-1+1 by omega))

/-- The outward ring index at a perimeter parameter. -/
noncomputable def MissingBlock.perimeterRingIndex {n : ℕ} (B : MissingBlock n) (t : ℝ) : ℕ :=
  perimeterSide t * (B.bounds.width+1) + (ringOffset B.bounds.width t+1)

theorem MissingBlock.perimeterRingIndex_lt {n : ℕ} (B : MissingBlock n) {t : ℝ} (ht : t ∈ Icc 0 4) :
    B.perimeterRingIndex t < B.ringLength := by
  let w := B.bounds.width
  have hk := (perimeterSide_bounds ht).1
  have hi := (ringOffset_bounds B.bounds_strictly_inside.1 ht).1
  have hm := Nat.mul_le_mul_right (w+1) hk
  change perimeterSide t * (w+1)+(ringOffset w t+1) < 4*(w+1)
  change ringOffset w t < w at hi
  omega

theorem MissingBlock.monotoneOn_perimeterRingIndex {n : ℕ} (B : MissingBlock n) :
    MonotoneOn B.perimeterRingIndex (Icc 0 4) := by
  intro s hs t ht hst
  let w := B.bounds.width
  have hside : perimeterSide s ≤ perimeterSide t := min_le_min_right _ (Nat.floor_mono hst)
  rcases hside.eq_or_lt with he | hlt
  · change perimeterSide s * (w+1)+(ringOffset w s+1) ≤ perimeterSide t*(w+1)+(ringOffset w t+1)
    rw [he]
    have h : ringOffset w s ≤ ringOffset w t := by
      unfold ringOffset
      rw [he]
      exact min_le_min_right _ (Nat.floor_mono (mul_le_mul_of_nonneg_right
        (sub_le_sub_right hst _) (Nat.cast_nonneg _)))
    omega
  · have hs' := (ringOffset_bounds B.bounds_strictly_inside.1 hs).1
    change ringOffset w s < w at hs'
    have hm := Nat.mul_le_mul_right (w+1) (Nat.succ_le_of_lt hlt)
    change (perimeterSide s+1)*(w+1) ≤ _ at hm
    rw [Nat.add_mul,Nat.one_mul] at hm
    change perimeterSide s * (w+1)+(ringOffset w s+1) ≤ perimeterSide t*(w+1)+(ringOffset w t+1)
    omega

private theorem ringPosition_perimeterRingIndex {n : ℕ} (B : MissingBlock n) {t : ℝ} (ht : t ∈ Icc 0 4) :
    let d := B.bounds
    let i := ringOffset d.width t
    let z := B.ringPosition (B.perimeterRingIndex t)
    (perimeterSide t = 0 → z = (d.x+i,d.y-1)) ∧
    (perimeterSide t = 1 → z = (d.x+d.width,d.y+i)) ∧
    (perimeterSide t = 2 → z = (d.x+d.width-1-i,d.y+d.width)) ∧
    (perimeterSide t = 3 → z = (d.x-1,d.y+d.width-1-i)) := by
  have ⟨hw,hx,_,hy,_⟩ := B.bounds_strictly_inside
  have hi := (ringOffset_bounds hw ht).1
  dsimp only [MissingBlock.perimeterRingIndex,MissingBlock.ringPosition]
  refine ⟨?_,?_,?_,?_⟩ <;> intro he <;> rw [he] <;> split_ifs <;>
    simp only [Prod.mk.injEq,and_true,true_and] <;> omega

private theorem reflected_sample_bounds {a w i : ℕ} (hi : i < w) {u : ℝ}
    (hu : (i : ℝ) ≤ u ∧ u ≤ (i : ℝ)+1) :
    ((a+w-1-i : ℕ) : ℝ) ≤ (a : ℝ)+w-u ∧ (a : ℝ)+w-u ≤ ((a+w-1-i : ℕ) : ℝ)+1 := by
  have he : ((a+w-1-i : ℕ) : ℝ)+i+1 = (a : ℝ)+w := by
    exact_mod_cast (show a+w-1-i+i+1 = a+w by omega)
  constructor <;> linarith only [he,hu.1,hu.2]

private theorem mem_gridPerimeter_of_scaled {n : ℕ} (a : Vertex n) (z : Plane)
    (hx : (gridIndex a 0 : ℝ) ≤ (3 : ℝ)^n * z 0 ∧ (3 : ℝ)^n * z 0 ≤ (gridIndex a 0 : ℝ)+1)
    (hy : (gridIndex a 1 : ℝ) ≤ (3 : ℝ)^n * z 1 ∧ (3 : ℝ)^n * z 1 ≤ (gridIndex a 1 : ℝ)+1)
    (hb : ∃ j : Fin 2, (3 : ℝ)^n * z j = gridIndex a j ∨
      (3 : ℝ)^n * z j = (gridIndex a j : ℝ)+1) : z ∈ gridPerimeter a := by
  refine mem_gridPerimeter_iff.mpr ⟨mem_gridSquare_iff.mpr (fun j ↦ ?_),hb⟩
  fin_cases j
  · exact hx
  · exact hy

theorem MissingBlock.perimeterLoop_mem_ringCell {n : ℕ} (B : MissingBlock n) (hB : B.Valid)
    {t : ℝ} (ht : t ∈ Icc 0 4) :
    B.perimeterLoop t ∈ gridCell (B.ringVertex hB (B.perimeterRingIndex t) (B.perimeterRingIndex_lt ht).le) := by
  let d := B.bounds
  let k := perimeterSide t
  let i := ringOffset d.width t
  let a := B.ringVertex hB (B.perimeterRingIndex t) (B.perimeterRingIndex_lt ht).le
  have ⟨hw,hx,_,hy,_⟩ := B.bounds_strictly_inside
  change 0 < d.x at hx
  change 0 < d.y at hy
  have hki : k ≤ 3 := (perimeterSide_bounds ht).1
  have ht' : (k : ℝ) ≤ t ∧ t ≤ (k : ℝ)+1 := (perimeterSide_bounds ht).2
  have hi : i < d.width := (ringOffset_bounds hw ht).1
  have hwi : (i : ℝ) ≤ (t-(k : ℝ))*d.width ∧ (t-(k : ℝ))*d.width ≤ (i : ℝ)+1 :=
    (ringOffset_bounds hw ht).2
  have hp := ringPosition_perimeterRingIndex B ht
  have hcoords := perimeterLoop_scaled B t
  have hax : gridIndex a 0 = (B.ringPosition (B.perimeterRingIndex t)).1 := rfl
  have hay : gridIndex a 1 = (B.ringPosition (B.perimeterRingIndex t)).2 := rfl
  apply gridPerimeter_subset_gridCell a
  have casesK : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases casesK with hk | hk | hk | hk
  · have hpos := hp.1 hk
    rw [hk] at ht' hwi
    norm_num at ht' hwi
    have h := unitLoop_bottom ht'
    simp only [h.1,h.2,mul_zero,add_zero] at hcoords
    have hY : (3 : ℝ)^n * B.perimeterLoop t 1 = (gridIndex a 1 : ℝ)+1 := by
      rw [hay,hpos,hcoords.2]
      exact_mod_cast (show d.y = d.y-1+1 by omega)
    refine mem_gridPerimeter_of_scaled a _ ?_ ?_ ⟨1,Or.inr hY⟩
    · rw [hax,hpos,hcoords.1,Nat.cast_add]
      exact ⟨by linarith only [hwi.1],by linarith only [hwi.2]⟩
    · rw [hY]
      exact ⟨le_add_of_nonneg_right zero_le_one,le_rfl⟩
  · have hpos := hp.2.1 hk
    rw [hk] at ht' hwi
    norm_num at ht' hwi
    have h := unitLoop_right ht'
    simp only [h.1,h.2,mul_one] at hcoords
    have hX : (3 : ℝ)^n * B.perimeterLoop t 0 = gridIndex a 0 := by
      rw [hax,hpos,hcoords.1,Nat.cast_add]
    refine mem_gridPerimeter_of_scaled a _ ?_ ?_ ⟨0,Or.inl hX⟩
    · rw [hX]
      exact ⟨le_rfl,le_add_of_nonneg_right zero_le_one⟩
    · rw [hay,hpos,hcoords.2,Nat.cast_add]
      exact ⟨by linarith only [hwi.1],by linarith only [hwi.2]⟩
  · have hpos := hp.2.2.1 hk
    rw [hk] at ht' hwi
    norm_num at ht' hwi
    have h := unitLoop_top ht'
    simp only [h.1,h.2,mul_one] at hcoords
    have hY : (3 : ℝ)^n * B.perimeterLoop t 1 = gridIndex a 1 := by
      rw [hay,hpos,hcoords.2,Nat.cast_add]
    refine mem_gridPerimeter_of_scaled a _ ?_ ?_ ⟨1,Or.inl hY⟩
    · rw [hax,hpos,hcoords.1,show (d.x : ℝ)+d.width*(1-(t-2)) = (d.x : ℝ)+d.width-(t-2)*d.width by ring]
      exact reflected_sample_bounds hi hwi
    · rw [hY]
      exact ⟨le_rfl,le_add_of_nonneg_right zero_le_one⟩
  · have hpos := hp.2.2.2 hk
    rw [hk] at ht' hwi
    norm_num at ht' hwi
    have h := unitLoop_left ht'
    simp only [h.1,h.2,mul_zero,add_zero] at hcoords
    have hX : (3 : ℝ)^n * B.perimeterLoop t 0 = (gridIndex a 0 : ℝ)+1 := by
      rw [hax,hpos,hcoords.1]
      exact_mod_cast (show d.x = d.x-1+1 by omega)
    refine mem_gridPerimeter_of_scaled a _ ?_ ?_ ⟨0,Or.inr hX⟩
    · rw [hX]
      exact ⟨le_add_of_nonneg_right zero_le_one,le_rfl⟩
    · rw [hay,hpos,hcoords.2,show (d.y : ℝ)+d.width*(1-(t-3)) = (d.y : ℝ)+d.width-(t-3)*d.width by ring]
      exact reflected_sample_bounds hi hwi

private theorem unitLoop_piece {t : ℝ} (ht : t ∈ Icc 0 4) :
    (t ∈ Icc 0 1 ∧ unitLoopX t = t ∧ unitLoopY t = 0) ∨
    (t ∈ Icc 1 2 ∧ unitLoopX t = 1 ∧ unitLoopY t = t-1) ∨
    (t ∈ Icc 2 3 ∧ unitLoopX t = 1-(t-2) ∧ unitLoopY t = 1) ∨
    (t ∈ Icc 3 4 ∧ unitLoopX t = 0 ∧ unitLoopY t = 1-(t-3)) := by
  by_cases h₁ : t ≤ 1
  · exact Or.inl ⟨⟨ht.1,h₁⟩,unitLoop_bottom ⟨ht.1,h₁⟩⟩
  by_cases h₂ : t ≤ 2
  · exact Or.inr (Or.inl ⟨⟨le_of_not_ge h₁,h₂⟩,unitLoop_right ⟨le_of_not_ge h₁,h₂⟩⟩)
  by_cases h₃ : t ≤ 3
  · exact Or.inr (Or.inr (Or.inl ⟨⟨le_of_not_ge h₂,h₃⟩,unitLoop_top ⟨le_of_not_ge h₂,h₃⟩⟩))
  exact Or.inr (Or.inr (Or.inr ⟨⟨le_of_not_ge h₃,ht.2⟩,unitLoop_left ⟨le_of_not_ge h₃,ht.2⟩⟩))

private theorem unitLoop_mem_boundary {t : ℝ} (ht : t ∈ Icc 0 4) :
    unitLoopX t ∈ Icc 0 1 ∧ unitLoopY t ∈ Icc 0 1 ∧
      (unitLoopX t = 0 ∨ unitLoopX t = 1 ∨ unitLoopY t = 0 ∨ unitLoopY t = 1) := by
  rcases unitLoop_piece ht with ⟨h,hX,hY⟩ | ⟨h,hX,hY⟩ | ⟨h,hX,hY⟩ | ⟨h,hX,hY⟩ <;>
    rw [hX,hY]
  · exact ⟨h,⟨le_rfl,zero_le_one⟩,Or.inr (Or.inr (Or.inl rfl))⟩
  · exact ⟨⟨zero_le_one,le_rfl⟩,⟨sub_nonneg.mpr h.1,by linarith only [h.2]⟩,Or.inr (Or.inl rfl)⟩
  · exact ⟨⟨by linarith only [h.2],by linarith only [h.1]⟩,⟨zero_le_one,le_rfl⟩,Or.inr (Or.inr (Or.inr rfl))⟩
  · exact ⟨⟨le_rfl,zero_le_one⟩,⟨by linarith only [h.2],by linarith only [h.1]⟩,Or.inl rfl⟩

private theorem unitLoop_surj_boundary {x y : ℝ} (hx : x ∈ Icc 0 1) (hy : y ∈ Icc 0 1)
    (hside : x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1) :
    ∃ t ∈ Icc (0 : ℝ) 4, unitLoopX t = x ∧ unitLoopY t = y := by
  rcases hside with rfl | rfl | rfl | rfl
  · have hs : 4-y ∈ Icc (3 : ℝ) 4 := ⟨by linarith only [hy.2],by linarith only [hy.1]⟩
    have h := unitLoop_left hs
    exact ⟨4-y,⟨by linarith only [hs.1],hs.2⟩,h.1,h.2.trans (by ring)⟩
  · have hs : 1+y ∈ Icc (1 : ℝ) 2 := ⟨by linarith only [hy.1],by linarith only [hy.2]⟩
    have h := unitLoop_right hs
    exact ⟨1+y,⟨by linarith only [hs.1],by linarith only [hs.2]⟩,h.1,h.2.trans (by ring)⟩
  · exact ⟨x,⟨hx.1,by linarith only [hx.2]⟩,unitLoop_bottom hx⟩
  · have hs : 3-x ∈ Icc (2 : ℝ) 3 := ⟨by linarith only [hx.2],by linarith only [hx.1]⟩
    have h := unitLoop_top hs
    exact ⟨3-x,⟨by linarith only [hs.1],by linarith only [hs.2]⟩,h.1.trans (by ring),h.2⟩

private theorem unitLoop_ordered_eq {s t : ℝ} (hs : s ∈ Icc 0 4) (ht : t ∈ Icc 0 4) (hst : s ≤ t)
    (hx : unitLoopX s = unitLoopX t) (hy : unitLoopY s = unitLoopY t) : s = t ∨ (s = 0 ∧ t = 4) := by
  rcases unitLoop_piece hs with ⟨hs,hxs,hys⟩ | ⟨hs,hxs,hys⟩ | ⟨hs,hxs,hys⟩ | ⟨hs,hxs,hys⟩ <;>
    rcases unitLoop_piece ht with ⟨ht,hxt,hyt⟩ | ⟨ht,hxt,hyt⟩ | ⟨ht,hxt,hyt⟩ | ⟨ht,hxt,hyt⟩ <;>
      rw [hxs,hxt] at hx <;> rw [hys,hyt] at hy <;>
      first
      | left; linarith only [hx,hy,hs.1,hs.2,ht.1,ht.2,hst]
      | right; constructor <;> linarith only [hx,hy,hs.1,hs.2,ht.1,ht.2,hst]

private theorem perimeterLoop_ext {n : ℕ} (B : MissingBlock n) {t : ℝ} {z : Plane}
    (hx : (3 : ℝ)^n * z 0 = (B.bounds.x : ℝ)+B.bounds.width * unitLoopX t)
    (hy : (3 : ℝ)^n * z 1 = (B.bounds.y : ℝ)+B.bounds.width * unitLoopY t) :
    B.perimeterLoop t = z := by
  have h := perimeterLoop_scaled B t
  apply PiLp.ext
  intro j
  fin_cases j
  · exact mul_left_cancel₀ (show (3 : ℝ)^n ≠ 0 by positivity) (h.1.trans hx.symm)
  · exact mul_left_cancel₀ (show (3 : ℝ)^n ≠ 0 by positivity) (h.2.trans hy.symm)

theorem MissingBlock.perimeterLoop_close {n : ℕ} (B : MissingBlock n) :
    B.perimeterLoop 0 = B.perimeterLoop 4 := by
  have h₀ := unitLoop_bottom (show (0 : ℝ) ∈ Icc 0 1 by norm_num)
  have h₄ := unitLoop_left (show (4 : ℝ) ∈ Icc 3 4 by norm_num)
  have h := perimeterLoop_scaled B 4
  refine perimeterLoop_ext B ?_ ?_
  · rw [h.1,h₀.1,h₄.1]
  · rw [h.2,h₀.2,h₄.2]
    norm_num

/-- The perimeter traversal viewed as a map into the carpet. -/
noncomputable def MissingBlock.perimeterPoint {n : ℕ} (B : MissingBlock n) (hB : B.Valid)
    (t : Icc (0 : ℝ) 4) : Carpet :=
  ⟨B.perimeterLoop t,by
    have hp := B.perimeterLoop_mem_ringCell hB t.property
    rw [gridCell_eq_carpet_inter_gridSquare] at hp
    exact hp.1⟩

theorem MissingBlock.perimeterPoint_val {n : ℕ} (B : MissingBlock n) (hB : B.Valid) (t : Icc (0 : ℝ) 4) :
    (B.perimeterPoint hB t).val = B.perimeterLoop t := by
  simp only [MissingBlock.perimeterPoint]

theorem MissingBlock.continuous_perimeterPoint {n : ℕ} (B : MissingBlock n) (hB : B.Valid) :
    Continuous (B.perimeterPoint hB) :=
  (B.continuous_perimeterLoop.comp continuous_subtypeVal).subtype_mk _

theorem MissingBlock.perimeterPoint_mem {n : ℕ} (B : MissingBlock n) (hB : B.Valid) (t : Icc (0 : ℝ) 4) :
    B.perimeterPoint hB t ∈ B.perimeter := by
  have h := perimeterLoop_scaled B t
  have hw : 0 ≤ (B.bounds.width : ℝ) := Nat.cast_nonneg _
  obtain ⟨hX,hY,hs⟩ := unitLoop_mem_boundary t.property
  simp only [MissingBlock.perimeter,mem_ofPred_eq,B.perimeterPoint_val,h.1,h.2]
  refine ⟨le_add_of_nonneg_right (mul_nonneg hw hX.1),?_,
    le_add_of_nonneg_right (mul_nonneg hw hY.1),?_,?_⟩
  · exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hX.2 hw).trans_eq (mul_one _))
  · exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left hY.2 hw).trans_eq (mul_one _))
  · rcases hs with hs | hs | hs | hs
    · exact Or.inl (by rw [hs,mul_zero,add_zero])
    · exact Or.inr (Or.inl (by rw [hs,mul_one]))
    · exact Or.inr (Or.inr (Or.inl (by rw [hs,mul_zero,add_zero])))
    · exact Or.inr (Or.inr (Or.inr (by rw [hs,mul_one])))

theorem MissingBlock.range_perimeterPoint {n : ℕ} (B : MissingBlock n) (hB : B.Valid) :
    range (B.perimeterPoint hB) = B.perimeter := by
  apply Subset.antisymm
  · rintro _ ⟨t,rfl⟩
    exact B.perimeterPoint_mem hB t
  · intro z hz
    let d := B.bounds
    let X := (3 : ℝ)^n*z.val 0
    let Y := (3 : ℝ)^n*z.val 1
    let x := (X-d.x)/d.width
    let y := (Y-d.y)/d.width
    change (d.x : ℝ) ≤ X ∧ X ≤ (d.x : ℝ)+d.width ∧ (d.y : ℝ) ≤ Y ∧ Y ≤ (d.y : ℝ)+d.width ∧
      (X = d.x ∨ X = (d.x : ℝ)+d.width ∨ Y = d.y ∨ Y = (d.y : ℝ)+d.width) at hz
    obtain ⟨hX,hX',hY,hY',hside⟩ := hz
    have hw : 0 < (d.width : ℝ) := Nat.cast_pos.mpr B.bounds_strictly_inside.1
    have hx : x ∈ Icc 0 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hX) hw.le,(div_le_one hw).mpr (sub_le_iff_le_add.mpr (by linarith only [hX']))⟩
    have hy : y ∈ Icc 0 1 :=
      ⟨div_nonneg (sub_nonneg.mpr hY) hw.le,(div_le_one hw).mpr (sub_le_iff_le_add.mpr (by linarith only [hY']))⟩
    have hs : x = 0 ∨ x = 1 ∨ y = 0 ∨ y = 1 := by
      dsimp only [x,y]
      rcases hside with h | h | h | h
      · exact Or.inl (by rw [h,sub_self,zero_div])
      · exact Or.inr (Or.inl (by rw [h,add_sub_cancel_left,div_self hw.ne']))
      · exact Or.inr (Or.inr (Or.inl (by rw [h,sub_self,zero_div])))
      · exact Or.inr (Or.inr (Or.inr (by rw [h,add_sub_cancel_left,div_self hw.ne'])))
    obtain ⟨t,ht,htx,hty⟩ := unitLoop_surj_boundary hx hy hs
    refine ⟨⟨t,ht⟩,Subtype.ext (perimeterLoop_ext B ?_ ?_)⟩
    · change X = (d.x : ℝ)+d.width*unitLoopX t
      rw [htx,mul_div_cancel₀ _ hw.ne']
      ring
    · change Y = (d.y : ℝ)+d.width*unitLoopY t
      rw [hty,mul_div_cancel₀ _ hw.ne']
      ring

theorem MissingBlock.perimeterPoint_ordered_eq {n : ℕ} (B : MissingBlock n) (hB : B.Valid)
    {s t : Icc (0 : ℝ) 4} (hst : s ≤ t) (he : B.perimeterPoint hB s = B.perimeterPoint hB t) :
    s = t ∨ (s.val = 0 ∧ t.val = 4) := by
  have he' : B.perimeterLoop s = B.perimeterLoop t := congrArg Subtype.val he
  have hs := perimeterLoop_scaled B s
  rw [he'] at hs
  have ht := perimeterLoop_scaled B t
  have hw : (B.bounds.width : ℝ) ≠ 0 := (Nat.cast_pos.mpr B.bounds_strictly_inside.1).ne'
  have hx := mul_left_cancel₀ hw (add_left_cancel (hs.1.symm.trans ht.1))
  have hy := mul_left_cancel₀ hw (add_left_cancel (hs.2.symm.trans ht.2))
  exact (unitLoop_ordered_eq s.property t.property hst hx hy).imp Subtype.ext id

theorem MissingBlock.perimeterPoint_top_coords {n : ℕ} (B : MissingBlock n) (hB : B.Valid)
    (t : Icc (0:ℝ) 4) (ht : t.val ∈ Icc (2:ℝ) 3) :
    (B.perimeterPoint hB t).val 0 = ((B.bounds.x:ℝ)+B.bounds.width*(3-t.val))/(3:ℝ)^n ∧
    (B.perimeterPoint hB t).val 1 = ((B.bounds.y:ℝ)+B.bounds.width)/(3:ℝ)^n := by
  obtain ⟨hx,hy⟩ := unitLoop_top ht
  change ((B.bounds.x:ℝ)+B.bounds.width*unitLoopX t.val)/(3:ℝ)^n = _ ∧
    ((B.bounds.y:ℝ)+B.bounds.width*unitLoopY t.val)/(3:ℝ)^n = _
  rw [hx,hy,mul_one,show (1:ℝ)-(t.val-2) = 3-t.val by ring]
  exact ⟨rfl,rfl⟩

end AttainmentCarpet
