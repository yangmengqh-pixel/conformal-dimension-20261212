module

public import AttainmentCarpet.BankComparisonLaws
public import AttainmentCarpet.DescendingBankCrosscut
public import AttainmentCarpet.TriadicBottomTrace
public import Mathlib.Topology.Order.ProjIcc

/-!
# Reflected banks with common normalizations

The compactness hypothesis depends on a bound for the ratio of the two
physical diameters. It includes a comparison law for the limit obtained
from the same pairs of finite rows.
-/

public section

open Set Filter Function
open scoped Topology

namespace AttainmentCarpet

@[expose] noncomputable def bankOrigin : Carpet := modelBottom ⟨0,le_rfl,zero_le_one⟩

@[expose] noncomputable def bottomPoint (t : ℝ) : Carpet := modelBottom (projIcc 0 1 zero_le_one t)

@[expose] noncomputable def bottomTrace (u : Carpet → ℝ) : ℝ → ℝ := u ∘ bottomPoint

theorem bottomPoint_continuous : Continuous bottomPoint := modelBottom_continuous.comp continuous_projIcc

theorem bottomPoint_coords {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : carpetCoordinates (bottomPoint t) = (t,0) := by
  rw [bottomPoint,projIcc_of_mem zero_le_one ht]
  rfl

theorem bottomPoint_zero : bottomPoint 0 = bankOrigin := by
  exact carpetCoordinates_injective (bottomPoint_coords ⟨le_rfl,zero_le_one⟩)

theorem bottomPoint_eq_of_y_zero {x : Carpet} (hx : x.val 1 = 0) : bottomPoint (x.val 0) = x := by
  apply carpetCoordinates_injective
  rw [bottomPoint_coords (carpet_mem_unit x 0)]
  exact Prod.ext rfl hx.symm

theorem BottomAddress.left_mem_unit (w : BottomAddress) : w.left ∈ Icc (0:ℝ) 1 :=
  ⟨w.left_nonneg,w.left_lt_right.le.trans w.right_le_one⟩

theorem BottomAddress.right_mem_unit (w : BottomAddress) : w.right ∈ Icc (0:ℝ) 1 :=
  ⟨w.left_nonneg.trans w.left_lt_right.le,w.right_le_one⟩

theorem BottomAddress.map_bottomPoint (w : BottomAddress) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    gridMapOnCarpet w.vertex (bottomPoint t) = bottomPoint (w.left+w.length*t) := by
  apply carpetCoordinates_injective
  rw [show carpetCoordinates (gridMapOnCarpet w.vertex (bottomPoint t)) =
    w.embed (carpetCoordinates (bottomPoint t)) from (w.embed_coordinates _).symm,bottomPoint_coords ht]
  have h : w.left+w.length*t ∈ Icc (0:ℝ) 1 := ⟨
    w.left_nonneg.trans (le_add_of_nonneg_right (mul_nonneg w.length_pos.le ht.1)),
    (add_le_add_right (mul_le_of_le_one_right w.length_pos.le ht.2) _).trans w.right_le_one⟩
  rw [bottomPoint_coords h,embed,mul_zero]

theorem BottomAddress.map_left (w : BottomAddress) :
    gridMapOnCarpet w.vertex (bottomPoint 0) = bottomPoint w.left := by
  rw [w.map_bottomPoint ⟨le_rfl,zero_le_one⟩,mul_zero,add_zero]

theorem BottomAddress.map_right (w : BottomAddress) :
    gridMapOnCarpet w.vertex (bottomPoint 1) = bottomPoint w.right := by
  rw [w.map_bottomPoint ⟨zero_le_one,le_rfl⟩,mul_one]
  rfl

@[expose] noncomputable def bankRestriction (p : ℝ) (F : Carpet → ℝ × ℝ)
    (w : BottomAddress) (d : ℝ) (x : Carpet) : ℝ × ℝ :=
  let a := gridMapOnCarpet w.vertex
  (((F (a x)).1-(F (a bankOrigin)).1)/d,(F (a x)).2/d^(p-1))

structure ReflectedBankFamily (p : ℝ) (F : Fin 2 → Carpet → ℝ × ℝ)
    (d : Fin 2 → BottomAddress → ℝ) where
  continuous : ∀ i, Continuous (F i)
  centered : ∀ i, F i bankOrigin = 0
  diameter_pos : ∀ i w, 0 < d i w
  bottom : ∀ i x, x.val 1 = 0 → (F i x).2 = 0
  seam : ∀ x, x.val 0 = 0 → (F 0 x).1 = -(F 1 x).1 ∧ (F 0 x).2 = (F 1 x).2
  positive : ∀ i x, 0 < x.val 1 → 0 < (F i x).2
  direction : ℝ
  direction_sign : direction = 1 ∨ direction = -1
  increment : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ i w,
    c*d i w ≤ w.increment (bottomTrace (Prod.fst ∘ F i)) direction ∧
      w.increment (bottomTrace (Prod.fst ∘ F i)) direction ≤ C*d i w
  height : ∀ η > (0:ℝ), ∃ a b : ℝ, 0 < a ∧ 0 < b ∧ ∀ i w x,
    η ≤ x.val 1 → a ≤ (bankRestriction p (F i) w (d i w) x).2 ∧
      (bankRestriction p (F i) w (d i w) x).2 ≤ b
  compact : ∀ (w : ℕ → BottomAddress) (j : Fin 2),
    (∃ R > (0:ℝ), ∀ᶠ n in atTop, ∀ i i' : Fin 2, d i (w n) ≤ R*d i' (w n)) →
    ∃ (L : Fin 2 → Carpet → ℝ × ℝ) (σ : ℕ → ℕ), StrictMono σ ∧
      (∀ i, TendstoUniformly (fun n ↦ bankRestriction p (F i) (w (σ n)) (d j (w (σ n)))) (L i) atTop) ∧
      (∀ i, ModelComparisonChart (L i)) ∧ BankComparisonLaws p L

namespace ReflectedBankFamily

variable {p : ℝ} {F : Fin 2 → Carpet → ℝ × ℝ} {d : Fin 2 → BottomAddress → ℝ}
variable (W : ReflectedBankFamily p F d)

include W

theorem stream_nonneg (i : Fin 2) (x : Carpet) : 0 ≤ (F i x).2 := by
  rcases (carpet_mem_unit x 1).1.eq_or_lt with h | h
  · rw [W.bottom i x h.symm]
  · exact (W.positive i x h).le

theorem seam_stream (i j : Fin 2) (x : Carpet) (hx : x.val 0 = 0) :
    (F i x).2 = (F j x).2 := by
  fin_cases i <;> fin_cases j
  · rfl
  · exact (W.seam x hx).2
  · exact (W.seam x hx).2.symm
  · rfl

theorem common_limit_constant (w : BottomAddress) (j : Fin 2) :
    BankComparisonLaws p (fun i ↦ bankRestriction p (F i) w (d j w)) := by
  let R := max 1 (max (d 0 w / d 1 w) (d 1 w / d 0 w))
  have hR : 0 < R := zero_lt_one.trans_le (le_max_left _ _)
  have he (i i' : Fin 2) : d i w ≤ R*d i' w := by
    fin_cases i <;> fin_cases i'
    · exact le_mul_of_one_le_left (W.diameter_pos _ _).le (le_max_left _ _)
    · exact (div_le_iff₀ (W.diameter_pos _ _)).mp ((le_max_left _ _).trans (le_max_right _ _))
    · exact (div_le_iff₀ (W.diameter_pos _ _)).mp ((le_max_right _ _).trans (le_max_right _ _))
    · exact le_mul_of_one_le_left (W.diameter_pos _ _).le (le_max_left _ _)
  obtain ⟨L,_,_,hlim,_,hL⟩ := W.compact (fun _ ↦ w) j ⟨R,hR,Eventually.of_forall (fun _ ↦ he)⟩
  have heq : L = (fun i ↦ bankRestriction p (F i) w (d j w)) := by
    funext i x
    exact tendsto_nhds_unique ((hlim i).tendsto_at x) tendsto_const_nhds
  exact heq ▸ hL

theorem base_sublevel (i j : Fin 2) (hij : i ≠ j) {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (x : Carpet) : ∃ E : Set Carpet, IsPreconnected E ∧ x ∈ E ∧
      (E ∩ gridPerimeterInCarpet (cornerVertex 0)).Nonempty ∧
      ∀ y ∈ E, a*(F i y).2-b*(F j y).2 ≤ a*(F i x).2-b*(F j x).2 := by
  let w := BottomAddress.corner 0
  have hmap (z : Carpet) : gridMapOnCarpet w.vertex z = z := by
    apply carpetCoordinates_injective
    rw [show carpetCoordinates (gridMapOnCarpet w.vertex z) =
      w.embed (carpetCoordinates z) from (w.embed_coordinates _).symm,BottomAddress.corner_embed,pow_zero,inv_one,one_mul,one_mul]
  obtain ⟨E,hE,hx,hper,h⟩ := (W.common_limit_constant w j).sublevel i j hij a b ha hb x
  have hd := Real.rpow_pos_of_pos (W.diameter_pos j w) (p-1)
  refine ⟨E,hE,hx,hper,fun y hy ↦ ?_⟩
  have hh := h y hy
  simp only [bankRestriction,hmap,← mul_div_assoc,← sub_div] at hh
  exact (div_le_div_iff_of_pos_right hd).mp hh

theorem exists_upper_bound (hp : 1 < p) (i j : Fin 2) (hij : i ≠ j) :
    ∃ C, CornerUpperBound (Prod.snd ∘ F i) (Prod.snd ∘ F j) C := by
  obtain ⟨c,C,hc,hC,hinc⟩ := W.increment
  obtain ⟨a,b,ha,hb,hheight⟩ := W.height (1/3) (by norm_num)
  have hbank (w : BottomAddress) (x : Carpet) (hx : x ∈ gridCellInCarpet w.vertex)
      (hy : w.length/3 ≤ x.val 1) :
      (F i x).2 ≤ b*(d i w)^(p-1) ∧ a*(d j w)^(p-1) ≤ (F j x).2 := by
    obtain ⟨z,rfl⟩ := (show x ∈ range (gridMapOnCarpet w.vertex) by rwa [range_gridMapOnCarpet])
    have h := congrArg Prod.snd (w.embed_coordinates z)
    change w.length*z.val 1 = (gridMapOnCarpet w.vertex z).val 1 at h
    rw [← h] at hy
    have hz : (1:ℝ)/3 ≤ z.val 1 := by
      apply le_of_mul_le_mul_left _ w.length_pos
      simpa only [mul_one_div] using hy
    exact ⟨(div_le_iff₀ (Real.rpow_pos_of_pos (W.diameter_pos i w) _)).mp (hheight i w z hz).2,
      (le_div_iff₀ (Real.rpow_pos_of_pos (W.diameter_pos j w) _)).mp (hheight j w z hz).1⟩
  obtain ⟨r,M,hr,_,hM⟩ := exists_corner_stream_bound _ _
    (W.continuous i).snd (W.continuous j).snd (W.positive j)
    (fun x hx ↦ ⟨W.bottom i x hx,W.bottom j x hx⟩) (W.seam_stream i j)
    (fun B hB ↦ by simpa only [one_mul] using W.base_sublevel j i hij.symm (zero_lt_one.trans_le hB) zero_lt_one)
    (sub_pos.mpr hp) hc hC (d i) (d j) (W.diameter_pos i) (W.diameter_pos j)
    _ _ W.direction (fun w ↦ ⟨(hinc i w).1,(hinc j w).2,(mul_pos hc (W.diameter_pos j w)).trans_le (hinc j w).1⟩)
    ⟨a,b,ha,hb,hbank⟩
  exact ⟨M,r,hr,fun x hx _ ↦ hM x hx⟩

end ReflectedBankFamily

end AttainmentCarpet
