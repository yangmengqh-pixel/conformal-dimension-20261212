module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bilinear interpolation of four corner values

The interpolant stays between its corner extrema. On each coordinate
line its Lipschitz constant is bounded by the range of the four values.
-/

public section

open Set

namespace AttainmentCarpet

/-- Linear interpolation between the two supplied endpoint values. -/
@[expose] def cornerLerp (a b t : ℝ) : ℝ := (1 - t) * a + t * b

theorem cornerLerp_mem_Icc {a b lo hi t : ℝ}
    (ha : a ∈ Icc lo hi) (hb : b ∈ Icc lo hi) (ht : t ∈ Icc (0 : ℝ) 1) :
    cornerLerp a b t ∈ Icc lo hi := by
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ht.2
  have hlo := add_le_add (mul_le_mul_of_nonneg_left ha.1 ht') (mul_le_mul_of_nonneg_left hb.1 ht.1)
  have hhi := add_le_add (mul_le_mul_of_nonneg_left ha.2 ht') (mul_le_mul_of_nonneg_left hb.2 ht.1)
  have he (c : ℝ) : (1 - t) * c + t * c = c := by ring
  exact ⟨(he lo).symm.trans_le hlo, hhi.trans_eq (he hi)⟩

@[simp] theorem cornerLerp_zero (a b : ℝ) : cornerLerp a b 0 = a := by simp [cornerLerp]
@[simp] theorem cornerLerp_one (a b : ℝ) : cornerLerp a b 1 = b := by simp [cornerLerp]

/-- A function on the square with prescribed corner values. -/
@[expose] def bilinearCorners (c : Fin 2 → Fin 2 → ℝ) (x y : ℝ) : ℝ :=
  cornerLerp (cornerLerp (c 0 0) (c 1 0) x) (cornerLerp (c 0 1) (c 1 1) x) y

theorem continuous_bilinearCorners (c : Fin 2 → Fin 2 → ℝ) :
    Continuous (fun z : ℝ × ℝ ↦ bilinearCorners c z.1 z.2) := by
  unfold bilinearCorners cornerLerp
  fun_prop

theorem bilinearCorners_bottom (c : Fin 2 → Fin 2 → ℝ) (x : ℝ) :
    bilinearCorners c x 0 = cornerLerp (c 0 0) (c 1 0) x := cornerLerp_zero _ _

theorem bilinearCorners_top (c : Fin 2 → Fin 2 → ℝ) (x : ℝ) :
    bilinearCorners c x 1 = cornerLerp (c 0 1) (c 1 1) x := cornerLerp_one _ _

theorem bilinearCorners_left (c : Fin 2 → Fin 2 → ℝ) (y : ℝ) :
    bilinearCorners c 0 y = cornerLerp (c 0 0) (c 0 1) y := by
  simp only [bilinearCorners,cornerLerp_zero]

theorem bilinearCorners_right (c : Fin 2 → Fin 2 → ℝ) (y : ℝ) :
    bilinearCorners c 1 y = cornerLerp (c 1 0) (c 1 1) y := by
  simp only [bilinearCorners,cornerLerp_one]

theorem bilinearCorners_corner (c : Fin 2 → Fin 2 → ℝ) (i j : Fin 2) :
    bilinearCorners c (i.val : ℝ) (j.val : ℝ) = c i j := by
  fin_cases i <;> fin_cases j <;> simp [bilinearCorners]

theorem bilinearCorners_mem_Icc {c : Fin 2 → Fin 2 → ℝ} {a b x y : ℝ}
    (hc : ∀ i j, c i j ∈ Icc a b) (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    bilinearCorners c x y ∈ Icc a b :=
  cornerLerp_mem_Icc (cornerLerp_mem_Icc (hc _ _) (hc _ _) hx)
    (cornerLerp_mem_Icc (hc _ _) (hc _ _) hx) hy

theorem abs_bilinearCorners_sub_le {c : Fin 2 → Fin 2 → ℝ} {a b x y u v : ℝ}
    (hc : ∀ i j, c i j ∈ Icc a b) (hu : u ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    |bilinearCorners c x y - bilinearCorners c u v| ≤ (b - a) * (|x - u| + |y - v|) := by
  have hdiff {s t : ℝ} (hs : s ∈ Icc a b) (ht : t ∈ Icc a b) :
      s - t ∈ Icc (-(b - a)) (b - a) :=
    ⟨by linarith only [hs.1,ht.2],by linarith only [hs.2,ht.1]⟩
  have hxId : bilinearCorners c x y - bilinearCorners c u y =
      (x-u) * cornerLerp (c 1 0 - c 0 0) (c 1 1 - c 0 1) y := by
    unfold bilinearCorners cornerLerp
    ring
  have hyId : bilinearCorners c u y - bilinearCorners c u v =
      (y-v) * (cornerLerp (c 0 1) (c 1 1) u - cornerLerp (c 0 0) (c 1 0) u) := by
    unfold bilinearCorners cornerLerp
    ring
  have hxBound : |bilinearCorners c x y - bilinearCorners c u y| ≤ |x-u| * (b-a) := by
    rw [hxId,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr (cornerLerp_mem_Icc (hdiff (hc _ _) (hc _ _)) (hdiff (hc _ _) (hc _ _)) hy)) (abs_nonneg _)
  have hyBound : |bilinearCorners c u y - bilinearCorners c u v| ≤ |y-v| * (b-a) := by
    rw [hyId,abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr (hdiff (cornerLerp_mem_Icc (hc _ _) (hc _ _) hu)
        (cornerLerp_mem_Icc (hc _ _) (hc _ _) hu))) (abs_nonneg _)
  calc
    _ ≤ |bilinearCorners c x y - bilinearCorners c u y| +
        |bilinearCorners c u y - bilinearCorners c u v| := abs_sub_le _ _ _
    _ ≤ |x-u| * (b-a) + |y-v| * (b-a) := add_le_add hxBound hyBound
    _ = _ := by ring

end AttainmentCarpet
