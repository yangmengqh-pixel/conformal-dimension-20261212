module

public import AttainmentCarpet.SampleEnergy
public import AttainmentCarpet.RegularExponentUpper
import Mathlib.Analysis.MeanInequalities

/-!
# A uniform lower bound above one for the regular conformal dimension

Binary sequences determine disjoint full-width rows whose vertical ternary
digits are zero or two. Summing the row estimates gives a capacity lower
bound which diverges at every exponent below three halves.
-/

public section

open Set Filter Function
open scoped BigOperators Topology

namespace AttainmentCarpet

/-- The vertical index of a full-width row from its binary choice of digits. -/
@[expose] def fullRowIndex : (n : ℕ) → (Fin n → Fin 2) → Fin (3 ^ n)
  | 0, _ => 0
  | n + 1, a =>
    ⟨3 * (fullRowIndex n (fun k ↦ a k.succ)).val + 2 * (a 0).val,
      append_digit_lt_width (fullRowIndex n (fun k ↦ a k.succ)).isLt
        (by have := (a 0).isLt; omega)⟩

theorem fullRowIndex_digit_ne_one (n : ℕ) (a : Fin n → Fin 2) (k : Fin n) :
    (fullRowIndex n a).val / 3 ^ k.val % 3 ≠ 1 := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    revert k
    apply Fin.cases
    · simp only [Fin.val_zero, pow_zero, Nat.div_one, fullRowIndex, Nat.mul_add_mod]
      have h := (a 0).isLt
      omega
    · intro k
      simp only [Fin.val_succ, fullRowIndex, pow_succ', ← Nat.div_div_eq_div_mul,
        div_three_append_digit _ _ (show 2 * (a 0).val < 3 by have := (a 0).isLt; omega)]
      exact ih (fun k ↦ a k.succ) k

theorem fullRowIndex_injective (n : ℕ) : Injective (fullRowIndex n) := by
  induction n with
  | zero =>
    intro a b _
    funext k
    exact Fin.elim0 k
  | succ n ih =>
    intro a b h
    have hh := congrArg Fin.val h
    change 3 * (fullRowIndex n (fun k ↦ a k.succ)).val + 2 * (a 0).val =
      3 * (fullRowIndex n (fun k ↦ b k.succ)).val + 2 * (b 0).val at hh
    have h₀ : a 0 = b 0 := by
      apply Fin.ext
      have ha := (a 0).isLt
      have hb := (b 0).isLt
      have hm := congrArg (fun x : ℕ ↦ x % 3) hh
      simp only [Nat.mul_add_mod] at hm
      omega
    have h' : (fun k : Fin n ↦ a k.succ) = fun k : Fin n ↦ b k.succ := by
      apply ih
      apply Fin.ext
      rw [h₀] at hh
      omega
    funext k
    exact Fin.cases h₀ (fun j ↦ congrFun h' j) k

@[expose] def fullRowVertex {n : ℕ} (a : Fin n → Fin 2) (x : Fin (3 ^ n)) : Vertex n :=
  ⟨(x, fullRowIndex n a), fun k h ↦ fullRowIndex_digit_ne_one n a k h.2⟩

private def fullRowEdge {n : ℕ} (a : Fin n → Fin 2) (i : Fin (3 ^ n - 1)) :
    Vertex n × Vertex n :=
  (fullRowVertex a ⟨i.val, i.isLt.trans_le (Nat.sub_le _ _)⟩,
    fullRowVertex a ⟨i.val + 1, by have := i.isLt; omega⟩)

private theorem fullRowEdge_mem_edges {n : ℕ} (a : Fin n → Fin 2) (i : Fin (3 ^ n - 1)) :
    fullRowEdge a i ∈ edges n := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl ⟨rfl, rfl⟩⟩

private theorem fullRowEdge_injective (n : ℕ) :
    Injective (fun e : (Fin n → Fin 2) × Fin (3 ^ n - 1) ↦ fullRowEdge e.1 e.2) := by
  intro e f h
  exact Prod.ext (fullRowIndex_injective n (congrArg (fun g ↦ g.1.val.2) h))
    (Fin.ext (congrArg (fun g ↦ g.1.val.1.val) h))

private theorem fullRowEnergy_lower {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (a : Fin n → Fin 2) :
    (((3 : ℝ) ^ n) ^ (p - 1))⁻¹ ≤
      ∑ i : Fin (3 ^ n - 1), |h (fullRowEdge a i).2 - h (fullRowEdge a i).1| ^ p := by
  let M := (3 : ℕ)^n
  have hM : 0 < M := grid_width_pos n
  let f (i : ℕ) := h (fullRowVertex a ⟨min i (M - 1), (min_le_right _ _).trans_lt (by omega)⟩)
  have f₀ : f 0 = 0 := hh.1 _ rfl
  have f₁ : f (M - 1) = 1 := hh.2 _ (by change min (M - 1) (M - 1) + 1 = M; omega)
  have hf (i : Fin (M - 1)) :
      f (i.val + 1) - f i.val =
        h (fullRowEdge a i).2 - h (fullRowEdge a i).1 := by
    have hi := i.isLt
    have h₁ : ∀ (j : ℕ) (hj : j ≤ M - 1),
        f j = h (fullRowVertex a ⟨j, by omega⟩) := by
      intro j hj
      exact congrArg (fun z : Fin M ↦ h (fullRowVertex a z)) (Fin.ext (min_eq_left hj))
    exact congrArg₂ (· - ·) (h₁ (i.val + 1) (by omega)) (h₁ i.val hi.le)
  let g (i : Fin (M - 1)) := f (i.val + 1) - f i.val
  have htel : (∑ i, g i) = 1 := by
    have ht : ∑ i ∈ Finset.range (M - 1), (f (i + 1) - f i) = 1 := by
      rw [Finset.sum_range_sub, f₀, f₁, sub_zero]
    rw [← ht]
    exact Fin.sum_univ_eq_sum_range (fun i ↦ f (i + 1) - f i) (M - 1)
  have hg : 1 ≤ ∑ i, |g i| := by
    rw [← htel]
    exact Finset.sum_le_sum (fun i _ ↦ le_abs_self _)
  have hA := (Real.rpow_le_rpow zero_le_one hg (zero_le_one.trans hp)).trans
    (Real.rpow_sum_le_const_mul_sum_rpow Finset.univ g hp)
  rw [Real.one_rpow, Finset.card_univ, Fintype.card_fin] at hA
  have hpow : ((M - 1 : ℕ) : ℝ) ^ (p - 1) ≤ ((3 : ℝ)^n) ^ (p - 1) := by
    apply Real.rpow_le_rpow (Nat.cast_nonneg _) _ (sub_nonneg.mpr hp)
    exact_mod_cast Nat.sub_le M 1
  have hB : 1 ≤ ((3 : ℝ)^n)^(p - 1) * ∑ i, |g i|^p := hA.trans
    (mul_le_mul_of_nonneg_right hpow (Finset.sum_nonneg fun _ _ ↦
      Real.rpow_nonneg (abs_nonneg _) _))
  have hf' : g = fun i ↦ h (fullRowEdge a i).2 - h (fullRowEdge a i).1 := funext hf
  rw [hf'] at hB
  have hpos : 0 < ((3 : ℝ)^n)^(p - 1) := Real.rpow_pos_of_pos (by positivity) _
  rw [← one_div]
  exact (div_le_iff₀ hpos).mpr (by rwa [mul_comm])

/-- Summing over the disjoint complete horizontal rows gives the capacity bound. -/
theorem fullRows_le_oppositeColumnCapacity {n : ℕ} {p : ℝ} (hn : 0 < n) (hp : 1 ≤ p) :
    (2 / (3 : ℝ) ^ (p - 1)) ^ n ≤ oppositeColumnCapacity n p := by
  classical
  obtain ⟨h,hh,_,hE⟩ := exists_voltageEnergy_minimizer hn (zero_le_one.trans hp)
  let W := (Fin n → Fin 2) × Fin (3 ^ n - 1)
  let e : W ↪ Vertex n × Vertex n := ⟨fun x ↦ fullRowEdge x.1 x.2, fullRowEdge_injective n⟩
  have hsub : (Finset.univ : Finset W).map e ⊆ edges n := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
    exact fullRowEdge_mem_edges y.1 y.2
  have hs : (∑ a : Fin n → Fin 2, ∑ i : Fin (3 ^ n - 1),
      |h (fullRowEdge a i).2 - h (fullRowEdge a i).1| ^ p) ≤ voltageEnergy p h := by
    let F (x : Vertex n × Vertex n) := |h x.2 - h x.1| ^ p
    have hsum : (∑ x : W, F (e x)) = ∑ a : Fin n → Fin 2, ∑ i : Fin (3 ^ n - 1),
        |h (fullRowEdge a i).2 - h (fullRowEdge a i).1| ^ p :=
      Fintype.sum_prod_type (fun x : W ↦ F (e x))
    rw [← hsum, voltageEnergy]
    exact (Finset.sum_map _ _ _).symm.le.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub
      (fun x _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
  have he (a : Fin n → Fin 2) := fullRowEnergy_lower hp hh a
  rw [← hE]
  apply le_trans _ hs
  convert Finset.sum_le_sum (s := (Finset.univ : Finset (Fin n → Fin 2)))
    (fun a _ ↦ he a) using 1
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
    Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat, div_pow]
  rw [div_eq_mul_inv]
  congr 2
  rw [← Real.rpow_natCast_mul (by norm_num : (0 : ℝ) ≤ 3) n (p - 1),
    mul_comm, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast]

theorem three_halves_le_of_quasisymmetric_regular_carpet {θ : MetricSpace Carpet} {p : ℝ}
    (hθ : IsQuasisymmetricIdentity euclideanCarpetMetric θ) (hreg : HasAhlforsRegularMeasure θ p) :
    3 / 2 ≤ p := by
  by_contra! h
  have hp := one_lt_of_quasisymmetric_regular_carpet hθ hreg
  obtain ⟨C,k,_,hC⟩ := exists_uniform_capacity_upper_of_ahlfors hp.le hθ hreg
  have h₃ : (3 : ℝ)^(p-1) < 2 := by
    calc
      _ ≤ (3 : ℝ)^(1/2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith only [h])
      _ < _ := by
        rw [← Real.sqrt_eq_rpow]
        exact (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have ht : 1 < 2 / (3 : ℝ)^(p-1) := (one_lt_div (Real.rpow_pos_of_pos (by norm_num) _)).mpr h₃
  have hlim := tendsto_pow_atTop_atTop_of_one_lt ht
  obtain ⟨n,hn,hN,hlt⟩ :=
    ((eventually_ge_atTop k).and ((eventually_ge_atTop 1).and (hlim.eventually_gt_atTop C))).exists
  exact hlt.not_ge ((fullRows_le_oppositeColumnCapacity hN hp.le).trans (hC n hn))

theorem three_halves_le_conformalDimension : 3 / 2 ≤ conformalDimension := by
  refine le_csInf ⟨gridExponent, gridExponent_pos, euclideanCarpetMetric,
    ⟨continuous_id, continuous_id, Homeomorph.refl _, strictMono_id, fun _ _ _ _ ↦ le_rfl⟩,
    exists_euclideanCarpet_regularMeasure⟩ ?_
  rintro p ⟨_, θ, hθ, hreg⟩
  exact three_halves_le_of_quasisymmetric_regular_carpet hθ hreg

end AttainmentCarpet
