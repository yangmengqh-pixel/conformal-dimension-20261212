module

public import AttainmentCarpet.ColumnEnergy
public import AttainmentCarpet.VerticalLogEstimate

/-!
# A contiguous slice path uses at most the column energy

The window endpoints use the first and last face of the selected path.
In either orientation the quadratic term of one path step equals the
corresponding tile term.
-/

public section

open Set
open scoped BigOperators ENNReal

namespace AttainmentCarpet

theorem log_endpoint_sq_le_columnEnergy_of_path {E F : Type*}
    (P : Finset E) (l r : E → F) (u v : E → ℝ) (S H : F → ℝ)
    {N : ℕ} (e : Fin N ↪ E) (f : ℕ → F) {t : ℝ}
    (hH : ∀ a : F, 0 < H a)
    (hpath : ∀ i : Fin N, e i ∈ P ∧ ({l (e i),r (e i)} : Set F) = {f i.val,f (i.val+1)} ∧
      S (f i.val) < S (f (i.val+1)) ∧ t ∈ Ioo (min (u (e i)) (v (e i))) (max (u (e i)) (v (e i)))) :
    (Real.log (H (f N))-Real.log (H (f 0)))^2 ≤
      (S (f N)-S (f 0)) * (columnEnergy P u v (H ∘ l) (H ∘ r) (fun d ↦ S (l d)-S (r d)) t).toReal := by
  let length (i : ℕ) := S (f (i+1))-S (f i)
  let g (i : ℕ) := H (f i)
  have hl (i : ℕ) (hi : i < N) : 0 < length i := sub_pos.mpr (hpath ⟨i,hi⟩).2.2.1
  have hline := log_endpoint_sq_le_length_mul_energy N g length (fun i _ ↦ hH (f i)) hl
  have hlen (m : ℕ) : (∑ i ∈ Finset.range m, length i) = S (f m)-S (f 0) := by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ,ih]; dsimp only [length]; ring
  have hlen₀ : 0 ≤ S (f N)-S (f 0) := by
    rw [← hlen]
    exact Finset.sum_nonneg fun i hi ↦ (hl i (Finset.mem_range.mp hi)).le
  rw [hlen] at hline
  refine hline.trans (mul_le_mul_of_nonneg_left ?_ hlen₀)
  let w (d : E) := ((H (l d)-H (r d))^2/(H (l d)*H (r d)*|S (l d)-S (r d)|))
  let C (d : E) := if t ∈ Ioo (min (u d) (v d)) (max (u d) (v d)) then w d else 0
  have hw (d : E) : 0 ≤ w d := by
    dsimp only [w]
    exact div_nonneg (sq_nonneg _) (mul_nonneg (mul_pos (hH _) (hH _)).le (abs_nonneg _))
  have hC (d : E) : 0 ≤ C d := by
    unfold C
    split_ifs
    · exact hw d
    · exact le_rfl
  have hsum : (columnEnergy P u v (H ∘ l) (H ∘ r) (fun d ↦ S (l d)-S (r d)) t).toReal =
      ∑ d ∈ P, C d := by
    rw [← ENNReal.toReal_ofReal (Finset.sum_nonneg (fun d _ ↦ hC d))]
    congr 1
    unfold columnEnergy
    rw [ENNReal.ofReal_sum_of_nonneg (fun d _ ↦ hC d)]
    apply Finset.sum_congr rfl
    intro d _
    by_cases h : t ∈ Ioo (min (u d) (v d)) (max (u d) (v d))
    · simp only [C,w,ite_eq_left h,indicator_of_mem h,Function.comp_apply]
    · simp only [C,ite_eq_right h,indicator_of_notMem h,ENNReal.ofReal_zero]
  rw [hsum,← Fin.sum_univ_eq_sum_range (fun i ↦ (g (i+1)-g i)^2 / (g (i+1)*g i*length i)) N]
  have hinj : Finset.univ.map e ⊆ P := by
    intro d hd
    obtain ⟨i,_,rfl⟩ := Finset.mem_map.mp hd
    exact (hpath i).1
  refine (le_of_eq ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg hinj (fun d _ _ ↦ hC d))
  rw [Finset.sum_map]
  apply Finset.sum_congr rfl
  intro i _
  obtain ⟨_,hpair,hinc,ht⟩ := hpath i
  simp only [C,ite_eq_left ht,w,g,length]
  rcases pair_eq_pair_iff.mp hpair with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · rw [hl,hr,abs_of_neg (sub_neg.mpr hinc),neg_sub,
      ← neg_sub (H (f (i.val+1))) (H (f i.val)),neg_sq,mul_comm (H (f (i.val+1))) (H (f i.val))]
  · rw [hl,hr,abs_of_pos (sub_pos.mpr hinc)]

theorem columnEnergy_shift_mono {E : Type*} (P : Finset E) (u v X Y R : E → ℝ)
    {a b t : ℝ} (hab : a ≤ b) (hXa : ∀ e ∈ P, 0 < X e+a) (hYa : ∀ e ∈ P, 0 < Y e+a) :
    columnEnergy P u v (fun e ↦ X e+b) (fun e ↦ Y e+b) R t ≤
      columnEnergy P u v (fun e ↦ X e+a) (fun e ↦ Y e+a) R t := by
  unfold columnEnergy
  apply Finset.sum_le_sum
  intro e he
  by_cases ht : t ∈ Ioo (min (u e) (v e)) (max (u e) (v e))
  · simp only [indicator_of_mem ht,add_sub_add_right_eq_sub]
    apply ENNReal.ofReal_le_ofReal
    by_cases hr : R e = 0
    · simp [hr]
    have hR : 0 < |R e| := abs_pos.mpr hr
    apply div_le_div_of_nonneg_left (sq_nonneg _) (mul_pos (mul_pos (hXa e he) (hYa e he)) hR)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (add_le_add_right hab _) (add_le_add_right hab _) (hYa e he).le
        ((hXa e he).le.trans (add_le_add_right hab _))) hR.le
  · simp only [indicator_of_notMem ht]
    exact le_rfl

end AttainmentCarpet
