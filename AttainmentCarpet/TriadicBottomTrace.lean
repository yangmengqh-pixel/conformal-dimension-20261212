module

public import AttainmentCarpet.NestedBottomIntervals
public import Mathlib.Topology.Algebra.Order.Floor

/-!
# A nonconstant bottom trace has a nonzero interior triadic increment

Away from the endpoints, floor-grid approximations are joined by
triadic intervals entirely inside the unit interval.
-/

public section

open Set Filter Function
open scoped Topology

namespace AttainmentCarpet

theorem exists_triadic_bottom_nonzero_increment (f : ℝ → ℝ)
    (hf : ContinuousOn f (Icc (0:ℝ) 1))
    (hne : ∃ x ∈ Icc (0:ℝ) 1, ∃ y ∈ Icc (0:ℝ) 1, f x ≠ f y) :
    ∃ w : BottomAddress, 0 < w.left ∧ w.right < 1 ∧ f w.left ≠ f w.right := by
  by_contra! h
  have he (x y : ℝ) (hx : x ∈ Ioo (0:ℝ) 1) (hy : y ∈ Ioo (0:ℝ) 1) : f x = f y := by
    wlog hxy : x ≤ y generalizing x y with hswap
    · exact (hswap y x hy hx (le_of_not_ge hxy)).symm
    let a (n : ℕ) := ⌊(3:ℝ)^n*x⌋₊
    let b (n : ℕ) := ⌊(3:ℝ)^n*y⌋₊
    let u (n : ℕ) := (a n : ℝ)/(3:ℝ)^n
    let v (n : ℕ) := (b n : ℝ)/(3:ℝ)^n
    have hlim (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) :
        Tendsto (fun n : ℕ ↦ (⌊(3:ℝ)^n*z⌋₊ : ℝ)/(3:ℝ)^n) atTop (𝓝 z) := by
      apply Metric.tendsto_nhds.mpr
      intro ε hε
      filter_upwards [tendsto_grid_mesh_zero.eventually_lt_const hε] with n hn
      have h₃ : (0:ℝ) < 3^n := by positivity
      have h₀ := Nat.floor_le (mul_nonneg h₃.le hz.1.le)
      have h₁ := Nat.lt_floor_add_one ((3:ℝ)^n*z)
      have hU : (⌊(3:ℝ)^n*z⌋₊ : ℝ)/(3:ℝ)^n ≤ z := (div_le_iff₀ h₃).mpr
        (by simpa only [mul_comm z] using h₀)
      rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hU)]
      have ht : z-(⌊(3:ℝ)^n*z⌋₊ : ℝ)/(3:ℝ)^n < ((3:ℝ)^n)⁻¹ := by
        rw [← one_div]
        apply (lt_div_iff₀ h₃).mpr
        rw [sub_mul,div_mul_cancel₀ _ h₃.ne',mul_comm z]
        linarith only [h₁]
      rw [neg_sub]
      exact ht.trans hn
    have hu := hlim x hx
    have hv := hlim y hy
    have huv : ∀ᶠ n in atTop, u n ∈ Ioo (0:ℝ) 1 ∧ v n ∈ Ioo (0:ℝ) 1 :=
      (hu.eventually (isOpen_Ioo.mem_nhds hx)).and (hv.eventually (isOpen_Ioo.mem_nhds hy))
    have fh : ∀ᶠ n in atTop, f (u n) = f (v n) := by
      filter_upwards [huv] with n hn
      have h₃ : (0:ℝ) < 3^n := by positivity
      have ha₀ : 0 < a n := by
        have h := (lt_div_iff₀ h₃).mp hn.1.1
        exact_mod_cast (by simpa only [zero_mul] using h : (0:ℝ) < a n)
      have hb₁ : b n < 3^n := by
        have h := (div_lt_iff₀ h₃).mp hn.2.2
        exact_mod_cast (by simpa only [one_mul] using h : (b n : ℝ) < (3:ℝ)^n)
      have hab : a n ≤ b n := Nat.floor_mono (mul_le_mul_of_nonneg_left hxy h₃.le)
      have hstep (i : ℕ) (hai : a n ≤ i) (hib : i < b n) :
          f ((i:ℝ)/(3:ℝ)^n) = f (((i:ℝ)+1)/(3:ℝ)^n) := by
        let w : BottomAddress := ⟨n,⟨i,hib.trans hb₁⟩⟩
        have hleft : w.left = (i:ℝ)/(3:ℝ)^n := rfl
        have hright : w.right = ((i:ℝ)+1)/(3:ℝ)^n := by
          change (i:ℝ)*((3:ℝ)^n)⁻¹+((3:ℝ)^n)⁻¹ = ((i:ℝ)+1)/(3:ℝ)^n
          rw [div_eq_mul_inv,add_mul,one_mul]
        have h₀ : 0 < w.left := by rw [hleft]; exact div_pos (by exact_mod_cast ha₀.trans_le hai) h₃
        have h₁ : w.right < 1 := by
          rw [hright,div_lt_iff₀ h₃,one_mul]
          exact_mod_cast (Nat.succ_le_of_lt hib).trans_lt hb₁
        exact hleft ▸ hright ▸ h w h₀ h₁
      change f ((a n:ℝ)/(3:ℝ)^n) = f ((b n:ℝ)/(3:ℝ)^n)
      exact Nat.le_induction (motive := fun i _ ↦ i ≤ b n → f ((a n:ℝ)/(3:ℝ)^n) = f ((i:ℝ)/(3:ℝ)^n))
        (fun _ ↦ rfl) (fun i hai ih hbi ↦ (ih (Nat.le_of_succ_le hbi)).trans (by
        rw [Nat.cast_add,Nat.cast_one]
        exact hstep i hai (Nat.lt_of_succ_le hbi))) (n := b n) hab le_rfl
    have hu' := (hf x (Ioo_subset_Icc_self hx)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu (huv.mono (fun _ h ↦ Ioo_subset_Icc_self h.1)))
    have hv' := (hf y (Ioo_subset_Icc_self hy)).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv (huv.mono (fun _ h ↦ Ioo_subset_Icc_self h.2)))
    exact tendsto_nhds_unique_of_eventuallyEq hu' hv' fh
  have hclosed : IsClosed (Icc (0:ℝ) 1 ∩ f ⁻¹' {f (1/2)}) :=
    hf.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hhalf : (1/2:ℝ) ∈ Ioo (0:ℝ) 1 := by constructor <;> norm_num
  have hsub : Ioo (0:ℝ) 1 ⊆ Icc (0:ℝ) 1 ∩ f ⁻¹' {f (1/2)} :=
    fun x hx ↦ ⟨Ioo_subset_Icc_self hx,he x (1/2) hx hhalf⟩
  have hh := closure_minimal hsub hclosed
  rw [closure_Ioo zero_ne_one] at hh
  obtain ⟨x,hx,y,hy,hxy⟩ := hne
  exact hxy ((hh hx).2.trans (hh hy).2.symm)

end AttainmentCarpet
