module

public import AttainmentCarpet.ContactModulus
import Mathlib.Analysis.MeanInequalities

/-!
# From a crossing density to a voltage competitor

The distance from the left electrode is measured using the sum of the
endpoint densities as edge lengths. Clipping and scaling this distance
gives the voltage with the required electrode values.
-/

public section

open Set SimpleGraph
open scoped BigOperators

namespace AttainmentCarpet

namespace SimpleWalk

variable {V : Type*} {G : SimpleGraph V}

@[expose] noncomputable def endpointLength (g : V → ℝ) :
    ∀ {a b : V}, G.Walk a b → ℝ
  | _, _, .nil => 0
  | a, _, @Walk.cons _ _ _ c _ _ w => g a + g c + endpointLength g w

theorem endpointLength_nonneg (g : V → ℝ) (hg : ∀ a, 0 ≤ g a)
    {a b : V} (w : G.Walk a b) : 0 ≤ endpointLength g w := by
  induction w with
  | nil => exact le_rfl
  | cons h w ih => exact add_nonneg (add_nonneg (hg _) (hg _)) ih

theorem endpointLength_append (g : V → ℝ)
    {a b c : V} (w : G.Walk a b) (v : G.Walk b c) :
    endpointLength g (w.append v) = endpointLength g w + endpointLength g v := by
  induction w with
  | nil => simp only [Walk.nil_append, endpointLength, zero_add]
  | cons h w ih =>
    rw [Walk.cons_append, endpointLength, endpointLength, ih]
    ring

theorem sum_support_le_endpointLength [DecidableEq V] (g : V → ℝ) (hg : ∀ a, 0 ≤ g a)
    {a b : V} (w : G.Walk a b) (hne : a ≠ b) :
    (∑ z ∈ w.support.toFinset, g z) ≤ endpointLength g w := by
  have hh {a b : V} (w : G.Walk a b) :
      (∑ z ∈ w.support.toFinset, g z) ≤ g a + endpointLength g w := by
    induction w with
    | nil => simp [endpointLength]
    | @cons a v b h w ih =>
      rw [Walk.support_cons, List.toFinset_cons]
      have hsum : (∑ z ∈ insert a w.support.toFinset, g z) ≤
          g a + ∑ z ∈ w.support.toFinset, g z := by
        by_cases ha : a ∈ w.support.toFinset
        · rw [Finset.insert_eq_of_mem ha]
          exact le_add_of_nonneg_left (hg a)
        · rw [Finset.sum_insert ha]
      exact hsum.trans (by
        dsimp only [endpointLength]
        linarith only [ih,hg a])
  cases w with
  | nil => exact (hne rfl).elim
  | @cons a v b h w =>
    rw [Walk.support_cons, List.toFinset_cons]
    have hsum : (∑ z ∈ insert a w.support.toFinset, g z) ≤
        g a + ∑ z ∈ w.support.toFinset, g z := by
      by_cases ha : a ∈ w.support.toFinset
      · rw [Finset.insert_eq_of_mem ha]
        exact le_add_of_nonneg_left (hg a)
      · rw [Finset.sum_insert ha]
    exact hsum.trans ((add_le_add_right (hh w) _).trans_eq (by simp only [endpointLength]; ring))

end SimpleWalk

theorem oppositeColumnCapacity_le_crossingDensityEnergy {n : ℕ} (hn : 0 < n) {p c : ℝ}
    (hp : 1 ≤ p) (hc : 0 < c) (g : Vertex n → ℝ) (hg : ∀ v, 0 ≤ g v)
    (hcross : ∀ (a b : Vertex n), a.val.1.val = 0 →
      b.val.1.val+1 = 3^n → ∀ w : (sideGraph n).Walk a b,
        c ≤ ∑ v ∈ w.support.toFinset, g v) :
    oppositeColumnCapacity n p ≤ (18 * (2:ℝ)^(p-1) / c^p) * ∑ v, g v ^ p := by
  classical
  let L (v : Vertex n) : Set ℝ :=
    {r | ∃ a : Vertex n, a.val.1.val = 0 ∧
      ∃ w : (sideGraph n).Walk a v, SimpleWalk.endpointLength g w = r}
  let d (v : Vertex n) : ℝ := sInf (L v)
  have hL (v : Vertex n) : (L v).Nonempty := by
    obtain ⟨w⟩ := (sideGraph_connected n).preconnected (cornerVertex n) v
    exact ⟨_,cornerVertex n,rfl,w,rfl⟩
  have hnon (v : Vertex n) : ∀ r ∈ L v, 0 ≤ r := by
    intro r hr
    obtain ⟨a,ha,w,he⟩ := hr
    rw [← he]
    exact SimpleWalk.endpointLength_nonneg g hg w
  have hB (v : Vertex n) : BddBelow (L v) := ⟨0,hnon v⟩
  have hd (v : Vertex n) : 0 ≤ d v := le_csInf (hL v) (hnon v)
  have hleft (v : Vertex n) (hv : v.val.1.val = 0) : d v = 0 :=
    (csInf_le (hB v) ⟨v,hv,Walk.nil,rfl⟩).antisymm (hd v)
  have hright (v : Vertex n) (hv : v.val.1.val+1 = 3^n) : c ≤ d v := by
    refine le_csInf (hL v) ?_
    rintro r ⟨a,ha,w,rfl⟩
    have hne : a ≠ v := by
      intro he
      have hw : 1 < 3^n := one_lt_pow₀ (by decide : 1 < (3:ℕ)) hn.ne'
      rw [he] at ha
      omega
    exact (hcross a v ha hv w).trans (SimpleWalk.sum_support_le_endpointLength g hg w hne)
  have hstep {a b : Vertex n} (hab : (sideGraph n).Adj a b) : d b ≤ d a + (g a + g b) := by
    apply sub_le_iff_le_add.mp
    refine le_csInf (hL a) ?_
    rintro r ⟨v,hv,w,rfl⟩
    have hh := csInf_le (hB b) (show SimpleWalk.endpointLength g (w.append (Walk.cons hab Walk.nil)) ∈ L b
      from ⟨v,hv,w.append (Walk.cons hab Walk.nil),rfl⟩)
    rw [SimpleWalk.endpointLength_append] at hh
    simpa only [SimpleWalk.endpointLength, add_zero, sub_le_iff_le_add] using hh
  let H (v : Vertex n) := min 1 (d v/c)
  have hf : HasElectrodeValues H := by
    constructor
    · intro v hv
      simp only [H,hleft v hv,zero_div,min_eq_right zero_le_one]
    · intro v hv
      exact min_eq_left ((one_le_div₀ hc).mpr (hright v hv))
  have hLip {a b : Vertex n} (hab : (sideGraph n).Adj a b) :
      |H b-H a| ≤ (g a+g b)/c := by
    refine abs_le.mpr ⟨?_,?_⟩
    · have hba := hstep hab.symm
      rw [add_comm (g b)] at hba
      have he := div_le_div_of_nonneg_right hba hc.le
      rw [add_div] at he
      have hz : (1:ℝ) ≤ 1 + (g a+g b)/c :=
        le_add_of_nonneg_right (div_nonneg (add_nonneg (hg a) (hg b)) hc.le)
      have hh := min_le_min hz he
      rw [min_add_add_right] at hh
      change H a ≤ H b+(g a+g b)/c at hh
      linarith only [hh]
    · have he := div_le_div_of_nonneg_right (hstep hab) hc.le
      rw [add_div] at he
      have hz : (1:ℝ) ≤ 1 + (g a+g b)/c :=
        le_add_of_nonneg_right (div_nonneg (add_nonneg (hg a) (hg b)) hc.le)
      have hh := min_le_min hz he
      rw [min_add_add_right] at hh
      change H b ≤ H a+(g a+g b)/c at hh
      linarith only [hh]
  have hconst : 0 ≤ (2:ℝ)^(p-1)/c^p := by positivity
  have he (e : Vertex n × Vertex n) (hm : e ∈ edges n) :
      |H e.2 - H e.1|^p ≤ ((2:ℝ)^(p-1)/c^p)*(g e.1^p+g e.2^p) := by
    have hh := Real.rpow_le_rpow (abs_nonneg _) (hLip (Or.inl (Finset.mem_filter.mp hm).2))
      (zero_le_one.trans hp)
    rw [Real.div_rpow (add_nonneg (hg _) (hg _)) hc.le] at hh
    have hconv : (g e.1+g e.2)^p ≤ (2:ℝ)^(p-1)*(g e.1^p+g e.2^p) := by
      simpa only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        abs_of_nonneg (hg e.1), abs_of_nonneg (hg e.2), Finset.card_univ, Fintype.card_fin,
        Nat.cast_ofNat] using (Real.rpow_sum_le_const_mul_sum_rpow
          (Finset.univ : Finset (Fin 2)) ![g e.1,g e.2] hp)
    calc
      _ ≤ (g e.1+g e.2)^p/c^p := hh
      _ ≤ ((2:ℝ)^(p-1)*(g e.1^p+g e.2^p))/c^p :=
        div_le_div_of_nonneg_right hconv (Real.rpow_nonneg hc.le _)
      _ = _ := by ring
  have hsum := sum_edge_endpoints_le (edges n) Subset.rfl Finset.univ
    (fun _ _ ↦ ⟨Finset.mem_univ _,Finset.mem_univ _⟩)
    (fun v ↦ g v ^ p) (fun v _ ↦ Real.rpow_nonneg (hg v) _)
  apply (oppositeColumnCapacity_le_energy hf).trans
  unfold voltageEnergy
  refine (Finset.sum_le_sum he).trans ?_
  rw [← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum hconst).trans_eq (by ring)

end AttainmentCarpet
