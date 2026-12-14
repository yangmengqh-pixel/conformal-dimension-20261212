module

public import Mathlib.Topology.Order.MonotoneConvergence
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import Mathlib.Topology.Algebra.Order.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Topology.Algebra.InfiniteSum.Order
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Linarith

/-!
# Costs of finite cuts and additive mass on a finite-branching tree

The cost at horizon zero is the cost of the root. At the next horizon
one may take the root or pay the sum of the costs in its child trees.
The decreasing limits satisfy the same recursion.
-/

public section

open Set Filter Function Finset
open scoped BigOperators Topology

namespace AttainmentCarpet

namespace FiniteTree

variable {V : ℕ → Type*} {A : Type*} [Fintype A]
variable (child : ∀ k, V k × A ≃ V (k + 1))

/-- The cheapest cut of a subtree when the relative depth is bounded. -/
@[expose] noncomputable def cutCostAt (c : ∀ k, V k → ℝ) :
    (n k : ℕ) → V k → ℝ
  | 0, k, v => c k v
  | n + 1, k, v => min (c k v) (∑ a : A, cutCostAt c n (k + 1) (child k (v,a)))

theorem cutCostAt_nonneg {c : ∀ k, V k → ℝ} (hc : ∀ k v, 0 ≤ c k v) :
    ∀ n k v, 0 ≤ cutCostAt child c n k v := by
  intro n
  induction n with
  | zero => exact hc
  | succ n ih =>
    intro k v
    exact le_min (hc k v) (Finset.sum_nonneg fun a _ ↦ ih _ _)

theorem cutCostAt_le_cost (c : ∀ k, V k → ℝ) (n k : ℕ) (v : V k) :
    cutCostAt child c n k v ≤ c k v := by
  cases n
  · exact le_rfl
  · exact min_le_left _ _

theorem cutCostAt_antitone (c : ∀ k, V k → ℝ) (k : ℕ) (v : V k) :
    Antitone (fun n ↦ cutCostAt child c n k v) := by
  have hh (n : ℕ) : ∀ k v, cutCostAt child c (n+1) k v ≤ cutCostAt child c n k v := by
    induction n with
    | zero => exact fun k v ↦ cutCostAt_le_cost child c 1 k v
    | succ n ih =>
      intro k v
      exact min_le_min le_rfl (Finset.sum_le_sum fun _ _ ↦ ih _ _)
  exact antitone_nat_of_succ_le fun n ↦ hh n k v

/-- The infimum of all finite-horizon cut costs. -/
@[expose] noncomputable def cutCost (c : ∀ k, V k → ℝ) (k : ℕ) (v : V k) : ℝ :=
  ⨅ n : ℕ, cutCostAt child c n k v

theorem le_cutCost {c : ∀ k, V k → ℝ} (k : ℕ) (v : V k) {b : ℝ}
    (h : ∀ n, b ≤ cutCostAt child c n k v) : b ≤ cutCost child c k v :=
  le_ciInf h

theorem cutCost_tendsto {c : ∀ k, V k → ℝ} (hc : ∀ k v, 0 ≤ c k v) (k : ℕ) (v : V k) :
    Tendsto (fun n ↦ cutCostAt child c n k v) atTop (𝓝 (cutCost child c k v)) :=
  tendsto_atTop_ciInf (cutCostAt_antitone child c k v) ⟨0, by
    rintro r ⟨n, rfl⟩
    exact cutCostAt_nonneg child hc n k v⟩

theorem cutCost_le_cost {c : ∀ k, V k → ℝ} (hc : ∀ k v, 0 ≤ c k v) (k : ℕ) (v : V k) :
    cutCost child c k v ≤ c k v :=
  le_of_tendsto (cutCost_tendsto child hc k v)
    (Eventually.of_forall fun n ↦ cutCostAt_le_cost child c n k v)

theorem cutCost_eq_min {c : ∀ k, V k → ℝ} (hc : ∀ k v, 0 ≤ c k v) (k : ℕ) (v : V k) :
    cutCost child c k v = min (c k v) (∑ a : A, cutCost child c (k+1) (child k (v,a))) := by
  have h₀ := (cutCost_tendsto child hc k v).comp (tendsto_add_atTop_nat 1)
  have h₁ (S : Finset A) :
      Tendsto (fun n ↦ ∑ a ∈ S, cutCostAt child c n (k+1) (child k (v,a))) atTop
        (𝓝 (∑ a ∈ S, cutCost child c (k+1) (child k (v,a)))) := by
    classical
    induction S using Finset.induction_on with
    | empty => simpa only [Finset.sum_empty] using tendsto_const_nhds
    | insert a T ha ih =>
      simpa only [Finset.sum_insert ha] using
        (cutCost_tendsto child hc (k+1) (child k (v,a))).add ih
  exact tendsto_nhds_unique h₀ (tendsto_const_nhds.min (h₁ univ))

theorem cutCost_le_sum_children {c : ∀ k, V k → ℝ} (hc : ∀ k v, 0 ≤ c k v)
    (k : ℕ) (v : V k) :
    cutCost child c k v ≤ ∑ a : A, cutCost child c (k+1) (child k (v,a)) :=
  (cutCost_eq_min child hc k v).trans_le (min_le_right _ _)

/-- The mass assigned to each node when a unit root mass is split in
proportion to positive weights on children. -/
@[expose] noncomputable def splitMass (w : ∀ k, V k → ℝ) : ∀ k, V k → ℝ
  | 0, _ => 1
  | k+1, v =>
    let u := ((child k).symm v).1
    splitMass w k u * (w (k+1) v / ∑ a : A, w (k+1) (child k (u,a)))

theorem splitMass_child (w : ∀ k, V k → ℝ) (k : ℕ) (v : V k) (a : A) :
    splitMass child w (k+1) (child k (v,a)) =
      splitMass child w k v * (w (k+1) (child k (v,a)) / ∑ b : A, w (k+1) (child k (v,b))) := by
  simp only [splitMass, Equiv.symm_apply_apply]

theorem splitMass_nonneg {w : ∀ k, V k → ℝ} (hw : ∀ k v, 0 ≤ w k v) :
    ∀ k v, 0 ≤ splitMass child w k v := by
  intro k
  induction k with
  | zero => exact fun _ ↦ zero_le_one
  | succ k ih =>
    intro v
    obtain ⟨⟨u,i⟩,rfl⟩ := (child k).surjective v
    rw [splitMass_child]
    exact mul_nonneg (ih u) (div_nonneg (hw _ _) (Finset.sum_nonneg fun _ _ ↦ hw _ _))

theorem splitMass_sum_children [Nonempty A] {w : ∀ k, V k → ℝ}
    (hw : ∀ k v, 0 < w k v) (k : ℕ) (v : V k) :
    ∑ a : A, splitMass child w (k+1) (child k (v,a)) = splitMass child w k v := by
  simp only [splitMass_child, ← Finset.mul_sum, ← Finset.sum_div]
  rw [div_self (Finset.sum_pos (fun _ _ ↦ hw _ _) Finset.univ_nonempty).ne', mul_one]

theorem splitMass_le_weight_div {w : ∀ k, V k → ℝ} (hw : ∀ k v, 0 < w k v)
    (root : V 0) (hroot : ∀ v : V 0, v = root) {b : ℝ} (hb : 0 < b)
    (hg : ∀ k v, b * w k v ≤ ∑ a : A, w (k+1) (child k (v,a))) :
    ∀ k v, splitMass child w k v ≤ (b⁻¹)^k * (w k v / w 0 root) := by
  intro k
  induction k with
  | zero =>
    intro v
    rw [hroot v, pow_zero, div_self (hw 0 root).ne', one_mul]
    exact le_rfl
  | succ k ih =>
    intro v
    obtain ⟨⟨u,a⟩,rfl⟩ := (child k).surjective v
    let S := ∑ i : A, w (k+1) (child k (u,i))
    have hS : 0 < S := (mul_pos hb (hw k u)).trans_le (hg k u)
    have hdiv : w (k+1) (child k (u,a)) / S ≤
        w (k+1) (child k (u,a)) / (b * w k u) :=
      div_le_div_of_nonneg_left (hw _ _).le (mul_pos hb (hw _ _)) (hg k u)
    rw [splitMass_child]
    calc
      _ ≤ ((b⁻¹)^k * (w k u / w 0 root)) * (w (k+1) (child k (u,a)) / S) :=
        mul_le_mul_of_nonneg_right (ih u) (div_nonneg (hw _ _).le hS.le)
      _ ≤ ((b⁻¹)^k * (w k u / w 0 root)) * (w (k+1) (child k (u,a)) / (b * w k u)) :=
        mul_le_mul_of_nonneg_left hdiv (mul_nonneg (pow_nonneg (inv_nonneg.mpr hb.le) _)
          (div_nonneg (hw _ _).le (hw _ _).le))
      _ = _ := by
        rw [pow_succ]
        field_simp [hb.ne', (hw k u).ne', (hw 0 root).ne']

end FiniteTree

end AttainmentCarpet
