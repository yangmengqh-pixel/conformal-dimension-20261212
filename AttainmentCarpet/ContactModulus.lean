module

public import AttainmentCarpet.CornerRouting
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex modulus on the graph of all contacts

Replacing corner steps by side steps expands the support of a walk into the
union of its closed side neighborhoods. A bounded overlap estimate transfers
admissible densities and controls the modulus in the sum-once convention.
-/

public section

open SimpleGraph
open scoped BigOperators

namespace AttainmentCarpet

/-- Nonnegative densities charging each distinct vertex in a contact walk
between opposite columns. -/
@[expose] noncomputable def IsContactAdmissibleDensity {n : ℕ} (ω : Vertex n → ℝ) : Prop := by
  classical
  exact (∀ a, 0 ≤ ω a) ∧ ∀ (a b : Vertex n), a.val.1.val = 0 →
    b.val.1.val + 1 = 3 ^ n → ∀ w : (contactGraph n).Walk a b,
      1 ≤ ∑ v ∈ w.support.toFinset, ω v

/-- Vertex modulus for paths that may cross at corner contacts. -/
@[expose] noncomputable def contactCrossingModulus (n : ℕ) (p : ℝ) : ℝ :=
  sInf {m | ∃ ω : Vertex n → ℝ, IsContactAdmissibleDensity ω ∧ (∑ a, ω a ^ p) = m}

noncomputable def closedSideNeighbors {n : ℕ} (a : Vertex n) : Finset (Vertex n) := by
  classical
  exact Finset.univ.filter fun b ↦ a = b ∨ (sideGraph n).Adj a b

theorem mem_closedSideNeighbors {n : ℕ} {a b : Vertex n} :
    b ∈ closedSideNeighbors a ↔ a = b ∨ (sideGraph n).Adj a b := by
  classical
  simp [closedSideNeighbors]

theorem closedSideNeighbors_symm {n : ℕ} {a b : Vertex n} :
    b ∈ closedSideNeighbors a ↔ a ∈ closedSideNeighbors b := by
  rw [mem_closedSideNeighbors, mem_closedSideNeighbors, eq_comm, adj_comm]

theorem card_closedSideNeighbors_le {n : ℕ} (a : Vertex n) :
    (closedSideNeighbors a).card ≤ 9 := by
  let interval (i : ℕ) := Finset.Icc (i - 1) (i + 1)
  let box := (interval a.val.1.val) ×ˢ (interval a.val.2.val)
  have hcard (i : ℕ) : (interval i).card ≤ 3 := by
    change (Finset.Icc (i - 1) (i + 1)).card ≤ 3
    rw [Nat.card_Icc]
    omega
  have hbox : box.card ≤ 9 := by
    change ((interval a.val.1.val) ×ˢ (interval a.val.2.val)).card ≤ 9
    rw [Finset.card_product]
    exact Nat.mul_le_mul (hcard _) (hcard _)
  refine (Finset.card_le_card_of_injOn
    (fun b : Vertex n ↦ (b.val.1.val, b.val.2.val)) ?_ ?_).trans hbox
  · intro b hb
    change b ∈ closedSideNeighbors a at hb
    change (b.val.1.val, b.val.2.val) ∈
      (interval a.val.1.val) ×ˢ (interval a.val.2.val)
    rw [Finset.mem_product]
    change b.val.1.val ∈ Finset.Icc (a.val.1.val - 1) (a.val.1.val + 1) ∧
      b.val.2.val ∈ Finset.Icc (a.val.2.val - 1) (a.val.2.val + 1)
    rw [Finset.mem_Icc, Finset.mem_Icc]
    rcases mem_closedSideNeighbors.mp hb with rfl | h
    · omega
    rcases (show IsSideEdge a b ∨ IsSideEdge b a from h) with h | h <;>
      rcases h with ⟨hstep, hsame⟩ | ⟨hstep, hsame⟩ <;>
      have he := congrArg Fin.val hsame <;> omega
  · intro b _ c _ h
    exact Subtype.ext (Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h)))

private theorem sideWalk_supported_in_neighborhoods {n : ℕ} {a b : Vertex n}
    (w : (contactGraph n).Walk a b) :
    ∃ v : (sideGraph n).Walk a b, ∀ z ∈ v.support,
      ∃ x ∈ w.support, z ∈ closedSideNeighbors x := by
  induction w with
  | nil =>
    refine ⟨Walk.nil, fun z hz ↦ ?_⟩
    obtain rfl := Walk.mem_support_nil_iff.mp hz
    exact ⟨z, (Walk.nil : (contactGraph n).Walk z z).start_mem_support,
      mem_closedSideNeighbors.mpr (Or.inl rfl)⟩
  | @cons a c b hac w ih =>
    obtain ⟨v, hv⟩ := ih
    have ha : a ∈ (Walk.cons hac w).support := (Walk.cons hac w).start_mem_support
    have htail (z : Vertex n) (hz : z ∈ v.support) :
        ∃ x ∈ (Walk.cons hac w).support, z ∈ closedSideNeighbors x := by
      obtain ⟨x, hx, hzx⟩ := hv z hz
      exact ⟨x, List.mem_cons_of_mem _ hx, hzx⟩
    rcases sideRoute_of_contact hac with h | ⟨d, had, hdc⟩
    · refine ⟨Walk.cons h v, fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with hza | hz
      · exact ⟨a, ha, mem_closedSideNeighbors.mpr (Or.inl hza.symm)⟩
      · exact htail z hz
    · refine ⟨Walk.cons had (Walk.cons hdc v), fun z hz ↦ ?_⟩
      rcases List.mem_cons.mp hz with hza | hz
      · exact ⟨a, ha, mem_closedSideNeighbors.mpr (Or.inl hza.symm)⟩
      rcases List.mem_cons.mp hz with hzd | hz
      · exact ⟨a, ha, mem_closedSideNeighbors.mpr (Or.inr (hzd.symm ▸ had))⟩
      · exact htail z hz

private theorem sum_neighborhoodUnion_le {n : ℕ} (f : Vertex n → ℝ)
    (hf : ∀ a, 0 ≤ f a) (s : Finset (Vertex n)) :
    (∑ z ∈ s.biUnion closedSideNeighbors, f z) ≤
      ∑ a ∈ s, ∑ z ∈ closedSideNeighbors a, f z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have hnon := Finset.sum_nonneg
      (s := closedSideNeighbors a ∩ s.biUnion closedSideNeighbors) (fun z _ ↦ hf z)
    calc
      (∑ z ∈ closedSideNeighbors a ∪ s.biUnion closedSideNeighbors, f z) ≤
          (∑ z ∈ closedSideNeighbors a, f z) + ∑ z ∈ s.biUnion closedSideNeighbors, f z := by
        rw [← Finset.sum_union_inter]
        exact le_add_of_nonneg_right hnon
      _ ≤ _ := add_le_add le_rfl ih

private theorem sum_neighborhoodMass_le {n : ℕ} (f : Vertex n → ℝ)
    (hf : ∀ a, 0 ≤ f a) :
    (∑ a, ∑ z ∈ closedSideNeighbors a, f z) ≤ 9 * ∑ z, f z := by
  classical
  have hsum (a : Vertex n) : (∑ z ∈ closedSideNeighbors a, f z) =
      ∑ z, if z ∈ closedSideNeighbors a then f z else 0 := by
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
  calc
    (∑ a, ∑ z ∈ closedSideNeighbors a, f z) =
        ∑ a, ∑ z, if z ∈ closedSideNeighbors a then f z else 0 := by simp_rw [hsum]
    _ = ∑ z, ∑ a, if z ∈ closedSideNeighbors a then f z else 0 := Finset.sum_comm
    _ ≤ _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_le_sum
      intro z _
      have he : (∑ a, if z ∈ closedSideNeighbors a then f z else 0) =
          ∑ a, if a ∈ closedSideNeighbors z then f z else 0 := by
        apply Finset.sum_congr rfl
        intro a _
        by_cases h : z ∈ closedSideNeighbors a
        · simp [h, closedSideNeighbors_symm.mp h]
        · have hz : a ∉ closedSideNeighbors z := fun hz ↦ h (closedSideNeighbors_symm.mpr hz)
          simp [h, hz]
      rw [he, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
        Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_closedSideNeighbors_le z) (hf z)

private theorem exists_contactDensity {n : ℕ} {p : ℝ} (hp : 0 < p) {ω : Vertex n → ℝ}
    (hω : IsAdmissibleDensity ω) :
    ∃ ρ : Vertex n → ℝ, IsContactAdmissibleDensity ρ ∧
      (∑ a, ρ a ^ p) ≤ (9 : ℝ) ^ p * 9 * ∑ a, ω a ^ p := by
  classical
  let mass (a : Vertex n) : ℝ := ∑ z ∈ closedSideNeighbors a, ω z ^ p
  let ρ (a : Vertex n) : ℝ := 9 * mass a ^ p⁻¹
  have hmass (a : Vertex n) : 0 ≤ mass a :=
    Finset.sum_nonneg (fun z _ ↦ Real.rpow_nonneg (hω.1 z) _)
  have hroot (a : Vertex n) : 0 ≤ mass a ^ p⁻¹ := Real.rpow_nonneg (hmass a) _
  have hbound (a : Vertex n) : ∑ z ∈ closedSideNeighbors a, ω z ≤ ρ a := by
    have hpoint (z : Vertex n) (hz : z ∈ closedSideNeighbors a) : ω z ≤ mass a ^ p⁻¹ := by
      have hpz : ω z ^ p ≤ mass a := Finset.single_le_sum
        (fun v _ ↦ Real.rpow_nonneg (hω.1 v) _) hz
      simpa only [Real.rpow_rpow_inv (hω.1 z) hp.ne'] using
        Real.rpow_le_rpow (Real.rpow_nonneg (hω.1 z) _) hpz (inv_nonneg.mpr hp.le)
    calc
      (∑ z ∈ closedSideNeighbors a, ω z) ≤
          ∑ _z ∈ closedSideNeighbors a, mass a ^ p⁻¹ := Finset.sum_le_sum hpoint
      _ ≤ ρ a := by
        rw [Finset.sum_const, nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_closedSideNeighbors_le a)
          (hroot a)
  refine ⟨ρ, ⟨fun a ↦ mul_nonneg (by norm_num) (hroot a), ?_⟩, ?_⟩
  · intro a b ha hb w
    obtain ⟨v, hsub⟩ := sideWalk_supported_in_neighborhoods w
    have hcover : v.support.toFinset ⊆ w.support.toFinset.biUnion closedSideNeighbors := by
      intro z hz
      obtain ⟨x, hx, hzx⟩ := hsub z (List.mem_toFinset.mp hz)
      exact Finset.mem_biUnion.mpr ⟨x, List.mem_toFinset.mpr hx, hzx⟩
    calc
      1 ≤ ∑ z ∈ v.support.toFinset, ω z := hω.2 a b ha hb v
      _ ≤ ∑ z ∈ w.support.toFinset.biUnion closedSideNeighbors, ω z :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover (fun z _ _ ↦ hω.1 z)
      _ ≤ ∑ x ∈ w.support.toFinset, ∑ z ∈ closedSideNeighbors x, ω z :=
        sum_neighborhoodUnion_le ω hω.1 _
      _ ≤ ∑ x ∈ w.support.toFinset, ρ x := Finset.sum_le_sum (fun x _ ↦ hbound x)
  · calc
      (∑ a, ρ a ^ p) = (9 : ℝ) ^ p * ∑ a, mass a := by
        simp only [ρ, Real.mul_rpow (by norm_num : (0 : ℝ) ≤ 9) (hroot _),
          Real.rpow_inv_rpow (hmass _) hp.ne', Finset.mul_sum]
      _ ≤ (9 : ℝ) ^ p * (9 * ∑ a, ω a ^ p) := mul_le_mul_of_nonneg_left
        (sum_neighborhoodMass_le (fun z ↦ ω z ^ p) (fun z ↦ Real.rpow_nonneg (hω.1 z) _))
        (Real.rpow_nonneg (by norm_num) _)
      _ = _ := by rw [mul_assoc]

/-- The corner-contact crossing modulus has a uniform comparison with the
side-graph modulus. The factor uses a bound of nine on closed neighborhoods. -/
theorem contactCrossingModulus_le_side {n : ℕ} {p : ℝ} (hp : 0 < p) :
    contactCrossingModulus n p ≤ (9 : ℝ) ^ p * 9 * crossingModulus n p := by
  classical
  have hconst : IsAdmissibleDensity (fun _ : Vertex n ↦ 1) := by
    refine ⟨fun _ ↦ zero_le_one, ?_⟩
    intro a b _ _ w
    exact Finset.single_le_sum (fun _ _ ↦ zero_le_one)
      (List.mem_toFinset.mpr w.start_mem_support)
  have hfactor : 0 < (9 : ℝ) ^ p * 9 := by positivity
  rw [← div_le_iff₀' hfactor, crossingModulus]
  refine le_csInf ⟨_, fun _ ↦ 1, hconst, rfl⟩ ?_
  rintro _ ⟨ω, hω, rfl⟩
  obtain ⟨ρ, hρ, hsum⟩ := exists_contactDensity hp hω
  apply (div_le_iff₀' hfactor).mpr
  refine le_trans (csInf_le ⟨0, ?_⟩ ⟨ρ, hρ, rfl⟩) hsum
  rintro _ ⟨f, hf, rfl⟩
  exact Finset.sum_nonneg (fun a _ ↦ Real.rpow_nonneg (hf.1 a) _)

theorem contactCrossingModulus_le_capacity {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 0 < p) :
    contactCrossingModulus n p ≤ ((9 : ℝ) ^ p * 9 * 2) * oppositeColumnCapacity n p := by
  calc
    contactCrossingModulus n p ≤ (9 : ℝ) ^ p * 9 * crossingModulus n p :=
      contactCrossingModulus_le_side hp
    _ ≤ (9 : ℝ) ^ p * 9 * (2 * oppositeColumnCapacity n p) :=
      mul_le_mul_of_nonneg_left (crossingModulus_le_two_mul_capacity hn hp) (by positivity)
    _ = _ := by simp only [mul_assoc]

/-- A uniform modulus lower bound gives the uniform capacity bound used
in the network proof. The hypothesis concerns the graph of all contacts. -/
theorem uniform_capacity_of_uniform_contact_modulus {p : ℝ} (hp : 0 < p)
    (hmod : ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ contactCrossingModulus n p) :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 0 < n → c ≤ oppositeColumnCapacity n p := by
  obtain ⟨c, hc, hmod⟩ := hmod
  let C : ℝ := (9 : ℝ) ^ p * 9 * 2
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨c / C, div_pos hc hC, fun n hn ↦ ?_⟩
  apply (div_le_iff₀' hC).mpr
  exact (hmod n hn).trans (contactCrossingModulus_le_capacity hn hp)

/-- Counting edge endpoints costs at most eighteen times the corresponding
vertex sum. The bound also applies to a chosen collection of edges and any
vertex set containing both endpoints of all those edges. -/
theorem sum_edge_endpoints_le {n : ℕ} (t : Finset (Vertex n × Vertex n)) (ht : t ⊆ edges n)
    (s : Finset (Vertex n)) (hs : ∀ e ∈ t, e.1 ∈ s ∧ e.2 ∈ s)
    (f : Vertex n → ℝ) (hf : ∀ a ∈ s, 0 ≤ f a) :
    (∑ e ∈ t, (f e.1 + f e.2)) ≤ 18 * ∑ a ∈ s, f a := by
  classical
  have hl (a : Vertex n) : (t.filter (fun e ↦ e.1 = a)).card ≤ 9 := by
    refine (Finset.card_le_card_of_injOn Prod.snd
      (t := closedSideNeighbors a) ?_ ?_).trans (card_closedSideNeighbors_le a)
    · intro e he
      obtain ⟨het, hea⟩ := Finset.mem_filter.mp he
      have h : IsSideEdge e.1 e.2 := (Finset.mem_filter.mp (ht het)).2
      exact mem_closedSideNeighbors.mpr (Or.inr (Or.inl (hea ▸ h)))
    · intro e he g hg h
      exact Prod.ext ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hg).2.symm) h
  have hr (a : Vertex n) : (t.filter (fun e ↦ e.2 = a)).card ≤ 9 := by
    refine (Finset.card_le_card_of_injOn Prod.fst
      (t := closedSideNeighbors a) ?_ ?_).trans (card_closedSideNeighbors_le a)
    · intro e he
      obtain ⟨het, hea⟩ := Finset.mem_filter.mp he
      have h : IsSideEdge e.1 e.2 := (Finset.mem_filter.mp (ht het)).2
      exact mem_closedSideNeighbors.mpr (Or.inr (Or.inr (hea ▸ h)))
    · intro e he g hg h
      exact Prod.ext h ((Finset.mem_filter.mp he).2.trans (Finset.mem_filter.mp hg).2.symm)
  have hsum (π : Vertex n × Vertex n → Vertex n) (hπ : ∀ e ∈ t, π e ∈ s)
      (hcard : ∀ a, (t.filter (fun e ↦ π e = a)).card ≤ 9) :
      (∑ e ∈ t, f (π e)) ≤ 9 * ∑ a ∈ s, f a := by
    rw [← Finset.sum_fiberwise_of_maps_to hπ, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro a ha
    have he : (∑ e ∈ t.filter (fun e ↦ π e = a), f (π e)) =
        ∑ _e ∈ t.filter (fun e ↦ π e = a), f a :=
      Finset.sum_congr rfl fun e he ↦ congrArg f (Finset.mem_filter.mp he).2
    rw [he, Finset.sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard a) (hf a ha)
  calc
    (∑ e ∈ t, (f e.1 + f e.2)) = (∑ e ∈ t, f e.1) + ∑ e ∈ t, f e.2 :=
      Finset.sum_add_distrib
    _ ≤ 9 * (∑ a ∈ s, f a) + 9 * (∑ a ∈ s, f a) :=
      add_le_add (hsum Prod.fst (fun e he ↦ (hs e he).1) hl)
        (hsum Prod.snd (fun e he ↦ (hs e he).2) hr)
    _ = _ := by ring

end AttainmentCarpet
