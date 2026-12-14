module

public import AttainmentCarpet.SeamCurrents
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Route a current along a chain of retained blocks

A route consists of local two-port currents and seam connectors. No
unordered pair of blocks is used twice. This gives exact additivity of
the costs, and the common side laws give telescoping charges.
-/

public section

open Function Set
open scoped BigOperators

namespace AttainmentCarpet

/-- A route leg stays in one block or crosses a common interface. -/
inductive BlockLeg {k : ℕ} : Vertex k → SquareSide → Vertex k → SquareSide → Prop
  | inside {a : Vertex k} {s t : SquareSide} (hne : s ≠ t) : BlockLeg a s a t
  | across {a b : Vertex k} {s t : SquareSide} (h : JoinedPorts a s b t) : BlockLeg a s b t

private theorem exists_blockRoutedCurrent_with_legs {k m : ℕ} {ι : Type*} [Fintype ι]
    (a b : ι → Vertex k) (s t : ι → SquareSide) (hleg : ∀ i, BlockLeg (a i) (s i) (b i) (t i))
    (hd : ∀ i j, i ≠ j → (a i, b i) ≠ (a j, b j) ∧ (a i, b i) ≠ (b j, a j))
    (W : SquareSide → Vertex m → ℝ)
    (hW : ∀ side, IsPortProbability side.Contains (W side))
    (hM : ∀ side z, W side.mirror (horizontalMirror z) = W side z)
    (hD : ∀ side z, W side.diagonal (diagonalReflection z) = W side z)
    {q C : ℝ} (hq : 1 ≤ q) (hflows : ∀ s t, s ≠ t → HasSideFlow W q C s t) :
    ∃ J : Vertex (k + m) × Vertex (k + m) → ℝ,
      (∀ z, vertexCharge J z = ∑ i, (subcellWeight (b i) (W (t i)) z -
        subcellWeight (a i) (W (s i)) z)) ∧
      (∑ e ∈ edges (k + m), |J e| ^ q) ≤ ∑ i, (if a i = b i then C else 1) ∧
      (∀ e, J e ≠ 0 → ∃ i, (e.1 ∈ range (subcellVertex (m := m) (a i)) ∧
        e.2 ∈ range (subcellVertex (m := m) (b i))) ∨
        (e.1 ∈ range (subcellVertex (m := m) (b i)) ∧ e.2 ∈ range (subcellVertex (m := m) (a i)))) ∧
      ∃ K : ι → Vertex (k + m) × Vertex (k + m) → ℝ,
        (∀ e, J e = ∑ i, K i e) ∧ (∀ i, SupportedBetween (m := m) (a i) (b i) (K i)) ∧
        ∀ i z, vertexCharge (K i) z = subcellWeight (b i) (W (t i)) z -
          subcellWeight (a i) (W (s i)) z := by
  classical
  have hlegJ (a b : Vertex k) (s t : SquareSide) (h : BlockLeg a s b t) :
      ∃ J : Vertex (k + m) × Vertex (k + m) → ℝ,
        (∀ z, vertexCharge J z = subcellWeight b (W t) z - subcellWeight a (W s) z) ∧
        (∑ e ∈ edges (k + m), |J e| ^ q) ≤ (if a = b then C else 1) ∧
        SupportedBetween (m := m) a b J := by
    cases h with
    | inside hne =>
      simpa only [ite_true] using
        (hflows _ _ hne).exists_subcellCurrent a (zero_lt_one.trans_le hq)
    | across h =>
      simpa only [ite_eq_right h.ne] using h.exists_current W hW hM hD hq
  choose J hcharge hcost hsupport using fun i ↦ hlegJ (a i) (b i) (s i) (t i) (hleg i)
  refine ⟨fun e ↦ ∑ i, J i e, fun z ↦ ?_, ?_, ?_, ⟨J, fun _ ↦ rfl, hsupport, hcharge⟩⟩
  · rw [vertexCharge_sum_currents]
    exact Finset.sum_congr rfl fun i _ ↦ hcharge i z
  · rw [current_cost_sum_of_disjoint_support _ _ (zero_lt_one.trans_le hq)]
    · exact Finset.sum_le_sum fun i _ ↦ hcost i
    · intro i _ j _ hij e _
      exact (hsupport i).disjoint (hsupport j) (hd i j hij).1 (hd i j hij).2 e
  · intro e he
    by_contra h
    apply he
    exact Finset.sum_eq_zero fun i _ ↦ by_contra fun hn ↦ h ⟨i, hsupport i e hn⟩

theorem exists_blockRoutedCurrent {k m : ℕ} {ι : Type*} [Fintype ι]
    (a b : ι → Vertex k) (s t : ι → SquareSide) (hleg : ∀ i, BlockLeg (a i) (s i) (b i) (t i))
    (hd : ∀ i j, i ≠ j → (a i, b i) ≠ (a j, b j) ∧ (a i, b i) ≠ (b j, a j))
    (W : SquareSide → Vertex m → ℝ)
    (hW : ∀ side, IsPortProbability side.Contains (W side))
    (hM : ∀ side z, W side.mirror (horizontalMirror z) = W side z)
    (hD : ∀ side z, W side.diagonal (diagonalReflection z) = W side z)
    {q C : ℝ} (hq : 1 ≤ q) (hflows : ∀ s t, s ≠ t → HasSideFlow W q C s t) :
    ∃ J : Vertex (k + m) × Vertex (k + m) → ℝ,
      (∀ z, vertexCharge J z = ∑ i, (subcellWeight (b i) (W (t i)) z -
        subcellWeight (a i) (W (s i)) z)) ∧
      (∑ e ∈ edges (k + m), |J e| ^ q) ≤ ∑ i, (if a i = b i then C else 1) ∧
      ∀ e, J e ≠ 0 → ∃ i, (e.1 ∈ range (subcellVertex (m := m) (a i)) ∧
        e.2 ∈ range (subcellVertex (m := m) (b i))) ∨
        (e.1 ∈ range (subcellVertex (m := m) (b i)) ∧ e.2 ∈ range (subcellVertex (m := m) (a i))) := by
  obtain ⟨J, hc, hq', hs, _⟩ :=
    exists_blockRoutedCurrent_with_legs a b s t hleg hd W hW hM hD hq hflows
  exact ⟨J, hc, hq', hs⟩

theorem exists_chainCurrent {k m l : ℕ} (a : Fin (l + 1) ↪ Vertex k)
    (s t : Fin (l + 1) → SquareSide) (hst : ∀ i, s i ≠ t i)
    (hjoin : ∀ i : Fin l, JoinedPorts (a i.castSucc) (t i.castSucc) (a i.succ) (s i.succ))
    (W : SquareSide → Vertex m → ℝ)
    (hW : ∀ side, IsPortProbability side.Contains (W side))
    (hM : ∀ side z, W side.mirror (horizontalMirror z) = W side z)
    (hD : ∀ side z, W side.diagonal (diagonalReflection z) = W side z)
    {q C : ℝ} (hq : 1 ≤ q) (hflows : ∀ s t, s ≠ t → HasSideFlow W q C s t) :
    ∃ J : Vertex (k + m) × Vertex (k + m) → ℝ,
      (∀ z, vertexCharge J z = subcellWeight (a (Fin.last l)) (W (t (Fin.last l))) z -
        subcellWeight (a 0) (W (s 0)) z) ∧
      (∑ e ∈ edges (k + m), |J e| ^ q) ≤ (l + 1 : ℝ) * C + l ∧
      ∀ e, J e ≠ 0 → ∃ i j : Fin (l + 1), e.1 ∈ range (subcellVertex (m := m) (a i)) ∧
        e.2 ∈ range (subcellVertex (m := m) (a j)) := by
  let a₀ : Fin (l + 1) ⊕ Fin l → Vertex k := Sum.elim a fun i ↦ a i.castSucc
  let a₁ : Fin (l + 1) ⊕ Fin l → Vertex k := Sum.elim a fun i ↦ a i.succ
  let s₀ : Fin (l + 1) ⊕ Fin l → SquareSide := Sum.elim s fun i ↦ t i.castSucc
  let t₁ : Fin (l + 1) ⊕ Fin l → SquareSide := Sum.elim t fun i ↦ s i.succ
  have hleg : ∀ i, BlockLeg (a₀ i) (s₀ i) (a₁ i) (t₁ i) := by
    rintro (i | i)
    · exact .inside (hst i)
    · exact .across (hjoin i)
  have hstep {i j : Fin (l + 1)} (he : a i = a j) : i.val = j.val :=
    congrArg Fin.val (a.injective he)
  have hd : ∀ i j, i ≠ j → (a₀ i, a₁ i) ≠ (a₀ j, a₁ j) ∧ (a₀ i, a₁ i) ≠ (a₁ j, a₀ j) := by
    rintro (i | i) (j | j) hij <;> constructor <;> intro he
    all_goals
      have h₀ := hstep (congrArg Prod.fst he)
      have h₁ := hstep (congrArg Prod.snd he)
      try simp only [Fin.val_castSucc, Fin.val_succ] at h₀ h₁
    all_goals first | omega | exact hij (congrArg _ (Fin.ext h₀))
  obtain ⟨J, hcharge, hcost, hs⟩ :=
    exists_blockRoutedCurrent a₀ a₁ s₀ t₁ hleg hd W hW hM hD hq hflows
  refine ⟨J, fun z ↦ ?_, ?_, fun e he ↦ ?_⟩
  · let A (i : Fin (l + 1)) := subcellWeight (a i) (W (s i)) z
    let B (i : Fin (l + 1)) := subcellWeight (a i) (W (t i)) z
    rw [hcharge, Fintype.sum_sum_type]
    change (∑ i : Fin (l + 1), (B i - A i)) + (∑ i : Fin l, (A i.succ - B i.castSucc)) =
      B (Fin.last l) - A 0
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Fin.sum_univ_succ A, Fin.sum_univ_castSucc B]
    ring
  · have hne (i : Fin l) : a i.castSucc ≠ a i.succ := (hjoin i).ne
    apply hcost.trans_eq
    rw [Fintype.sum_sum_type]
    simp [a₀, a₁, hne, add_mul, add_comm]
  · obtain ⟨i, hi⟩ := hs e he
    rcases i with i | i
    · exact ⟨i, i, hi.elim id id⟩
    · rcases hi with hi | hi
      · exact ⟨i.castSucc, i.succ, hi⟩
      · exact ⟨i.succ, i.castSucc, hi⟩

theorem exists_cycleCurrent_with_legs {k m : ℕ} {ι : Type*} [Fintype ι] (a : ι ↪ Vertex k)
    (next : ι ≃ ι) (hnext : ∀ i, next i ≠ i) (hnext₂ : ∀ i, next (next i) ≠ i)
    (s t : ι → SquareSide) (hst : ∀ i, s i ≠ t i)
    (hjoin : ∀ i, JoinedPorts (a i) (t i) (a (next i)) (s (next i)))
    (W : SquareSide → Vertex m → ℝ)
    (hW : ∀ side, IsPortProbability side.Contains (W side))
    (hM : ∀ side z, W side.mirror (horizontalMirror z) = W side z)
    (hD : ∀ side z, W side.diagonal (diagonalReflection z) = W side z)
    {q C : ℝ} (hq : 1 ≤ q) (hflows : ∀ s t, s ≠ t → HasSideFlow W q C s t) :
    ∃ J : Vertex (k + m) × Vertex (k + m) → ℝ,
      (∀ z, vertexCharge J z = 0) ∧
      (∑ e ∈ edges (k + m), |J e| ^ q) ≤ (Fintype.card ι : ℝ) * (C + 1) ∧
      (∀ e, J e ≠ 0 → ∃ i j : ι, e.1 ∈ range (subcellVertex (m := m) (a i)) ∧
        e.2 ∈ range (subcellVertex (m := m) (a j))) ∧
      ∃ Jcell Jseam : ι → Vertex (k + m) × Vertex (k + m) → ℝ,
        (∀ e, J e = (∑ i, Jcell i e) + ∑ i, Jseam i e) ∧
        (∀ i, SupportedBetween (m := m) (a i) (a i) (Jcell i)) ∧
        (∀ i, SupportedBetween (m := m) (a i) (a (next i)) (Jseam i)) ∧
        ∀ i z, vertexCharge (Jseam i) z = subcellWeight (a (next i)) (W (s (next i))) z -
          subcellWeight (a i) (W (t i)) z := by
  let a₀ : ι ⊕ ι → Vertex k := Sum.elim a a
  let a₁ : ι ⊕ ι → Vertex k := Sum.elim a (a ∘ next)
  let s₀ : ι ⊕ ι → SquareSide := Sum.elim s t
  let t₁ : ι ⊕ ι → SquareSide := Sum.elim t (s ∘ next)
  have hleg : ∀ i, BlockLeg (a₀ i) (s₀ i) (a₁ i) (t₁ i) := by
    rintro (i | i)
    · exact .inside (hst i)
    · exact .across (hjoin i)
  have hne (i : ι) : a i ≠ a (next i) := fun he ↦ hnext i (a.injective he).symm
  have hd : ∀ i j, i ≠ j → (a₀ i, a₁ i) ≠ (a₀ j, a₁ j) ∧ (a₀ i, a₁ i) ≠ (a₁ j, a₀ j) := by
    rintro (i | i) (j | j) hij <;> constructor <;> intro he
    · exact hij (congrArg _ (a.injective (congrArg Prod.fst he)))
    · exact hij (congrArg _ (a.injective (congrArg Prod.fst he)))
    · exact hne j ((congrArg Prod.fst he).symm.trans (congrArg Prod.snd he))
    · exact hne j ((congrArg Prod.snd he).symm.trans (congrArg Prod.fst he))
    · exact hne i ((congrArg Prod.fst he).trans (congrArg Prod.snd he).symm)
    · exact hne i ((congrArg Prod.fst he).trans (congrArg Prod.snd he).symm)
    · exact hij (congrArg _ (a.injective (congrArg Prod.fst he)))
    · have h₀ : i = next j := a.injective (congrArg Prod.fst he)
      have h₁ : next i = j := a.injective (congrArg Prod.snd he)
      exact hnext₂ i ((congrArg next h₁).trans h₀.symm)
  obtain ⟨J, hcharge, hcost, hs, K, hsum, hsupport, hlegcharge⟩ :=
    exists_blockRoutedCurrent_with_legs a₀ a₁ s₀ t₁ hleg hd W hW hM hD hq hflows
  refine ⟨J, fun z ↦ ?_, ?_, fun e he ↦ ?_, ?_⟩
  · let A (i : ι) := subcellWeight (a i) (W (s i)) z
    let B (i : ι) := subcellWeight (a i) (W (t i)) z
    rw [hcharge, Fintype.sum_sum_type]
    change (∑ i : ι, (B i - A i)) + (∑ i : ι, (A (next i) - B i)) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, next.sum_comp A]
    ring
  · apply hcost.trans_eq
    rw [Fintype.sum_sum_type]
    simp [a₀, a₁, hne, mul_add]
  · obtain ⟨i, hi⟩ := hs e he
    rcases i with i | i
    · exact ⟨i, i, hi.elim id id⟩
    · rcases hi with hi | hi
      · exact ⟨i, next i, hi⟩
      · exact ⟨next i, i, hi⟩
  · refine ⟨K ∘ Sum.inl, K ∘ Sum.inr, fun e ↦ ?_, fun i ↦ hsupport (.inl i),
      fun i ↦ hsupport (.inr i), fun i z ↦ hlegcharge (.inr i) z⟩
    rw [hsum e, Fintype.sum_sum_type]
    rfl

theorem exists_cycleCurrent {k m : ℕ} {ι : Type*} [Fintype ι] (a : ι ↪ Vertex k)
    (next : ι ≃ ι) (hnext : ∀ i, next i ≠ i) (hnext₂ : ∀ i, next (next i) ≠ i)
    (s t : ι → SquareSide) (hst : ∀ i, s i ≠ t i)
    (hjoin : ∀ i, JoinedPorts (a i) (t i) (a (next i)) (s (next i)))
    (W : SquareSide → Vertex m → ℝ)
    (hW : ∀ side, IsPortProbability side.Contains (W side))
    (hM : ∀ side z, W side.mirror (horizontalMirror z) = W side z)
    (hD : ∀ side z, W side.diagonal (diagonalReflection z) = W side z)
    {q C : ℝ} (hq : 1 ≤ q) (hflows : ∀ s t, s ≠ t → HasSideFlow W q C s t) :
    ∃ J : Vertex (k + m) × Vertex (k + m) → ℝ,
      (∀ z, vertexCharge J z = 0) ∧
      (∑ e ∈ edges (k + m), |J e| ^ q) ≤ (Fintype.card ι : ℝ) * (C + 1) ∧
      ∀ e, J e ≠ 0 → ∃ i j : ι, e.1 ∈ range (subcellVertex (m := m) (a i)) ∧
        e.2 ∈ range (subcellVertex (m := m) (a j)) := by
  obtain ⟨J, hJ, hcost, hs, _⟩ :=
    exists_cycleCurrent_with_legs a next hnext hnext₂ s t hst hjoin W hW hM hD hq hflows
  exact ⟨J, hJ, hcost, hs⟩

end AttainmentCarpet
