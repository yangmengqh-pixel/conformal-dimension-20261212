module

public import AttainmentCarpet.CellCounting
public import AttainmentCarpet.SubcellIncidence
public import AttainmentCarpet.CornerSeams

/-!
# Products of block weights and adjacent addresses

At a carry, the last digits of the two neighboring indices are the two
extreme digits. Reflections preserve the letter weight. Thus each
coordinate can cost a comparison factor at only one block position.
-/

public section

open Finset
open scoped BigOperators

namespace AttainmentCarpet

/-- A retained vertex after `k` blocks of `n` ternary digits. -/
abbrev BlockVertex (n k : ℕ) := Vertex (k * n)

/-- Appending one block identifies parent-letter pairs with the next level. -/
@[expose] noncomputable def blockChildEquiv (n k : ℕ) :
    BlockVertex n k × Vertex n ≃ BlockVertex n (k + 1) :=
  (subcellVertexEquiv (k * n) n).trans (vertexDepthEquiv (Nat.succ_mul k n).symm)

theorem gridIndex_blockChildEquiv {n k : ℕ} (a : BlockVertex n k) (b : Vertex n) (j : Fin 2) :
    gridIndex (blockChildEquiv n k (a,b)) j = 3 ^ n * gridIndex a j + gridIndex b j := by
  simp only [blockChildEquiv, Equiv.trans_apply, gridIndex_vertexDepthEquiv, subcellVertexEquiv_apply,
    gridIndex_subcellVertex]

theorem gridCell_blockChild_subset {n k : ℕ} (a : BlockVertex n k) (b : Vertex n) :
    gridCellInCarpet (blockChildEquiv n k (a,b)) ⊆ gridCellInCarpet a := by
  change gridCellInCarpet (vertexDepthEquiv (Nat.succ_mul k n).symm (subcellVertex a b)) ⊆ gridCellInCarpet a
  have h {m : ℕ} (e : k * n + n = m) : gridCellInCarpet (vertexDepthEquiv e (subcellVertex a b)) =
      gridCellInCarpet (subcellVertex a b) := by subst m; rfl
  rw [h, ← range_gridMapOnCarpet, ← range_gridMapOnCarpet]
  rintro _ ⟨x,rfl⟩
  exact ⟨gridMapOnCarpet b x,Subtype.ext (gridMap_subcellVertex a b x.val).symm⟩

private theorem gridIndex_lt_width {n : ℕ} (a : Vertex n) (j : Fin 2) :
    gridIndex a j < 3 ^ n := by
  fin_cases j
  · exact a.val.1.isLt
  · exact a.val.2.isLt

@[expose] noncomputable def blockWeight {n : ℕ} (r : Vertex n → ℝ) :
    (k : ℕ) → BlockVertex n k → ℝ
  | 0, _ => 1
  | k + 1, a =>
    let b := (blockChildEquiv n k).symm a
    blockWeight r k b.1 * r b.2

theorem blockWeight_child {n k : ℕ} (r : Vertex n → ℝ) (a : BlockVertex n k) (b : Vertex n) :
    blockWeight r (k+1) (blockChildEquiv n k (a,b)) = blockWeight r k a * r b := by
  simp only [blockWeight, Equiv.symm_apply_apply]

theorem blockWeight_bounds {n : ℕ} {r : Vertex n → ℝ} {a b : ℝ} (ha : 0 < a)
    (hr : ∀ i, a ≤ r i ∧ r i ≤ b) (k : ℕ) (u : BlockVertex n k) :
    a ^ k ≤ blockWeight r k u ∧ blockWeight r k u ≤ b ^ k := by
  induction k with
  | zero => simp [blockWeight]
  | succ k ih =>
    obtain ⟨⟨U,i⟩,rfl⟩ := (blockChildEquiv n k).surjective u
    rw [blockWeight_child, pow_succ, pow_succ]
    have hpos : 0 ≤ blockWeight r k U := (pow_nonneg ha.le _).trans (ih U).1
    have hi := hr i
    exact ⟨mul_le_mul (ih U).1 hi.1 ha.le hpos, mul_le_mul (ih U).2 hi.2 (ha.le.trans hi.1)
      (hpos.trans (ih U).2)⟩

private theorem near_split_coordinates {B x y a b : ℕ} (ha : a < B) (hb : b < B)
    (h : B*x+a ≤ B*y+b+1 ∧ B*y+b ≤ B*x+a+1) :
    (x ≤ y+1 ∧ y ≤ x+1) ∧
    (B*x+a = B*y+b → x=y ∧ a=b) ∧
    (x≠y → (a+1=B ∧ b=0) ∨ (b+1=B ∧ a=0)) := by
  have hxy : x ≤ y+1 := by
    by_contra! hlt
    have hh := Nat.mul_le_mul_left B (show y + 2 ≤ x by omega)
    rw [Nat.mul_add, Nat.mul_two] at hh
    omega
  have hyx : y ≤ x+1 := by
    by_contra! hlt
    have hh := Nat.mul_le_mul_left B (show x + 2 ≤ y by omega)
    rw [Nat.mul_add, Nat.mul_two] at hh
    omega
  have hstep : x≠y → (x=y+1 ∨ y=x+1) := by omega
  have hab : x≠y → (a+1=B ∧ b=0) ∨ (b+1=B ∧ a=0) := by
    intro hn
    rcases hstep hn with hx | hy
    · right
      rw [hx,Nat.mul_add,Nat.mul_one] at h
      omega
    · left
      rw [hy,Nat.mul_add,Nat.mul_one] at h
      omega
  refine ⟨⟨hxy,hyx⟩,fun he ↦ ?_,hab⟩
  have he' : x = y := by
    by_contra hn
    rcases hstep hn with hx | hy
    · rw [hx,Nat.mul_add,Nat.mul_one] at he
      omega
    · rw [hy,Nat.mul_add,Nat.mul_one] at he
      omega
  rw [he'] at he
  exact ⟨he',Nat.add_left_cancel he⟩

private def coordDifference {n : ℕ} (a b : Vertex n) (j : Fin 2) : ℕ :=
  if gridIndex a j = gridIndex b j then 0 else 1

private def differenceCount {n : ℕ} (a b : Vertex n) : ℕ :=
  coordDifference a b 0 + coordDifference a b 1

theorem blockWeight_le_of_closeIndices {n : ℕ} {r : Vertex n → ℝ} {a b : ℝ} (ha : 0 < a)
    (hr : ∀ i, a ≤ r i ∧ r i ≤ b) (hab : a ≤ b)
    (hH : ∀ i, r (horizontalMirror i) = r i) (hV : ∀ i, r (verticalMirror i) = r i)
    {k : ℕ} {u v : BlockVertex n k}
    (huv : ∀ j, gridIndex u j ≤ gridIndex v j + 1 ∧ gridIndex v j ≤ gridIndex u j + 1) :
    blockWeight r k u ≤ (b / a)^2 * blockWeight r k v := by
  let C := b / a
  have hC : 1 ≤ C := (one_le_div₀ ha).mpr hab
  have hc : 0 ≤ C := zero_le_one.trans hC
  have hstrong (j : ℕ) (u v : BlockVertex n j)
      (huv : ∀ i, gridIndex u i ≤ gridIndex v i + 1 ∧ gridIndex v i ≤ gridIndex u i + 1) :
      blockWeight r j u ≤ C ^ differenceCount u v * blockWeight r j v := by
    induction j with
    | zero =>
      simpa only [blockWeight, mul_one] using one_le_pow₀ hC
    | succ k ih =>
      obtain ⟨⟨U,i⟩,rfl⟩ := (blockChildEquiv n k).surjective u
      obtain ⟨⟨V,l⟩,rfl⟩ := (blockChildEquiv n k).surjective v
      let u := blockChildEquiv n k (U,i)
      let v := blockChildEquiv n k (V,l)
      have hd (j : Fin 2) := near_split_coordinates (gridIndex_lt_width i j) (gridIndex_lt_width l j)
        (by simpa only [gridIndex_blockChildEquiv] using huv j)
      have hc₁ (j : Fin 2) : coordDifference U V j ≤ coordDifference u v j := by
        by_cases h : gridIndex u j = gridIndex v j
        · have he := ((hd j).2.1 (by simpa only [u,v,gridIndex_blockChildEquiv] using h)).1
          simp [coordDifference,h,he]
        · simp only [coordDifference,ite_eq_right h]
          split_ifs <;> omega
      have hcount : differenceCount U V ≤ differenceCount u v := Nat.add_le_add (hc₁ 0) (hc₁ 1)
      have hR := ih U V (fun j ↦ (hd j).1)
      have hRV : 0 ≤ blockWeight r k V := (pow_nonneg ha.le _).trans (blockWeight_bounds ha hr k V).1
      have hi : 0 ≤ r i := ha.le.trans (hr _).1
      have hl : 0 ≤ r l := ha.le.trans (hr _).1
      have hdigit : r i ≤ C * r l := by
        have hca : C * a = b := div_mul_cancel₀ _ ha.ne'
        exact (hr i).2.trans (hca ▸ mul_le_mul_of_nonneg_left (hr l).1 hc)
      rw [blockWeight_child, blockWeight_child]
      change _ ≤ C ^ differenceCount u v * _
      by_cases he : differenceCount U V = differenceCount u v
      · have hk (j : Fin 2) : coordDifference U V j = coordDifference u v j := by
          have h₀ := hc₁ 0
          have h₁ := hc₁ 1
          change coordDifference U V 0 + coordDifference U V 1 =
            coordDifference u v 0 + coordDifference u v 1 at he
          fin_cases j
          · change coordDifference U V 0 = coordDifference u v 0
            omega
          · change coordDifference U V 1 = coordDifference u v 1
            omega
        have hdigit' (j : Fin 2) :
            gridIndex i j = (if gridIndex U j = gridIndex V j then gridIndex l j else 3 ^ n - (gridIndex l j + 1)) := by
          by_cases h : gridIndex U j = gridIndex V j
          · have h' : gridIndex u j = gridIndex v j := by
              have hh := hk j
              simp only [coordDifference, ite_eq_left h] at hh
              by_contra hn
              rw [ite_eq_right hn] at hh
              omega
            exact (ite_eq_left h).symm ▸ ((hd j).2.1 (by simpa only [u,v,gridIndex_blockChildEquiv] using h')).2
          · rw [ite_eq_right h]
            rcases (hd j).2.2 h with h₀ | h₁ <;> omega
        let i₀ := if gridIndex U 0 = gridIndex V 0 then l else horizontalMirror l
        let i₁ := if gridIndex U 1 = gridIndex V 1 then i₀ else verticalMirror i₀
        have hm₀ : gridIndex i₀ 0 = gridIndex i 0 := by
          have hh := hdigit' 0
          by_cases h : gridIndex U 0 = gridIndex V 0
          · simpa only [i₀,ite_eq_left h] using hh.symm
          · dsimp only [i₀]
            rw [ite_eq_right h]
            change (horizontalMirror l).val.1.val = gridIndex i 0
            rw [show (horizontalMirror l).val.1.val = 3 ^ n - (gridIndex l 0 + 1) from Fin.val_rev _]
            simpa only [ite_eq_right h] using hh.symm
        have hm₁ : gridIndex i₀ 1 = gridIndex l 1 := by unfold i₀; split_ifs <;> rfl
        have hi₀ : r i₀ = r l := by unfold i₀; split_ifs <;> simp only [hH]
        have hi₁ : r i₁ = r i₀ := by unfold i₁; split_ifs <;> simp only [hV]
        have hf₀ : gridIndex i₁ 0 = gridIndex i 0 := by
          unfold i₁
          split_ifs <;> simpa only [gridIndex_verticalMirror_zero] using hm₀
        have hf₁ : gridIndex i₁ 1 = gridIndex i 1 := by
          unfold i₁
          by_cases h : gridIndex U 1 = gridIndex V 1
          · simpa only [ite_eq_left h,hm₁] using (hdigit' 1).symm
          · simpa only [ite_eq_right h,gridIndex_verticalMirror_one,hm₁] using (hdigit' 1).symm
        have hident : i₁ = i := Subtype.ext (Prod.ext (Fin.ext hf₀) (Fin.ext hf₁))
        have hrl : r i = r l := hident ▸ hi₁.trans hi₀
        rw [hrl, ← mul_assoc, ← he]
        exact mul_le_mul_of_nonneg_right hR hl
      · have hlt : differenceCount U V + 1 ≤ differenceCount u v := by omega
        calc
          _ ≤ (C ^ differenceCount U V * blockWeight r k V) * (C * r l) :=
            mul_le_mul hR hdigit hi (mul_nonneg (pow_nonneg hc _) hRV)
          _ = C ^ (differenceCount U V + 1) * (blockWeight r k V * r l) := by rw [pow_succ]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hlt) (mul_nonneg hRV hl)
  have hc₂ : differenceCount u v ≤ 2 := by
    unfold differenceCount coordDifference
    split_ifs <;> omega
  exact (hstrong k u v huv).trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC hc₂)
    ((pow_nonneg ha.le _).trans (blockWeight_bounds ha hr k v).1))

end AttainmentCarpet
