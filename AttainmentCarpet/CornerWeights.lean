module

public import AttainmentCarpet.CornerSeams
public import AttainmentCarpet.PositiveCellWeights

/-!
# Symmetric weights from small crossing energy

The corner parameters have small aggregate oscillation when the crossing
energy is small. Summing the local energies over reflections produces
positive weights symmetric across both coordinate midlines.
-/

public section

open Finset Set
open scoped BigOperators

namespace AttainmentCarpet

/-- Sum the local energies that control the corner parameters and their reflected copies. -/
@[expose] noncomputable def symmetricCornerEnergy {n : ℕ} (p : ℝ) (H : Vertex n → ℝ)
    (a : Vertex n) : ℝ :=
  let v (b : Vertex n) := edgeEnergyOn p H (cornerEnergyEdges b) +
    edgeEnergyOn p H (cornerEnergyEdges (diagonalReflection b))
  v a + v (horizontalMirror a) + v (verticalMirror a) + v (horizontalMirror (verticalMirror a))

theorem symmetricCornerEnergy_horizontalMirror {n : ℕ} (p : ℝ) (H : Vertex n → ℝ) (a : Vertex n) :
    symmetricCornerEnergy p H (horizontalMirror a) = symmetricCornerEnergy p H a := by
  simp only [symmetricCornerEnergy, horizontalMirror_horizontalMirror,
    ← horizontalMirror_verticalMirror_comm a]
  ring

theorem symmetricCornerEnergy_verticalMirror {n : ℕ} (p : ℝ) (H : Vertex n → ℝ) (a : Vertex n) :
    symmetricCornerEnergy p H (verticalMirror a) = symmetricCornerEnergy p H a := by
  simp only [symmetricCornerEnergy, verticalMirror_involutive a]
  ring

private theorem edgeEnergyOn_nonneg' {n : ℕ} (p : ℝ) (H : Vertex n → ℝ)
    (s : Finset (Vertex n × Vertex n)) : 0 ≤ edgeEnergyOn p H s :=
  Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _

theorem symmetricCornerEnergy_nonneg {n : ℕ} (p : ℝ) (H : Vertex n → ℝ) (a : Vertex n) :
    0 ≤ symmetricCornerEnergy p H a := by
  let v (b : Vertex n) := edgeEnergyOn p H (cornerEnergyEdges b) +
    edgeEnergyOn p H (cornerEnergyEdges (diagonalReflection b))
  have hv (b : Vertex n) : 0 ≤ v b := add_nonneg (edgeEnergyOn_nonneg' p H _) (edgeEnergyOn_nonneg' p H _)
  exact add_nonneg (add_nonneg (add_nonneg (hv _) (hv _)) (hv _)) (hv _)

private theorem sum_comp_involution {α : Type*} [Fintype α] (f : α → ℝ)
    {g : α → α} (hg : Function.Involutive g) : (∑ a, f (g a)) = ∑ a, f a := by
  let e : Equiv.Perm α := hg.toPerm
  exact Equiv.sum_comp e f

theorem sum_symmetricCornerEnergy_le {n : ℕ} (p : ℝ) (H : Vertex n → ℝ) :
    (∑ a, symmetricCornerEnergy p H a) ≤ 144 * voltageEnergy p H := by
  let E (a : Vertex n) := edgeEnergyOn p H (cornerEnergyEdges a)
  let v (a : Vertex n) := E a + E (diagonalReflection a)
  change (∑ a, (v a + v (horizontalMirror a) + v (verticalMirror a) +
    v (horizontalMirror (verticalMirror a)))) ≤ _
  simp only [Finset.sum_add_distrib, sum_comp_involution v horizontalMirror_horizontalMirror,
    sum_comp_involution v verticalMirror_involutive]
  have hv : (∑ a, v a) = 2 * ∑ a, E a := by
    simp only [v, Finset.sum_add_distrib, sum_comp_involution E diagonalReflection_involution, two_mul]
  have h : (∑ a, v (horizontalMirror (verticalMirror a))) = (∑ a, v a) := by
    have := sum_comp_involution (v ∘ horizontalMirror) verticalMirror_involutive
    exact this.trans (sum_comp_involution v horizontalMirror_horizontalMirror)
  rw [h, hv]
  linarith only [sum_cornerEnergy_le p H]

theorem cornerParameter_variation_le {n : ℕ} {p : ℝ} (hp : 0 < p) (H : Vertex n → ℝ)
    {a : Vertex n} {z w : Fin 2 → ℕ} (hz : a ∈ cornerIncidentCells n z)
    (hw : a ∈ cornerIncidentCells n w) :
    |(cornerParameter H z).1 - (cornerParameter H w).1| +
      |(cornerParameter H z).2 - (cornerParameter H w).2| ≤
        8 * symmetricCornerEnergy p H a ^ (1 / p) := by
  have hn := edgeEnergyOn_nonneg' p H
  have h₁ := abs_cornerAverage_sub_cornerAverage_le hp H hz hw
  have h₂ := abs_cornerAverage_sub_cornerAverage_le hp H
    (diagonalReflection_mem_cornerIncidentCells hz) (diagonalReflection_mem_cornerIncidentCells hw)
  have he (b : Vertex n) (hb : b = a ∨ b = diagonalReflection a) :
      edgeEnergyOn p H (cornerEnergyEdges b) ≤ symmetricCornerEnergy p H a := by
    let E (v : Vertex n) := edgeEnergyOn p H (cornerEnergyEdges v)
    let v (w : Vertex n) := E w + E (diagonalReflection w)
    have hv (w : Vertex n) : 0 ≤ v w := add_nonneg (hn _) (hn _)
    change E b ≤ v a + v (horizontalMirror a) + v (verticalMirror a) + v (horizontalMirror (verticalMirror a))
    have hle : E b ≤ v a := by
      rcases hb with rfl | rfl
      · exact le_add_of_nonneg_right (hn _)
      · exact le_add_of_nonneg_left (hn _)
    exact ((hle.trans (le_add_of_nonneg_right (hv _))).trans (le_add_of_nonneg_right (hv _))).trans
      (le_add_of_nonneg_right (hv _))
  have hh (b : Vertex n) (hb : b = a ∨ b = diagonalReflection a) :
      edgeEnergyOn p H (cornerEnergyEdges b) ^ (1 / p) ≤ symmetricCornerEnergy p H a ^ (1 / p) :=
    Real.rpow_le_rpow (hn _) (he b hb) (one_div_nonneg.mpr hp.le)
  change |cornerAverage H z - cornerAverage H w| +
    |cornerAverage H (transposeGridCorner z) - cornerAverage H (transposeGridCorner w)| ≤ _
  linarith only [h₁,h₂,hh a (Or.inl rfl),hh (diagonalReflection a) (Or.inr rfl)]

theorem exists_equilibrium_corner_weights {p : ℝ} (hp : 1 < p)
    (hsmall : ∀ ε > (0 : ℝ), ∃ n : ℕ, 0 < n ∧ oppositeColumnCapacity n p < ε) :
    ∃ (n : ℕ) (H : Vertex n → ℝ) (r : Vertex n → ℝ) (q : ℝ), 0 < n ∧
      HasElectrodeValues H ∧ (∀ a, H a ∈ Set.Icc 0 1) ∧
      (∀ G : Vertex n → ℝ, HasElectrodeValues G → voltageEnergy p H ≤ voltageEnergy p G) ∧
      1 < q ∧ q < p ∧ (∀ a, 0 < r a ∧ r a < 1) ∧ (∑ a, r a ^ q) = 1 ∧
      (∀ a, r (horizontalMirror a) = r a ∧ r (verticalMirror a) = r a) ∧
      ∀ a z w, a ∈ cornerIncidentCells n z → a ∈ cornerIncidentCells n w →
        |(cornerParameter H z).1 - (cornerParameter H w).1| +
          |(cornerParameter H z).2 - (cornerParameter H w).2| ≤ r a := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  let C := (8 : ℝ) ^ p * 144
  have hC : 0 < C := by dsimp [C]; positivity
  obtain ⟨n,hn,hcap⟩ := hsmall C⁻¹ (inv_pos.mpr hC)
  obtain ⟨H,hH,hrange,hE⟩ := exists_voltageEnergy_minimizer hn hp₀.le
  let b (a : Vertex n) := 8 * symmetricCornerEnergy p H a ^ (1 / p)
  have hb (a : Vertex n) : 0 ≤ b a := mul_nonneg (by norm_num)
    (Real.rpow_nonneg (symmetricCornerEnergy_nonneg p H a) _)
  have hbpow (a : Vertex n) : b a ^ p = (8 : ℝ) ^ p * symmetricCornerEnergy p H a := by
    dsimp only [b]
    rw [Real.mul_rpow (by norm_num) (Real.rpow_nonneg (symmetricCornerEnergy_nonneg p H a) _),
      one_div, Real.rpow_inv_rpow (symmetricCornerEnergy_nonneg p H a) hp₀.ne']
  have hbsmall : (∑ a, b a ^ p) < 1 := by
    simp_rw [hbpow]
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_symmetricCornerEnergy_le p H)
      (Real.rpow_nonneg (by norm_num) _)).trans_lt ?_
    rw [← mul_assoc, hE]
    calc
      C * oppositeColumnCapacity n p < C * C⁻¹ := mul_lt_mul_of_pos_left hcap hC
      _ = 1 := mul_inv_cancel₀ hC.ne'
  let a := cornerVertex n
  let : Nontrivial (Vertex n) := ⟨⟨a, horizontalMirror a, fun h ↦ by
    have he := congrArg (fun v : Vertex n ↦ gridIndex v 0) h
    change 0 = (a.val.1.rev : ℕ) at he
    rw [Fin.val_rev] at he
    change 0 = 3 ^ n - (0 + 1) at he
    have hn' := one_lt_pow₀ (by decide : 1 < (3 : ℕ)) hn.ne'
    omega⟩⟩
  obtain ⟨q,δ,hq,hqp,hδ,hr,hsum⟩ := exists_positive_cell_weights hp b hb hbsmall
  refine ⟨n,H,fun a ↦ b a + δ,q,hn,hH,hrange,?_ ,hq,hqp,hr,hsum,?_,?_⟩
  · intro G hG
    rw [hE]
    exact oppositeColumnCapacity_le_energy hG
  · intro a
    simp only [b, symmetricCornerEnergy_horizontalMirror, symmetricCornerEnergy_verticalMirror, and_self]
  · intro a z w hz hw
    exact (cornerParameter_variation_le hp₀ H hz hw).trans (le_add_of_nonneg_right hδ.le)

end AttainmentCarpet
