module

public import AttainmentCarpet.IteratedCornerValues
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Bump functions from refined corner assignments

At every depth the value of the limit at a point lies in the corner
range of every cell through that point. Overlapping cells share a corner,
so selecting a particular cell at the fine depths gives the same limit.
-/

public section

open Filter Set
open scoped Topology

namespace AttainmentCarpet

theorem exists_cellWeight_bounds {n : ℕ} (r : Vertex n → ℝ)
    (hr : ∀ i, 0 < r i ∧ r i < 1) :
    ∃ a b : ℝ, 0 < a ∧ a ≤ b ∧ b < 1 ∧ ∀ i, a ≤ r i ∧ r i ≤ b := by
  let : Nonempty (Vertex n) := ⟨cornerVertex n⟩
  let a := Finset.univ.inf' Finset.univ_nonempty r
  let b := Finset.univ.sup' Finset.univ_nonempty r
  have ha : 0 < a := (Finset.lt_inf'_iff _).mpr fun i _ ↦ (hr i).1
  have hb : b < 1 := (Finset.sup'_lt_iff _).mpr fun i _ ↦ (hr i).2
  have h (i : Vertex n) : a ≤ r i ∧ r i ≤ b :=
    ⟨Finset.inf'_le _ (Finset.mem_univ _),Finset.le_sup' _ (Finset.mem_univ _)⟩
  exact ⟨a,b,ha,(h (cornerVertex n)).1.trans (h (cornerVertex n)).2,hb,h⟩

private theorem gridCellInCarpet_depthCast {m l : ℕ} (h : m = l) (A : Vertex m) :
    gridCellInCarpet (vertexDepthEquiv h A) = gridCellInCarpet A := by subst l; rfl

private theorem cellCornerValues_depthCast {m l : ℕ} (h : m = l) (A : Vertex m) (G : (Fin 2 → ℕ) → ℝ) :
    cellCornerValues G (vertexDepthEquiv h A) = cellCornerValues G A := by subst l; rfl

theorem exists_iteratedCornerRange_limit {n k : ℕ} {p : ℝ} (hp : 1 < p)
    {H : Vertex n → ℝ} (hH : HasElectrodeValues H) (hRange : ∀ i, H i ∈ Icc 0 1)
    (hmin : ∀ F : Vertex n → ℝ, HasElectrodeValues F → voltageEnergy p H ≤ voltageEnergy p F)
    (r : Vertex n → ℝ) (hr : ∀ i, 0 < r i ∧ r i < 1)
    (hw : ∀ a z w, a ∈ cornerIncidentCells n z → a ∈ cornerIncidentCells n w →
      |(cornerParameter H z).1 - (cornerParameter H w).1| +
        |(cornerParameter H z).2 - (cornerParameter H w).2| ≤ r a)
    (G : (Fin 2 → ℕ) → ℝ) (hG : ∀ z, G z ∈ Icc 0 1) :
    ∃ f : Carpet → ℝ, ∀ j (a : BlockVertex n (k+j)) x, x ∈ gridCellInCarpet a →
      f x ∈ cornerRange (cellCornerValues (iteratedCornerValues H k G j) a) := by
  obtain ⟨a,b,ha,hab,hb,hrab⟩ := exists_cellWeight_bounds r hr
  have hb₀ : 0 ≤ b := ha.le.trans hab
  let P (j : ℕ) := iteratedCornerValues H k G j
  let C (j : ℕ) (u : BlockVertex n (k+j)) := cellCornerValues (P j) u
  have hwidth (j : ℕ) (u : BlockVertex n (k+j)) :
      cornerMaximum (C j u) - cornerMinimum (C j u) ≤ b ^ j := by
    obtain ⟨⟨U,v⟩,rfl⟩ := (blockConcatEquiv n k j).surjective u
    have hC : cornerRange (cellCornerValues G U) ⊆ Icc 0 1 :=
      cornerRange_subset_Icc fun i l ↦ hG _
    obtain ⟨hlo,hhi⟩ := cornerRange_endpoint_bounds hC
    have hR := width_iteratedCornerRange_le hp hH hRange hmin r (fun i ↦ (hr i).1.le) hw G U j v
    exact hR.trans ((mul_le_mul_of_nonneg_right (show cornerMaximum (cellCornerValues G U) -
      cornerMinimum (cellCornerValues G U) ≤ 1 by linarith only [hlo,hhi])
      ((pow_nonneg ha.le _).trans (blockWeight_bounds ha hrab j v).1)).trans
        (by simpa only [one_mul] using (blockWeight_bounds ha hrab j v).2))
  have hdist (j m : ℕ) (hjm : j ≤ m) (A : BlockVertex n (k+j)) (B : BlockVertex n (k+m))
      (x : Carpet) (hxA : x ∈ gridCellInCarpet A) (hxB : x ∈ gridCellInCarpet B) :
      ∃ s ∈ cornerRange (C j A), |C m B 0 0 - s| ≤ b ^ m := by
    obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hjm
    let B' : BlockVertex n ((k+j)+l) :=
      vertexDepthEquiv (congrArg (fun t : ℕ ↦ t*n) (Nat.add_assoc k j l).symm) B
    obtain ⟨u,hxu⟩ := exists_blockDescendant_contains A hxA l
    let D := blockConcatEquiv n (k+j) l (A,u)
    have hxu' : x ∈ gridCellInCarpet D := hxu
    have hxB' : x ∈ gridCellInCarpet B' := by simpa only [B',gridCellInCarpet_depthCast] using hxB
    obtain ⟨z,hzB,hzD⟩ := exists_cornerIncidentCells_of_overlap ⟨x,hxB',hxu'⟩
    obtain ⟨i,t,hit⟩ := exists_cellCornerIndex_of_incidence hzB
    obtain ⟨i',t',hit'⟩ := exists_cellCornerIndex_of_incidence hzD
    have hmemB : P (j+l) z ∈ cornerRange (C (j+l) B) := by
      have h := mem_cornerRange (cellCornerValues (P (j+l)) B') i t
      have hh : cellCornerValues (P (j+l)) B' i t = P (j+l) z := congrArg (P (j+l)) hit
      rw [hh] at h
      simpa only [B',cellCornerValues_depthCast,C] using h
    have hmemD : P (j+l) z ∈ cornerRange (cellCornerValues (P (j+l)) D) := by
      have h := mem_cornerRange (cellCornerValues (P (j+l)) D) i' t'
      have hh : cellCornerValues (P (j+l)) D i' t' = P (j+l) z := congrArg (P (j+l)) hit'
      rwa [hh] at h
    have hsub : cornerRange (cellCornerValues (P (j+l)) D) ⊆ cornerRange (C j A) := by
      dsimp only [P,C,D]
      rw [iteratedCornerValues_add]
      exact iteratedCornerRange_subset hp hH hRange hmin _ A l u
    exact ⟨P (j+l) z,hsub hmemD,
      (abs_sub_le_cornerRange_width (mem_cornerRange _ 0 0) hmemB).trans (hwidth _ _)⟩
  let X (j : ℕ) (x : Carpet) : BlockVertex n (k+j) := sampleCell ((k+j)*n) x
  let F (x : Carpet) (j : ℕ) := C j (X j x) 0 0
  have hX (j : ℕ) (x : Carpet) : x ∈ gridCellInCarpet (X j x) := mem_sampleCell _ x
  have hlimB : Tendsto (fun j : ℕ ↦ b^j) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one hb₀ hb
  have hPow (j m : ℕ) (h : j ≤ m) : b ^ m ≤ b ^ j := by
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [pow_add]
    exact mul_le_of_le_one_right (pow_nonneg hb₀ _) (pow_le_one₀ hb₀ hb.le)
  have hnear (x : Carpet) (j m : ℕ) (hjm : j ≤ m) : dist (F x m) (F x j) ≤ 2 * b^j := by
    obtain ⟨s,hs,h⟩ := hdist j m hjm (X j x) (X m x) x (hX _ _) (hX _ _)
    have h' := (abs_sub_le_cornerRange_width hs (mem_cornerRange _ 0 0)).trans (hwidth j (X j x))
    rw [Real.dist_eq]
    linarith only [abs_sub_le (F x m) s (F x j),h,h',hPow j m hjm]
  have hCauchy (x : Carpet) : CauchySeq (F x) := by
    refine cauchySeq_iff_le_tendsto_0.mpr ⟨fun j ↦ 4 * b^j,fun j ↦ by positivity,?_,?_⟩
    · intro l m j hjl hjm
      have h := dist_triangle (F x l) (F x j) (F x m)
      rw [dist_comm (F x j) (F x m)] at h
      linarith only [h,hnear x j l hjl,hnear x j m hjm]
    · simpa only [mul_zero] using hlimB.const_mul 4
  choose f hf using fun x ↦ cauchySeq_tendsto_of_complete (hCauchy x)
  refine ⟨f,fun j A x hx ↦ ?_⟩
  have hB : ∀ᶠ m in atTop, cornerMinimum (C j A) ≤ F x m + b^m ∧
      F x m - b^m ≤ cornerMaximum (C j A) := by
    filter_upwards [eventually_ge_atTop j] with m hjm
    obtain ⟨s,hs,hh⟩ := hdist j m hjm A (X m x) x hx (hX _ _)
    have hh' := abs_le.mp hh
    exact ⟨by linarith only [hs.1,hh'.1],by linarith only [hs.2,hh'.2]⟩
  have hlo := ge_of_tendsto ((hf x).add hlimB) (hB.mono fun _ h ↦ h.1)
  have hhi := le_of_tendsto ((hf x).sub hlimB) (hB.mono fun _ h ↦ h.2)
  exact ⟨by simpa only [add_zero] using hlo,by simpa only [sub_zero] using hhi⟩

theorem exists_block_bump {n k : ℕ} {p : ℝ} (hp : 1 < p)
    {H : Vertex n → ℝ} (hH : HasElectrodeValues H) (hRange : ∀ i, H i ∈ Icc 0 1)
    (hmin : ∀ F : Vertex n → ℝ, HasElectrodeValues F → voltageEnergy p H ≤ voltageEnergy p F)
    (r : Vertex n → ℝ) (hr : ∀ i, 0 < r i ∧ r i < 1)
    (hw : ∀ a z w, a ∈ cornerIncidentCells n z → a ∈ cornerIncidentCells n w →
      |(cornerParameter H z).1 - (cornerParameter H w).1| +
        |(cornerParameter H z).2 - (cornerParameter H w).2| ≤ r a)
    (A : BlockVertex n k) :
    ∃ f : Carpet → ℝ, (∀ x, f x ∈ Icc 0 1) ∧ (∀ x ∈ gridCellInCarpet A, f x = 1) ∧
      (∀ B : BlockVertex n k, Disjoint (gridCellInCarpet A) (gridCellInCarpet B) →
        ∀ x ∈ gridCellInCarpet B, f x = 0) ∧
      ∀ (j : ℕ) (B : BlockVertex n k) (v : BlockVertex n j),
        ∀ x ∈ gridCellInCarpet (blockConcatEquiv n k j (B,v)),
          ∀ y ∈ gridCellInCarpet (blockConcatEquiv n k j (B,v)), |f x - f y| ≤ blockWeight r j v := by
  classical
  let G (z : Fin 2 → ℕ) : ℝ := if A ∈ cornerIncidentCells (k*n) z then 1 else 0
  have hG (z : Fin 2 → ℕ) : G z ∈ Icc 0 1 := by unfold G; split_ifs <;> simp
  obtain ⟨f,hf⟩ := exists_iteratedCornerRange_limit hp hH hRange hmin r hr hw G hG
  refine ⟨f,?_,?_,?_,?_⟩
  · intro x
    have h := hf 0 (sampleCell (k*n) x) x (mem_sampleCell _ x)
    exact cornerRange_subset_Icc (fun _ _ ↦ hG _) h
  · intro x hx
    have h := hf 0 A x hx
    have hA (i j : Fin 2) : cellCornerValues G A i j ∈ Icc (1 : ℝ) 1 := by
      simp only [cellCornerValues,G,ite_eq_left (mem_cornerIncidentCells_cellCornerIndex A i j),
        mem_Icc,le_refl,and_self]
    exact le_antisymm (cornerRange_subset_Icc hA h).2 (cornerRange_subset_Icc hA h).1
  · intro B hB x hx
    have h := hf 0 B x hx
    have h₀ (i j : Fin 2) : A ∉ cornerIncidentCells (k*n) (cellCornerIndex B i j) := by
      intro he
      obtain ⟨y,hyA,hyB⟩ := exists_overlap_of_cornerIncidentCells he (mem_cornerIncidentCells_cellCornerIndex B i j)
      exact hB.le_bot ⟨hyA,hyB⟩
    have hB' (i j : Fin 2) : cellCornerValues G B i j ∈ Icc (0 : ℝ) 0 := by
      simp only [cellCornerValues,G,ite_eq_right (h₀ i j),mem_Icc,le_refl,and_self]
    exact le_antisymm (cornerRange_subset_Icc hB' h).2 (cornerRange_subset_Icc hB' h).1
  · intro j B v x hx y hy
    have hx' := hf j (blockConcatEquiv n k j (B,v)) x hx
    have hy' := hf j (blockConcatEquiv n k j (B,v)) y hy
    have hw' := width_iteratedCornerRange_le hp hH hRange hmin r (fun i ↦ (hr i).1.le) hw G B j v
    have hB₀ : cornerRange (cellCornerValues G B) ⊆ Icc 0 1 :=
      cornerRange_subset_Icc fun _ _ ↦ hG _
    have hb := cornerRange_endpoint_bounds hB₀
    have hrV : 0 ≤ blockWeight r j v := by
      obtain ⟨a,b,ha,_,_,hrab⟩ := exists_cellWeight_bounds r hr
      exact (pow_nonneg ha.le _).trans (blockWeight_bounds ha hrab j v).1
    have h := (abs_sub_le_cornerRange_width hx' hy').trans hw'
    exact h.trans (by
      have hB₁ : cornerMaximum (cellCornerValues G B) - cornerMinimum (cellCornerValues G B) ≤ 1 := by
        linarith only [hb.1,hb.2]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hB₁ hrV)

end AttainmentCarpet
