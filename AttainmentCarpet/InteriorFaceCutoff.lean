module

public import AttainmentCarpet.OuterBlockCycle
public import AttainmentCarpet.RectangularStreamCore
public import AttainmentCarpet.FaceCellSupport
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# A face cutoff from the outer block cycle

The enclosing current has zero current steps across the central
rectangle. Its face potential is one there and zero on exterior wedges.
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet

private theorem interior_vertex_not_in_outer_block {k m : ℕ} {a : Vertex k} {v : Vertex (k+m)}
    (ha : OnWholeGridBoundary a)
    (hv : ∀ j, 3^m ≤ gridIndex v j ∧ gridIndex v j < 3^m*(3^k-1)) :
    v ∉ range (subcellVertex (m := m) a) := by
  rintro ⟨b,rfl⟩
  have hi (j : Fin 2) : gridIndex b j < 3^m := by
    fin_cases j
    · exact b.val.1.isLt
    · exact b.val.2.isLt
  have h₀ (j : Fin 2) (h : gridIndex a j = 0) : False := by
    have hv' := (hv j).1
    rw [gridIndex_subcellVertex,h,Nat.mul_zero,Nat.zero_add] at hv'
    exact (hi j).not_ge hv'
  have h₁ (j : Fin 2) (h : gridIndex a j+1 = 3^k) : False := by
    have he : gridIndex a j = 3^k-1 := by omega
    have hv' := (hv j).2
    rw [gridIndex_subcellVertex,he] at hv'
    omega
  rcases ha with h | h | h | h
  · exact h₀ 0 h
  · exact h₁ 0 h
  · exact h₀ 1 h
  · exact h₁ 1 h

private theorem outer_current_zero_steps {k m : ℕ} (hk : 0 < k)
    (J : Vertex (k+m) × Vertex (k+m) → ℝ)
    (hJ : ∀ e, J e ≠ 0 → ∃ a b : Vertex k, OnWholeGridBoundary a ∧ OnWholeGridBoundary b ∧
      e.1 ∈ range (subcellVertex (m := m) a) ∧ e.2 ∈ range (subcellVertex (m := m) b)) :
    let d := 3^m
    let r := d*(3^k-1)
    (∀ i ∈ Ico d r, ∀ j ∈ Icc d r, verticalCurrent J i j = 0) ∧
    (∀ i ∈ Icc d r, ∀ j ∈ Ico d r, horizontalCurrent J i j = 0) := by
  classical
  let d := 3^m
  let r := d*(3^k-1)
  have h₃ : 3 ≤ 3^k := Nat.le_pow hk
  have hlt : d < r := by
    dsimp only [r]
    exact (Nat.mul_one d).symm.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (grid_width_pos m))
  have hin (v : Vertex (k+m)) (i j : ℕ) (hx : gridIndex v 0 = i) (hy : gridIndex v 1 = j)
      (hi : i ∈ Ico d r) (hj : j ∈ Ico d r) : ∀ l, d ≤ gridIndex v l ∧ gridIndex v l < r := by
    intro l
    fin_cases l
    · change d ≤ gridIndex v 0 ∧ gridIndex v 0 < r
      exact hx.symm ▸ hi
    · change d ≤ gridIndex v 1 ∧ gridIndex v 1 < r
      exact hy.symm ▸ hj
  have zero_of_first (e : Vertex (k+m) × Vertex (k+m))
      (he : ∀ l, d ≤ gridIndex e.1 l ∧ gridIndex e.1 l < r) : J e = 0 := by
    by_contra hn
    obtain ⟨a,_,ha,_,hea,_⟩ := hJ e hn
    exact interior_vertex_not_in_outer_block ha he hea
  have zero_of_second (e : Vertex (k+m) × Vertex (k+m))
      (he : ∀ l, d ≤ gridIndex e.2 l ∧ gridIndex e.2 l < r) : J e = 0 := by
    by_contra hn
    obtain ⟨_,b,_,hb,_,heb⟩ := hJ e hn
    exact interior_vertex_not_in_outer_block hb he heb
  refine ⟨?_,?_⟩
  · intro i hi j hj
    unfold verticalCurrent
    apply Finset.sum_eq_zero
    intro e _
    split_ifs with he
    · obtain ⟨hx,hy,hx',hy'⟩ := he
      by_cases hjr : j < r
      · exact zero_of_second e (hin e.2 i j hy' hx' hi ⟨hj.1,hjr⟩)
      · have hb : j = r := hj.2.antisymm (le_of_not_gt hjr)
        have he₁ : gridIndex e.1 1+1 = r := hx.trans hb
        exact zero_of_first e (hin e.1 i (gridIndex e.1 1) hy rfl hi ⟨by omega,by omega⟩)
    · rfl
  · intro i hi j hj
    unfold horizontalCurrent
    apply Finset.sum_eq_zero
    intro e _
    split_ifs with he
    · obtain ⟨hx,hy,hx',hy'⟩ := he
      by_cases hir : i < r
      · exact zero_of_second e (hin e.2 i j hx' hy' ⟨hi.1,hir⟩ hj)
      · have hb : i = r := hi.2.antisymm (le_of_not_gt hir)
        have he₁ : gridIndex e.1 0+1 = r := hx.trans hb
        exact zero_of_first e (hin e.1 (gridIndex e.1 0) j rfl hy ⟨by omega,by omega⟩ hj)
    · rfl

private def clipFaceValue (x : ℝ) : ℝ := max 0 (min 1 x)

private theorem clipFaceValue_mem_Icc (x : ℝ) : clipFaceValue x ∈ Icc (0 : ℝ) 1 :=
  ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

private theorem lipschitz_clipFaceValue : LipschitzWith 1 clipFaceValue :=
  ((LipschitzWith.id.const_min 1).const_max 0)

theorem exists_interior_face_cutoff_on_grid {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {p κ : ℝ} (hp : 1 < p) (hκ : 0 < κ) (hcap : κ ≤ oppositeColumnCapacity m p) :
    let q := p/(p-1)
    let d := 3^m
    let r := d*(3^k-1)
    ∃ χ : GridFace (k+m) → ℝ,
      (∀ f, χ f ∈ Icc 0 1) ∧ (∀ f ∈ boundaryFaces (k+m), χ f = 0) ∧
      (∀ z : GridCorner (k+m), z.val.1 ∈ Icc d r → z.val.2 ∈ Icc d r → χ (Quot.mk _ z) = 1) ∧
      (∑ e ∈ edges (k+m), |χ (leftFace e)-χ (rightFace e)|^q) ≤
        (4*(3^k-1) : ℕ) * ((2:ℝ)^(q-1) * κ^(1-q)+1) := by
  dsimp only
  let q := p/(p-1)
  let d := 3^m
  let r := d*(3^k-1)
  have hq : 1 ≤ q := (le_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith only [hp])
  have h₃ : 3 ≤ 3^k := Nat.le_pow hk
  have hdr : d ≤ r := by
    dsimp only [r]
    exact (Nat.mul_one d).symm.trans_le (Nat.mul_le_mul_left d (by omega))
  have hrL : r ≤ 3^(k+m) := by
    rw [pow_add,Nat.mul_comm (3^k) (3^m)]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  obtain ⟨J,hJ,hE,hflux,hs⟩ := exists_outerBlockCycle_current hk hm hp
  obtain ⟨S,hS,hrows,hsides,hup⟩ := exists_stream_of_conservative_current J hJ
  obtain ⟨hRight,hUp⟩ := outer_current_zero_steps hk J hs
  have hSd : S d d = 1 := by
    rw [stream_eq_lowerRayFlux (fun i hi ↦ (hrows i hi).1) hup (i := d) (j := d)
      (hdr.trans hrL) (hdr.trans hrL)]
    exact hflux
  have hOne {i j : ℕ} (hi : i ∈ Icc d r) (hj : j ∈ Icc d r) : S i j = 1 := by
    rw [← hSd]
    apply stream_eq_on_rectangle_of_zero_steps S _ _ hi hj ⟨le_rfl,hdr⟩ ⟨le_rfl,hdr⟩
    · intro u hu v hv
      have h := hS.rightStep u (hu.2.trans_le hrL) v (hv.2.trans hrL)
      rwa [hRight u hu v hv,neg_zero] at h
    · intro u hu v hv
      have h := hup u (hu.2.trans hrL) v (hv.2.trans_le hrL)
      rwa [hUp u hu v hv] at h
  let χ (f : GridFace (k+m)) := clipFaceValue (hS.faceValues f)
  refine ⟨χ,fun _ ↦ clipFaceValue_mem_Icc _,?_,?_,?_⟩
  · rintro _ ⟨z,hz,rfl⟩
    change clipFaceValue (S z.val.1 z.val.2) = 0
    have he : S z.val.1 z.val.2 = 0 := by
      rcases hz with h | h | h | h
      · exact h.symm ▸ (hsides _ z.property.2).1
      · exact h.symm ▸ (hsides _ z.property.2).2
      · exact h.symm ▸ (hrows _ z.property.1).1
      · exact h.symm ▸ (hrows _ z.property.1).2
    rw [he]
    norm_num [clipFaceValue]
  · intro z hi hj
    change clipFaceValue (S z.val.1 z.val.2) = 1
    rw [hOne hi hj]
    norm_num [clipFaceValue]
  · calc
      _ ≤ ∑ e ∈ edges (k+m), |J e|^q := by
        apply Finset.sum_le_sum
        intro e he
        have h := lipschitz_clipFaceValue.dist_le_mul (hS.faceValues (leftFace e)) (hS.faceValues (rightFace e))
        rw [Real.dist_eq,Real.dist_eq,NNReal.coe_one,one_mul] at h
        change |χ (leftFace e)-χ (rightFace e)| ≤ |rotatedCurrent S e| at h
        rw [hS.rotatedCurrent_eq he] at h
        exact Real.rpow_le_rpow (abs_nonneg _) h (zero_le_one.trans hq)
      _ ≤ _ := hE
      _ ≤ _ := by
        have h := Real.rpow_le_rpow_of_nonpos hκ hcap (sub_nonneg.mpr hq |> neg_nonpos_of_nonneg)
        have h' : (oppositeColumnCapacity m p) ^ (1-q) ≤ κ ^ (1-q) := by
          simpa only [neg_sub] using h
        gcongr

end AttainmentCarpet
