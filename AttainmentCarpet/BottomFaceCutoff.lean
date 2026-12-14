module

public import AttainmentCarpet.BottomTerminalStream
public import AttainmentCarpet.InteriorFaceCutoff

/-!
# A face cutoff along a bottom interval

The outer route begins on the right bottom block and ends on the left.
Its trace is the cumulative difference of the two terminal probabilities.
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet

private theorem bottom_trace_eq_cumulative {N : ℕ} (f : ℕ → ℝ) (P Q : Fin N → ℝ)
    (h₀ : f 0 = 0) (hstep : ∀ i : Fin N, f (i.val+1)-f i.val = P i-Q i)
    (i : ℕ) (hi : i ≤ N) :
    f i = ∑ j : Fin N, if j.val < i then P j-Q j else 0 := by
  classical
  induction i with
  | zero => simp [h₀]
  | succ i ih =>
    let b : Fin N := ⟨i,hi⟩
    have hsplit (j : Fin N) : (if j.val < i+1 then P j-Q j else 0) =
        (if j.val < i then P j-Q j else 0) + (if j = b then P j-Q j else 0) := by
      by_cases hj : j = b
      · subst j
        simp [b]
      have hne : j.val ≠ i := fun h ↦ hj (Fin.ext h)
      simp only [ite_eq_right hj,add_zero]
      by_cases hlt : j.val < i
      · rw [ite_eq_left (by omega : j.val < i+1),ite_eq_left hlt]
      · rw [ite_eq_right (by omega : ¬j.val < i+1),ite_eq_right hlt]
    have h := hstep b
    change f (i+1)-f i = P b-Q b at h
    have hsum : (∑ j : Fin N, if j.val < i+1 then P j-Q j else 0) =
        (∑ j : Fin N, if j.val < i then P j-Q j else 0)+(P b-Q b) := by
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib]
      simp
    rw [hsum]
    rw [← ih (Nat.le_of_succ_le hi)]
    linarith only [h]

private theorem strip_horizontalCurrent_zero {k m : ℕ} (hk : 0 < k)
    (J : Vertex (k+m) × Vertex (k+m) → ℝ)
    (hJ : ∀ e, J e ≠ 0 → ∃ a b : Vertex k,
      (gridIndex a 0 = 0 ∨ gridIndex a 0 = 3^k-1 ∨ gridIndex a 1 = 3^k-1) ∧
      (gridIndex b 0 = 0 ∨ gridIndex b 0 = 3^k-1 ∨ gridIndex b 1 = 3^k-1) ∧
      e.1 ∈ range (subcellVertex (m := m) a) ∧ e.2 ∈ range (subcellVertex (m := m) b))
    {i j : ℕ} (hi : i ∈ Icc (3^m) (3^m*(3^k-1))) (hj : j < 3^m*(3^k-1)) :
    horizontalCurrent J i j = 0 := by
  let d := 3^m
  let r := d*(3^k-1)
  have hdr : d < r := by
    have h₃ : 3 ≤ 3^k := Nat.le_pow hk
    exact (Nat.mul_one d).symm.trans_lt (Nat.mul_lt_mul_of_pos_left (by omega) (grid_width_pos m))
  have hno (v : Vertex (k+m)) (a : Vertex k)
      (hx : d ≤ gridIndex v 0 ∧ gridIndex v 0 < r) (hy : gridIndex v 1 < r)
      (ha : gridIndex a 0 = 0 ∨ gridIndex a 0 = 3^k-1 ∨ gridIndex a 1 = 3^k-1) :
      v ∉ range (subcellVertex (m := m) a) := by
    rintro ⟨b,rfl⟩
    have hb : gridIndex b 0 < d := b.val.1.isLt
    rw [gridIndex_subcellVertex] at hx hy
    rcases ha with h | h | h
    · rw [h,Nat.mul_zero,Nat.zero_add] at hx
      exact hb.not_ge hx.1
    · rw [h] at hx
      exact hx.2.not_ge (Nat.le_add_right _ _)
    · rw [h] at hy
      exact hy.not_ge (Nat.le_add_right _ _)
  unfold horizontalCurrent
  apply Finset.sum_eq_zero
  intro e _
  split_ifs with he
  · by_contra hn
    obtain ⟨a,b,ha,hb,hea,heb⟩ := hJ e hn
    obtain ⟨hx,hy,hx',hy'⟩ := he
    change gridIndex e.1 0+1 = i at hx
    change gridIndex e.2 0 = i at hx'
    change gridIndex e.1 1 = j at hy
    change gridIndex e.2 1 = j at hy'
    by_cases hr : i < r
    · exact hno e.2 b ⟨hx'.symm ▸ hi.1,hx'.symm ▸ hr⟩ (hy'.symm ▸ hj) hb heb
    · have hEq : i = r := hi.2.antisymm (le_of_not_gt hr)
      have h₀ : d ≤ gridIndex e.1 0 := by omega
      exact hno e.1 a ⟨h₀,by omega⟩ (hy.symm ▸ hj) ha hea
  · rfl

theorem exists_bottom_face_cutoff_on_grid {k m : ℕ} (hk : 0 < k) (hm : 0 < m)
    {p κ : ℝ} (hp : 1 < p) (hκ : 0 < κ) (hcap : κ ≤ oppositeColumnCapacity m p) :
    let q := p/(p-1)
    let N := 3^(k+m)
    let d := 3^m
    let r := d*(3^k-1)
    ∃ (χ : GridFace (k+m) → ℝ) (f : ℕ → ℝ),
      (∀ a, χ a ∈ Icc 0 1) ∧
      (∀ z : GridCorner (k+m), z.val.1 = 0 ∨ z.val.1 = N ∨ z.val.2 = N → χ (Quot.mk _ z) = 0) ∧
      (∀ z : GridCorner (k+m), z.val.2 = 0 → χ (Quot.mk _ z) = f z.val.1) ∧
      (∀ z : GridCorner (k+m), z.val.1 ∈ Icc d r → z.val.2 ≤ r → χ (Quot.mk _ z) = 1) ∧
      (∑ i ∈ Finset.range N, |f (i+1)-f i|) ≤ 2 ∧
      (∑ e ∈ edges (k+m), |χ (leftFace e)-χ (rightFace e)|^q) ≤
        ((3*(3^k-1)+1 : ℕ) : ℝ)*((2:ℝ)^(q-1)*κ^(1-q)+1) := by
  dsimp only
  let q := p/(p-1)
  let N := 3^(k+m)
  let d := 3^m
  let r := d*(3^k-1)
  have hrN : r ≤ N := by
    rw [show N = d*3^k by dsimp [N,d]; rw [pow_add,Nat.mul_comm]]
    exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
  have hq : 1 ≤ q := (le_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith only [hp])
  obtain ⟨J,P,Q,hnn,hP,hQ,hPs,hQs,hJ,hcharge,hE,hs⟩ := exists_outerBlockChain_current hk hm hp
  obtain ⟨S,s,hrep,htop,hside,_,hup,hbot,hinc⟩ := exists_stream_of_bottom_terminal_current J hJ
  let clip (x : ℝ) := max 0 (min 1 x)
  have hclip : LipschitzWith 1 clip := (LipschitzWith.id.const_min 1).const_max 0
  have hdif (x y : ℝ) : |clip x-clip y| ≤ |x-y| := by
    simpa only [Real.dist_eq,NNReal.coe_one,one_mul] using hclip.dist_le_mul x y
  let χ (a : GridFace (k+m)) := clip (s a)
  let f (i : ℕ) := clip (S i 0)
  have hc (i : ℕ) (hi : i ∈ Icc d r) : S i 0 = 1 := by
    rw [bottom_trace_eq_cumulative (fun i ↦ S i 0) P Q (hside 0).1
      (fun i ↦ (hbot i).trans (hcharge i)) i (hi.2.trans hrN)]
    have hf (j : Fin N) : (if j.val < i then P j-Q j else 0) = P j := by
      split_ifs with hj
      · have he : Q j = 0 := by
          by_contra hn
          exact (hj.trans_le hi.2).not_ge (hQs j hn)
        rw [he,sub_zero]
      · exact (by_contra fun hn ↦ hj ((hPs j (Ne.symm hn)).trans_le hi.1))
    simp_rw [hf,hP]
  have hplateau (i : ℕ) (hi : i ∈ Icc d r) (j : ℕ) (hj : j ≤ r) : S i j = 1 := by
    induction j with
    | zero => exact hc i hi
    | succ j ih =>
      have h := hup i j
      rw [strip_horizontalCurrent_zero hk J hs hi hj,sub_eq_zero] at h
      exact h.trans (ih (Nat.le_of_succ_le hj))
  refine ⟨χ,f,fun _ ↦ ⟨le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩,?_,?_,?_,?_,?_⟩
  · intro z hz
    have he : S z.val.1 z.val.2 = 0 := by
      rcases hz with h | h | h
      · rw [h,(hside _).1]
      · rw [h,(hside _).2]
      · exact h.symm ▸ htop _ z.property.1
    simp [χ,hrep,he,clip]
  · intro z hz
    simp only [χ,hrep,f,hz]
  · intro z hx hy
    simp [χ,hrep,hplateau _ hx _ hy,clip]
  · have htotal : (∑ i, (P i+Q i)) = 2 := by rw [Finset.sum_add_distrib,hP,hQ]; norm_num
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ |f (i+1)-f i|) N,← htotal]
    apply Finset.sum_le_sum
    intro i _
    change |clip (S (i.val+1) 0)-clip (S i.val 0)| ≤ P i+Q i
    refine (hdif _ _).trans ?_
    rw [hbot,hcharge]
    exact abs_le.mpr ⟨by linarith only [(hnn i).1],by linarith only [(hnn i).2]⟩
  · calc
      _ ≤ ∑ e ∈ edges (k+m), |J e|^q := by
        apply Finset.sum_le_sum
        intro e he
        have h := hdif (s (leftFace e)) (s (rightFace e))
        rw [hinc e he] at h
        exact Real.rpow_le_rpow (abs_nonneg _) h (zero_le_one.trans hq)
      _ ≤ _ := hE
      _ ≤ _ := by
        have h := Real.rpow_le_rpow_of_nonpos hκ hcap (show 1-q ≤ 0 from sub_nonpos.mpr hq)
        gcongr

end AttainmentCarpet
