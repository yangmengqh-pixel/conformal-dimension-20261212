module

public import AttainmentCarpet.VerticalFibrePacking
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Propagating a distance bound across a finite fibre cover

Compact images covering a connected set have an intersection path.
Removing repetitions bounds the number of distance comparisons by
the number of covering balls.
-/

public section

open Set Relation Function

namespace AttainmentCarpet

theorem reachable_of_connected_finite_cover {ι Y : Type*} [Finite ι] [TopologicalSpace Y]
    (A : ι → Set Y) (hA : ∀ i, IsClosed (A i))
    (H : Set Y) (hH : IsPreconnected H) (hcover : H ⊆ ⋃ i, A i)
    {i j : ι} (hi : (H ∩ A i).Nonempty) (hj : (H ∩ A j).Nonempty) :
    ReflTransGen (fun i j ↦ i ≠ j ∧ (A i ∩ A j).Nonempty) i j := by
  classical
  let R (u v : ι) := u ≠ v ∧ (A u ∩ A v).Nonempty
  let T (v : ι) := ReflTransGen R i v
  by_contra hn
  let B₀ := ⋃ v : {v : ι // T v}, A v.val
  let B₁ := ⋃ v : {v : ι // ¬ T v}, A v.val
  have hB₀ : IsClosed B₀ := isClosed_iUnion_of_finite fun v ↦ hA v.val
  have hB₁ : IsClosed B₁ := isClosed_iUnion_of_finite fun v ↦ hA v.val
  have hs : H ⊆ B₀ ∪ B₁ := by
    intro x hx
    obtain ⟨v,hv⟩ := mem_iUnion.mp (hcover hx)
    by_cases h : T v
    · exact Or.inl (mem_iUnion.mpr ⟨⟨v,h⟩,hv⟩)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨v,h⟩,hv⟩)
  have hd (x : Y) (hx : x ∈ B₀) (hx' : x ∈ B₁) : False := by
    obtain ⟨⟨u,hu⟩,hx⟩ := mem_iUnion.mp hx
    obtain ⟨⟨v,hv⟩,hx'⟩ := mem_iUnion.mp hx'
    have hne : u ≠ v := fun h ↦ hv (h ▸ hu)
    exact hv (hu.tail ⟨hne,x,hx,hx'⟩)
  obtain ⟨x,hx,hxi⟩ := hi
  obtain ⟨y,hy,hyj⟩ := hj
  have hx₀ : x ∈ B₀ := mem_iUnion.mpr ⟨⟨i,.refl⟩,hxi⟩
  have hy₁ : y ∈ B₁ := mem_iUnion.mpr ⟨⟨j,hn⟩,hyj⟩
  have hc : H ⊆ B₁ᶜ ∪ B₀ᶜ := fun x hx ↦
    (hs hx).elim (fun h ↦ Or.inl (hd x h)) (fun h ↦ Or.inr (fun h₀ ↦ hd x h₀ h))
  obtain ⟨z,hz,hz₁,hz₀⟩ := hH B₁ᶜ B₀ᶜ hB₁.isOpen_compl hB₀.isOpen_compl hc
    ⟨x,hx,hd x hx₀⟩ ⟨y,hy,fun h ↦ hd y h hy₁⟩
  exact (hs hz).elim hz₀ hz₁

theorem distance_le_of_connected_image_ball_cover {X Y : Type*}
    [MetricSpace X] [TopologicalSpace Y] [T2Space Y]
    (F : X → Y) (E : Set X) (hE : IsCompact E) (hF : ContinuousOn F E)
    (s : Finset X) {r A : ℝ} (hr : 0 ≤ r) (hA : 1 ≤ A)
    (hcover : E ⊆ ⋃ x ∈ s, Metric.closedBall x r) (hconn : IsPreconnected (F '' E))
    (δ : X → ℝ) (hδ : ∀ x, 0 ≤ δ x) (hLip : LipschitzWith 1 δ)
    (hlink : ∀ x ∈ E, ∀ y ∈ E, F x = F y → δ y ≤ A*δ x)
    {z : X} (hz : z ∈ E) (hz₀ : δ z = 0) {w : X} (hw : w ∈ E) :
    δ w ≤ (A+2)^s.card*(2*r) := by
  classical
  let ι := ↥s
  let B (i : ι) := E ∩ Metric.closedBall i.val r
  let C (i : ι) := F '' B i
  have hC (i : ι) : IsClosed (C i) :=
    ((hE.inter_right Metric.isClosed_closedBall).image_of_continuousOn (hF.mono inter_subset_left)).isClosed
  have hCcover : F '' E ⊆ ⋃ i, C i := by
    rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,hy,hxy⟩ := mem_iUnion₂.mp (hcover hx)
    exact mem_iUnion.mpr ⟨⟨y,hy⟩,x,⟨hx,hxy⟩,rfl⟩
  obtain ⟨u,hu,hzu⟩ := mem_iUnion₂.mp (hcover hz)
  obtain ⟨v,hv,hwv⟩ := mem_iUnion₂.mp (hcover hw)
  let u' : ι := ⟨u,hu⟩
  let v' : ι := ⟨v,hv⟩
  let G : SimpleGraph ι := SimpleGraph.fromRel (fun i j ↦ (C i ∩ C j).Nonempty)
  have hadj {i j : ι} : G.Adj i j ↔ i ≠ j ∧ (C i ∩ C j).Nonempty := by
    change (i ≠ j ∧ ((C i ∩ C j).Nonempty ∨ (C j ∩ C i).Nonempty)) ↔ _
    rw [inter_comm (C j) (C i),or_self]
  have hu' : (F '' E ∩ C u').Nonempty :=
    ⟨F z,mem_image_of_mem _ hz,mem_image_of_mem _ ⟨hz,hzu⟩⟩
  have hv' : (F '' E ∩ C v').Nonempty :=
    ⟨F w,mem_image_of_mem _ hw,mem_image_of_mem _ ⟨hw,hwv⟩⟩
  obtain ⟨path⟩ := (G.reachable_iff_reflTransGen u' v').mpr (ReflTransGen.mono (fun _ _ h ↦ hadj.mpr h) _ _
    (reachable_of_connected_finite_cover C hC (F '' E) hconn hCcover hu' hv'))
  have hdist {a b : X} (hab : dist a b ≤ r) : δ a ≤ δ b+r := by
    have h := hLip.dist_le_mul a b
    rw [Real.dist_eq,NNReal.coe_one,one_mul] at h
    linarith only [(abs_le.mp h).2,hab]
  have hstep {i j : ι} (h : G.Adj i j) : δ j.val+r ≤ (A+2)*(δ i.val+r) := by
    obtain ⟨_,⟨x,hx,rfl⟩,⟨y,hy,hyx⟩⟩ := (hadj.mp h).2
    have h₀ := hdist (Metric.mem_closedBall.mp hx.2)
    have h₁ := hdist (by rw [dist_comm]; exact Metric.mem_closedBall.mp hy.2)
    have h₂ := hlink x hx.1 y hy.1 hyx.symm
    have h₃ := mul_le_mul_of_nonneg_left h₀ (zero_le_one.trans hA)
    nlinarith only [h₁,h₂,h₃,hδ i.val,hr]
  have hwalk {i j : ι} (w : G.Walk i j) :
      δ j.val+r ≤ (A+2)^w.length*(δ i.val+r) := by
    induction w with
    | nil => simp
    | cons h w ih =>
      refine ih.trans ?_
      rw [SimpleGraph.Walk.length_cons,pow_succ,mul_assoc]
      exact mul_le_mul_of_nonneg_left (hstep h) (by positivity)
  have hlen : path.bypass.length ≤ s.card := by
    have h := (SimpleGraph.Walk.bypass_isPath path).length_lt
    rw [Fintype.card_coe] at h
    exact h.le
  have hBase : 1 ≤ A+2 := by linarith only [hA]
  have hfirst : δ u'.val+r ≤ 2*r := by
    have h := hdist (a := u) (b := z) (by rw [dist_comm]; exact Metric.mem_closedBall.mp hzu)
    rw [hz₀,zero_add] at h
    linarith only [h]
  exact (hdist (Metric.mem_closedBall.mp hwv)).trans ((hwalk path.bypass).trans
    (mul_le_mul (pow_le_pow_right₀ hBase hlen) hfirst (add_nonneg (hδ _) hr)
      (pow_nonneg (zero_le_one.trans hBase) _)))

end AttainmentCarpet
