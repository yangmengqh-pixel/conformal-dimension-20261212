module

public import AttainmentCarpet.MarkedVerticalTiles
import Mathlib.Order.Interval.Set.Infinite

/-!
# Connected clusters of nondegenerate tiles at one point

An open neighborhood of the point avoids every tile missing the point.
Regular interior points of two incident tiles can be joined in that
neighborhood by one horizontal and one vertical section.
-/

public section

open Set Relation

namespace AttainmentCarpet

private theorem exists_coordinate_near_in_open_interval {a b x ρ : ℝ} (hab : a < b)
    (hx : x ∈ Icc a b) (hρ : 0 < ρ) (T : Set ℝ) (hT : T.Finite) :
    ∃ y ∈ Ioo a b, y ∉ T ∧ |y-x| < ρ := by
  have hh : max a (x-ρ) < min b (x+ρ) := max_lt
    (lt_min hab (by linarith only [hx.1,hρ]))
    (lt_min (by linarith only [hx.2,hρ]) (by linarith only [hρ]))
  obtain ⟨y,hy,hyT⟩ := ((Set.Ioo_infinite hh).sdiff hT).nonempty
  have hy₀ := lt_of_le_of_lt (le_max_left a (x-ρ)) hy.1
  have hy₁ := hy.2.trans_le (min_le_left b (x+ρ))
  have hl := lt_of_le_of_lt (le_max_right a (x-ρ)) hy.1
  have hr := hy.2.trans_le (min_le_right b (x+ρ))
  exact ⟨y,⟨hy₀,hy₁⟩,hyT,abs_lt.mpr ⟨by linarith only [hl],by linarith only [hr]⟩⟩

private theorem min_lt_max_of_ne {x y : ℝ} (h : x ≠ y) : min x y < max x y := by
  rcases lt_or_gt_of_ne h with h | h
  · simpa only [min_eq_left h.le,max_eq_right h.le] using h
  · simpa only [min_eq_right h.le,max_eq_left h.le] using h

theorem exists_regular_point_in_edgeTile_ball {n : ℕ} {h : Vertex n → ℝ} {S : GridFace n → ℝ}
    {e : Vertex n × Vertex n} (hu : h e.1 ≠ h e.2) (hs : S (rightFace e) ≠ S (leftFace e))
    {z : ℝ × ℝ} (hz : z ∈ edgeTile h S e) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ x ∈ interior (edgeTile h S e), x ∈ Metric.ball z ρ ∧
      (∀ a, x.1 ≠ h a) ∧ (∀ b, x.2 ≠ S b) := by
  have hx : z.1 ∈ uIcc (h e.1) (h e.2) := hz.1
  have hy : z.2 ∈ uIcc (S (rightFace e)) (S (leftFace e)) := hz.2
  obtain ⟨x,hx',hxR,hxd⟩ := exists_coordinate_near_in_open_interval (min_lt_max_of_ne hu) hx hρ
    (range h) (finite_range h)
  obtain ⟨y,hy',hyR,hyd⟩ := exists_coordinate_near_in_open_interval (min_lt_max_of_ne hs) hy hρ
    (range S) (finite_range S)
  refine ⟨(x,y),?_,?_,fun a ha ↦ hxR ⟨a,ha.symm⟩,fun b hb ↦ hyR ⟨b,hb.symm⟩⟩
  · rw [edgeTile,interior_prod_eq,uIcc,interior_Icc,uIcc,interior_Icc]
    exact ⟨hx',hy'⟩
  · simpa only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq] using And.intro hxd hyd

private theorem horizontal_segment_subset_prod_ball {z x y : ℝ × ℝ} {ρ : ℝ}
    (hx : x ∈ Metric.ball z ρ) (hy : y ∈ Metric.ball z ρ) :
    Icc (min x.1 y.1) (max x.1 y.1) ×ˢ {x.2} ⊆ Metric.ball z ρ := by
  simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt] at hx hy
  intro u hu
  have h₀ : -ρ < u.1 - z.1 := by
    have hh : z.1 - ρ < min x.1 y.1 := lt_min (by linarith only [hx.1.1]) (by linarith only [hy.1.1])
    have hu₀ := hu.1.1
    linarith only [hh,hu₀]
  have h₁ : u.1 - z.1 < ρ := by
    have hh : max x.1 y.1 < z.1+ρ := max_lt (by linarith only [hx.1.2]) (by linarith only [hy.1.2])
    have hu₁ := hu.1.2
    linarith only [hh,hu₁]
  have hux : u.2 = x.2 := hu.2
  simpa only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt,hux] using
    And.intro (And.intro h₀ h₁) hx.2

private theorem vertical_segment_subset_prod_ball {z x y : ℝ × ℝ} {ρ : ℝ}
    (hx : x ∈ Metric.ball z ρ) (hy : y ∈ Metric.ball z ρ) :
    {y.1} ×ˢ Icc (min x.2 y.2) (max x.2 y.2) ⊆ Metric.ball z ρ := by
  simp only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt] at hx hy
  intro u hu
  have h₀ : -ρ < u.2 - z.2 := by
    have hh : z.2 - ρ < min x.2 y.2 := lt_min (by linarith only [hx.2.1]) (by linarith only [hy.2.1])
    have hu₀ := hu.2.1
    linarith only [hh,hu₀]
  have h₁ : u.2 - z.2 < ρ := by
    have hh : max x.2 y.2 < z.2+ρ := max_lt (by linarith only [hx.2.2]) (by linarith only [hy.2.2])
    have hu₁ := hu.2.2
    linarith only [hh,hu₁]
  have huy : u.1 = y.1 := hu.1
  simpa only [Metric.mem_ball,Prod.dist_eq,max_lt_iff,Real.dist_eq,abs_lt,huy] using
    And.intro hy.1 (And.intro h₀ h₁)

theorem nondegenerate_tiles_at_point_connected {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc 0 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 < S 0 (3 ^ n))
    (hleft : MonotoneOn (S 0) (Iic (3 ^ n))) (hright : MonotoneOn (S (3 ^ n)) (Iic (3 ^ n)))
    {z : ℝ × ℝ} {e g : Vertex n × Vertex n}
    (he : e ∈ edges n) (hg : g ∈ edges n) (hez : z ∈ edgeTile h hS.faceValues e)
    (hgz : z ∈ edgeTile h hS.faceValues g) (he₀ : h e.1 ≠ h e.2) (hg₀ : h g.1 ≠ h g.2) :
    let P := TileMarked h hS.faceValues {z}
    ReflTransGen (fun a b ↦ P a ∧ P b ∧ TileEdgeLink a b) e g := by
  classical
  let T := edgeTile h hS.faceValues
  let Q := Icc (0 : ℝ) 1 ×ˢ Icc (S 0 0) (S 0 (3 ^ n))
  have hBox : (⋃ f ∈ edges n, T f) = Q := edgeTiles_cover hn hp hh hrange hS hheight hleft hright
  have hSub (e : Vertex n × Vertex n) (he : e ∈ edges n) : T e ⊆ Q := by
    rw [← hBox]
    exact subset_iUnion₂_of_subset e he (Subset.rfl)
  let bad := (edges n).filter (fun f ↦ z ∉ T f)
  let U := (⋃ f ∈ bad, T f)ᶜ
  have hU : IsOpen U := (isClosed_biUnion_finset (fun f _ ↦ (isCompact_edgeTile h hS.faceValues f).isClosed)).isOpen_compl
  have hzU : z ∈ U := by
    intro hz
    obtain ⟨f,hf,hzf⟩ := mem_iUnion₂.mp hz
    exact (Finset.mem_filter.mp hf).2 hzf
  obtain ⟨ρ,hρ,hball⟩ := Metric.isOpen_iff.mp hU z hzU
  have hne (f : Vertex n × Vertex n) (hf : f ∈ edges n) (hne : h f.1 ≠ h f.2) :
      hS.faceValues (rightFace f) ≠ hS.faceValues (leftFace f) := by
    intro heq
    have hcur := hS.rotatedCurrent_eq hf
    have h' : hS.faceValues (leftFace f) - hS.faceValues (rightFace f) =
        signedPower p (h f.2 - h f.1) := hcur
    rw [heq,sub_self] at h'
    have hz' := (strictMono_signedPower hp).injective (h'.symm.trans (signedPower_zero p).symm)
    exact hne (sub_eq_zero.mp hz').symm
  obtain ⟨x,hxe,hx,hxU,hxS⟩ := exists_regular_point_in_edgeTile_ball he₀ (hne e he he₀) hez hρ
  obtain ⟨y,hyg,hy,hyU,hyS⟩ := exists_regular_point_in_edgeTile_ball hg₀ (hne g hg hg₀) hgz hρ
  have hxQ := interior_mono (hSub e he) hxe
  have hyQ := interior_mono (hSub g hg) hyg
  simp only [Q,interior_prod_eq,interior_Icc] at hxQ hyQ
  let b := (y.1,x.2)
  have hb : b ∈ Q := ⟨Ioo_subset_Icc_self hyQ.1,Ioo_subset_Icc_self hxQ.2⟩
  rw [← hBox] at hb
  obtain ⟨f,hf,hbf⟩ := mem_iUnion₂.mp hb
  let J := Icc (min x.1 y.1) (max x.1 y.1) ×ˢ {x.2}
  let K := {y.1} ×ˢ Icc (min x.2 y.2) (max x.2 y.2)
  have heJ : TileMarked h hS.faceValues J e :=
    ⟨he,⟨x,interior_subset hxe,⟨min_le_left _ _,le_max_left _ _⟩,rfl⟩⟩
  have hfJ : TileMarked h hS.faceValues J f :=
    ⟨hf,⟨b,hbf,⟨min_le_right _ _,le_max_right _ _⟩,rfl⟩⟩
  have hfK : TileMarked h hS.faceValues K f :=
    ⟨hf,⟨b,hbf,rfl,⟨min_le_left _ _,le_max_left _ _⟩⟩⟩
  have hgK : TileMarked h hS.faceValues K g :=
    ⟨hg,⟨y,interior_subset hyg,rfl,⟨min_le_right _ _,le_max_right _ _⟩⟩⟩
  have hJ := horizontal_segment_marked_tiles_connected hn hp hh hrange hS
    (Ioo_subset_Ico_self hxQ.2) hxS heJ hfJ
  have hK := vertical_segment_marked_tiles_connected hn hp hh hrange hS hheight hleft hright
    (Ioo_subset_Ico_self hyQ.1) hyU hfK hgK
  have hP (W : Set (ℝ × ℝ)) (hW : W ⊆ Metric.ball z ρ) {f : Vertex n × Vertex n}
      (hf : TileMarked h hS.faceValues W f) : TileMarked h hS.faceValues {z} f := by
    refine ⟨hf.1,⟨z,?_,rfl⟩⟩
    by_contra hb
    obtain ⟨t,ht,htW⟩ := hf.2
    exact hball (hW htW) (mem_iUnion₂.mpr ⟨f,Finset.mem_filter.mpr ⟨hf.1,hb⟩,ht⟩)
  have hJball : J ⊆ Metric.ball z ρ := horizontal_segment_subset_prod_ball hx hy
  have hKball : K ⊆ Metric.ball z ρ := vertical_segment_subset_prod_ball hx hy
  exact (ReflTransGen.mono (fun _ _ h ↦ ⟨hP J hJball h.1,hP J hJball h.2.1,h.2.2⟩) e f hJ).trans
    (ReflTransGen.mono (fun _ _ h ↦ ⟨hP K hKball h.1,hP K hKball h.2.1,h.2.2⟩) f g hK)

end AttainmentCarpet
