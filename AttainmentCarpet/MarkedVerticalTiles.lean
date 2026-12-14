module

public import AttainmentCarpet.MarkedHorizontalTiles
public import AttainmentCarpet.FaceCrossings
public import AttainmentCarpet.SideGraphConnectivity

/-!
# Connected marked tiles on a vertical section

A regular vertical segment selects a contiguous part of the dual slice
path. The label of each dart is the unique active original edge with
its starting face.
-/

public section

open Set Relation SimpleGraph

namespace AttainmentCarpet

/-- Select the original edge witnessing a forward dual dart. -/
@[expose] noncomputable def verticalDartEdge {n : ℕ} (h : Vertex n → ℝ) (u : ℝ)
    (d : (verticalSliceGraph h u).Dart) : Vertex n × Vertex n := by
  classical
  exact if he : (dualFaceGraph n).Follows (voltageSliceCurrent h u) d.fst d.snd
    then he.choose else (cornerVertex n,cornerVertex n)

theorem verticalDartEdge_properties {n : ℕ} {p : ℝ}
    {h : Vertex n → ℝ} {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    {u : ℝ} {d : (verticalSliceGraph h u).Dart}
    (hd : (dualFaceGraph n).Follows (voltageSliceCurrent h u) d.fst d.snd) :
    let e := verticalDartEdge h u d
    e ∈ edges n ∧ voltageSliceCurrent h u e ≠ 0 ∧ voltageSliceEnds h u e = (d.fst,d.snd) ∧
      ({leftFace e,rightFace e} : Set (GridFace n)) = {d.fst,d.snd} ∧
      uIcc (hS.faceValues (rightFace e)) (hS.faceValues (leftFace e)) =
        Icc (hS.faceValues d.fst) (hS.faceValues d.snd) := by
  have hh := follows_voltageSliceCurrent_stream_increasing hS hd
  dsimp only [verticalDartEdge]
  rw [dite_eq_left hd]
  obtain ⟨he,hpos | hneg⟩ := hd.choose_spec
  · have h₀ : rightFace hd.choose = d.fst := hpos.1
    have h₁ : leftFace hd.choose = d.snd := hpos.2.1
    refine ⟨he,hpos.2.2.ne',?_,?_,?_⟩
    · rw [voltageSliceEnds,ite_eq_left hpos.2.2,h₀,h₁]
    · rw [h₀,h₁,pair_comm]
    · rw [h₀,h₁,uIcc_of_le hh.le]
  · have h₀ : leftFace hd.choose = d.fst := hneg.1
    have h₁ : rightFace hd.choose = d.snd := hneg.2.1
    refine ⟨he,hneg.2.2.ne,?_,?_,?_⟩
    · rw [voltageSliceEnds,ite_eq_right hneg.2.2.not_gt,h₀,h₁]
    · rw [h₀,h₁]
    · rw [h₀,h₁,uIcc_of_ge hh.le]

theorem vertical_segment_marked_tiles_connected {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc 0 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 < S 0 (3 ^ n))
    (hleft : MonotoneOn (S 0) (Iic (3 ^ n))) (hright : MonotoneOn (S (3 ^ n)) (Iic (3 ^ n)))
    {u lo hi : ℝ} (hu : u ∈ Ico (0 : ℝ) 1) (hregular : ∀ a, u ≠ h a)
    {e g : Vertex n × Vertex n}
    (he : TileMarked h hS.faceValues ({u} ×ˢ Icc lo hi) e)
    (hg : TileMarked h hS.faceValues ({u} ×ˢ Icc lo hi) g) :
    let P := TileMarked h hS.faceValues ({u} ×ˢ Icc lo hi)
    ReflTransGen (fun a b ↦ P a ∧ P b ∧ TileEdgeLink a b) e g := by
  obtain ⟨l,r,_,_,w,_,hw⟩ := exists_vertical_slice_path hn hp hh hrange hS hheight hleft hright hu
  let P := TileMarked h hS.faceValues ({u} ×ˢ Icc lo hi)
  have hfollow (d : (verticalSliceGraph h u).Dart) (hd : d ∈ w.darts) :
      (dualFaceGraph n).Follows (voltageSliceCurrent h u) d.fst d.snd := (hw _ _).mpr ⟨d,hd,rfl,rfl⟩
  have hinc (d : (verticalSliceGraph h u).Dart) (hd : d ∈ w.darts) :
      hS.faceValues d.fst < hS.faceValues d.snd := follows_voltageSliceCurrent_stream_increasing hS (hfollow d hd)
  have hequiv (e : Vertex n × Vertex n) : voltageSliceCurrent h u e ≠ 0 ↔ u ∈ uIcc (h e.1) (h e.2) := by
    refine (levelStep_sub_ne_zero_iff u (h e.1) (h e.2)).trans
      ⟨fun h ↦ Ico_subset_Icc_self h,fun h' ↦ ?_⟩
    refine ⟨h'.1,lt_of_le_of_ne h'.2 ?_⟩
    rw [max_def]
    split_ifs
    · exact hregular e.2
    · exact hregular e.1
  have hP (d : (verticalSliceGraph h u).Dart) (hd : d ∈ w.darts)
      (hI : (Icc lo hi ∩ Icc (hS.faceValues d.fst) (hS.faceValues d.snd)).Nonempty) :
      P (verticalDartEdge h u d) := by
    obtain ⟨v,hv,hvd⟩ := hI
    obtain ⟨hm,hne,_,_,hend⟩ := verticalDartEdge_properties hS (hfollow d hd)
    exact ⟨hm,⟨(u,v),⟨(hequiv _).mp hne,hend ▸ hvd⟩,rfl,hv⟩⟩
  have hlabel (e : Vertex n × Vertex n) (he : P e) :
      ∃ d ∈ w.darts, verticalDartEdge h u d = e ∧
        (Icc lo hi ∩ Icc (hS.faceValues d.fst) (hS.faceValues d.snd)).Nonempty := by
    obtain ⟨hm,⟨⟨u',v⟩,htu,huu,hv⟩⟩ := he
    have huEq : u' = u := huu
    subst u'
    have hne := (hequiv e).mpr htu.1
    obtain ⟨d,hd,h₀,h₁⟩ := (hw _ _).mp (voltageSliceEnds_follows hm hne)
    obtain ⟨hm',hne',hends,_,hI⟩ := verticalDartEdge_properties hS (hfollow d hd)
    have hstart : (voltageSliceEnds h u (verticalDartEdge h u d)).1 = (voltageSliceEnds h u e).1 :=
      (congrArg Prod.fst hends).trans h₀
    have heq := eq_of_voltageSliceEdges_same_start hn hp hh hS hheight.le hu hm' hm hne' hne hstart
    rw [heq] at hI
    exact ⟨d,hd,heq,⟨v,hv,hI ▸ htu.2⟩⟩
  obtain ⟨d,hd,hed,hdI⟩ := hlabel e he
  obtain ⟨v,hv,hgv,hvI⟩ := hlabel g hg
  rw [← hed,← hgv]
  refine reflTransGen_labels_of_marked_increasing_darts hS.faceValues (verticalDartEdge h u) P
    TileEdgeLink tileEdgeLink_symm w hinc ?_ hP hd hv hdI hvI
  intro d hd e he hde
  have h₀ := (verticalDartEdge_properties hS (hfollow d hd)).2.2.2.1
  have h₁ := (verticalDartEdge_properties hS (hfollow e he)).2.2.2.1
  exact Or.inr ⟨d.snd,by rw [h₀]; exact Or.inr rfl,by rw [h₁,hde]; exact Or.inl rfl⟩

end AttainmentCarpet
