module

public import AttainmentCarpet.MarkedSliceConnectivity
public import AttainmentCarpet.HorizontalSlices

/-!
# Connected marked tiles on a horizontal section

A regular horizontal segment meets a contiguous part of the primal
slice path. The original edges in that portion are connected by steps
through shared vertices.
-/

public section

open Set Relation SimpleGraph

namespace AttainmentCarpet

/-- Two original edges meet at a vertex or along one face class. -/
@[expose] def TileEdgeLink {n : ℕ} (e g : Vertex n × Vertex n) : Prop :=
  (∃ a : Vertex n, a ∈ ({e.1,e.2} : Set (Vertex n)) ∧ a ∈ ({g.1,g.2} : Set (Vertex n))) ∨
    (∃ a : GridFace n, a ∈ ({leftFace e,rightFace e} : Set (GridFace n)) ∧
      a ∈ ({leftFace g,rightFace g} : Set (GridFace n)))

theorem tileEdgeLink_symm {n : ℕ} : Std.Symm (@TileEdgeLink n) :=
  ⟨fun _ _ h ↦ h.elim (fun ⟨a,ha,hb⟩ ↦ Or.inl ⟨a,hb,ha⟩) (fun ⟨a,ha,hb⟩ ↦ Or.inr ⟨a,hb,ha⟩)⟩

/-- The marked edges have closed tiles meeting the indicated set. -/
@[expose] def TileMarked {n : ℕ} (h : Vertex n → ℝ) (s : GridFace n → ℝ)
    (Q : Set (ℝ × ℝ)) (e : Vertex n × Vertex n) : Prop :=
  e ∈ edges n ∧ (edgeTile h s e ∩ Q).Nonempty

private theorem not_mem_edges_swap {n : ℕ} {a b : Vertex n} (h : (a,b) ∈ edges n) :
    (b,a) ∉ edges n := by
  intro h'
  have ha := (Finset.mem_filter.mp h).2
  have hb := (Finset.mem_filter.mp h').2
  change IsSideEdge a b at ha
  change IsSideEdge b a at hb
  rcases ha with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩ <;> rcases hb with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩ <;>
    have h₅ := congrArg Fin.val h₂ <;> have h₆ := congrArg Fin.val h₄ <;> omega

/-- The original positive-coordinate edge underlying a primal dart. -/
@[expose] noncomputable def primalDartEdge {n : ℕ} (d : (sideGraph n).Dart) : Vertex n × Vertex n := by
  classical
  exact if (d.fst,d.snd) ∈ edges n then (d.fst,d.snd) else (d.snd,d.fst)

theorem primalDartEdge_eq_of_forward {n : ℕ} {d : (sideGraph n).Dart} (h : (d.fst,d.snd) ∈ edges n) :
    primalDartEdge d = (d.fst,d.snd) := ite_eq_left h

theorem primalDartEdge_eq_of_backward {n : ℕ} {d : (sideGraph n).Dart} (h : (d.snd,d.fst) ∈ edges n) :
    primalDartEdge d = (d.snd,d.fst) := ite_eq_right (not_mem_edges_swap h)

theorem primalDartEdge_vertices {n : ℕ} (d : (sideGraph n).Dart) :
    ({(primalDartEdge d).1,(primalDartEdge d).2} : Set (Vertex n)) = {d.fst,d.snd} := by
  classical
  unfold primalDartEdge
  split_ifs
  · rfl
  · exact pair_comm _ _

private theorem primalDartEdge_properties {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    {v : ℝ} {d : (sideGraph n).Dart} (hd : FollowsCurrent (sliceCurrent S v) d.fst d.snd) :
    primalDartEdge d ∈ edges n ∧ (sliceCurrent S v (primalDartEdge d) ≠ 0) ∧
      uIcc (h (primalDartEdge d).1) (h (primalDartEdge d).2) = Icc (h d.fst) (h d.snd) := by
  have hh := follows_sliceCurrent_voltage_increasing hp hS hd
  rcases hd with ⟨hm,hp⟩ | ⟨hm,hn⟩
  · rw [primalDartEdge_eq_of_forward hm]
    exact ⟨hm,hp.ne',uIcc_of_le hh.le⟩
  · rw [primalDartEdge_eq_of_backward hm]
    exact ⟨hm,hn.ne,uIcc_of_ge hh.le⟩

theorem horizontal_segment_marked_tiles_connected {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc 0 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    {v lo hi : ℝ} (hv : v ∈ Ico (S 0 0) (S 0 (3 ^ n))) (hregular : ∀ a, v ≠ hS.faceValues a)
    {e g : Vertex n × Vertex n}
    (he : TileMarked h hS.faceValues (Icc lo hi ×ˢ {v}) e)
    (hg : TileMarked h hS.faceValues (Icc lo hi ×ˢ {v}) g) :
    let P := TileMarked h hS.faceValues (Icc lo hi ×ˢ {v})
    ReflTransGen (fun a b ↦ P a ∧ P b ∧ TileEdgeLink a b) e g := by
  obtain ⟨l,r,_,_,w,_,hw⟩ := exists_horizontal_slice_path hn hp hh hrange hS hv
  let P := TileMarked h hS.faceValues (Icc lo hi ×ˢ {v})
  have hfollow (d : (sideGraph n).Dart) (hd : d ∈ w.darts) :
      FollowsCurrent (sliceCurrent S v) d.fst d.snd := (hw _ _).mpr ⟨d,hd,rfl,rfl⟩
  have hinc (d : (sideGraph n).Dart) (hd : d ∈ w.darts) :
      h d.fst < h d.snd := follows_sliceCurrent_voltage_increasing hp hS (hfollow d hd)
  have hequiv (e : Vertex n × Vertex n) :
      sliceCurrent S v e ≠ 0 ↔ v ∈ uIcc (hS.faceValues (rightFace e)) (hS.faceValues (leftFace e)) := by
    have hh := sliceCurrent_ne_zero_iff S v e
    simp only [uIcc,rightFace,leftFace,IsGridStream.faceValues_mk] at *
    refine hh.trans ⟨fun h ↦ Ico_subset_Icc_self h,fun hv' ↦ ⟨hv'.1,lt_of_le_of_ne hv'.2 ?_⟩⟩
    rw [max_def]
    split_ifs
    · exact hregular (leftFace e)
    · exact hregular (rightFace e)
  have hP (d : (sideGraph n).Dart) (hd : d ∈ w.darts)
      (hI : (Icc lo hi ∩ Icc (h d.fst) (h d.snd)).Nonempty) : P (primalDartEdge d) := by
    obtain ⟨u,hu,hud⟩ := hI
    obtain ⟨hm,hne,hend⟩ := primalDartEdge_properties hp hS (hfollow d hd)
    exact ⟨hm,⟨(u,v),⟨hend ▸ hud,(hequiv _).mp hne⟩,hu,rfl⟩⟩
  have hlabel (e : Vertex n × Vertex n) (he : P e) :
      ∃ d ∈ w.darts, primalDartEdge d = e ∧ (Icc lo hi ∩ Icc (h d.fst) (h d.snd)).Nonempty := by
    obtain ⟨hm,⟨⟨u,v'⟩,htu,hu,hvv⟩⟩ := he
    have hvEq : v' = v := hvv
    subst v'
    have hne := (hequiv e).mpr htu.2
    have hD (d : (sideGraph n).Dart) (hd : d ∈ w.darts) (he : primalDartEdge d = e) :
        (Icc lo hi ∩ Icc (h d.fst) (h d.snd)).Nonempty := by
      have hh := (primalDartEdge_properties hp hS (hfollow d hd)).2.2
      rw [he] at hh
      exact ⟨u,hu,hh ▸ htu.1⟩
    rcases lt_or_gt_of_ne hne with hn | hp
    · obtain ⟨d,hd,h₀,h₁⟩ := (hw e.2 e.1).mp (Or.inr ⟨hm,hn⟩)
      have hm' : (d.snd,d.fst) ∈ edges n := by rw [h₀,h₁]; exact hm
      have he : primalDartEdge d = e := by rw [primalDartEdge_eq_of_backward hm',h₀,h₁]
      exact ⟨d,hd,he,hD d hd he⟩
    · obtain ⟨d,hd,h₀,h₁⟩ := (hw e.1 e.2).mp (Or.inl ⟨hm,hp⟩)
      have hm' : (d.fst,d.snd) ∈ edges n := by rw [h₀,h₁]; exact hm
      have he : primalDartEdge d = e := by rw [primalDartEdge_eq_of_forward hm',h₀,h₁]
      exact ⟨d,hd,he,hD d hd he⟩
  obtain ⟨d,hd,hed,hdI⟩ := hlabel e he
  obtain ⟨u,hu,hgu,huI⟩ := hlabel g hg
  rw [← hed,← hgu]
  refine reflTransGen_labels_of_marked_increasing_darts h primalDartEdge P TileEdgeLink tileEdgeLink_symm
    w hinc ?_ hP hd hu hdI huI
  intro d _ e _ hde
  exact Or.inl ⟨d.snd,by rw [primalDartEdge_vertices]; exact Or.inr rfl,
    by rw [hde,primalDartEdge_vertices]; exact Or.inl rfl⟩

end AttainmentCarpet
