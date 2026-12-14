module

public import AttainmentCarpet.PointTileClusters
public import AttainmentCarpet.IncidentVertexWalk

/-!
# Connecting a degenerate tile to a nondegenerate tile

If no nondegenerate incident tile contains a point represented at a
vertex corner, every incident tile is that same point. Propagating
this fact along the connected primal graph reaches a nonflat edge.
-/

public section

open Set Relation

namespace AttainmentCarpet

/-- A point is represented by the voltage and one corner stream of the cell. -/
@[expose] def IncidentCornerValue {n : ℕ} (h : Vertex n → ℝ) (S : ℕ → ℕ → ℝ)
    (a : Vertex n) (z : ℝ × ℝ) : Prop :=
  h a = z.1 ∧ ∃ i j : ℕ, i ≤ 1 ∧ j ≤ 1 ∧ S (a.val.1.val+i) (a.val.2.val+j) = z.2

private theorem rightCorner_offsets {n : ℕ} {a : Vertex n} {e : Vertex n × Vertex n}
    (he : e ∈ edges n) (ha : a ∈ ({e.1,e.2} : Set (Vertex n))) :
    ∃ i j : ℕ, i ≤ 1 ∧ j ≤ 1 ∧
      (rightCorner e).val = (a.val.1.val+i,a.val.2.val+j) := by
  have h := (Finset.mem_filter.mp he).2
  rw [mem_insert_iff,mem_singleton_iff] at ha
  rcases h with ⟨hx,hy⟩ | ⟨hy,hx⟩ <;> rcases ha with ha | ha <;> subst a
  · exact ⟨1,0,by decide,by decide,Prod.ext rfl (congrArg Fin.val hy)⟩
  · exact ⟨0,0,by decide,by decide,Prod.ext hx.symm rfl⟩
  · exact ⟨1,1,by decide,by decide,Prod.ext rfl hy⟩
  · exact ⟨1,0,by decide,by decide,Prod.ext (congrArg (fun x : Fin (3^n) ↦ x.val + 1) hx).symm rfl⟩

private theorem flat_edge_stream_eq {n : ℕ} {p : ℝ} {h : Vertex n → ℝ}
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    {e : Vertex n × Vertex n} (he : e ∈ edges n) (hf : h e.1 = h e.2) :
    hS.faceValues (leftFace e) = hS.faceValues (rightFace e) := by
  have heq : hS.faceValues (leftFace e) - hS.faceValues (rightFace e) =
      signedPower p (h e.2 - h e.1) := hS.rotatedCurrent_eq he
  rw [hf,sub_self,signedPower_zero] at heq
  exact sub_eq_zero.mp heq

theorem incidentCornerValue_of_flat_tile {n : ℕ} {p : ℝ} {h : Vertex n → ℝ} {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    {e : Vertex n × Vertex n} (he : e ∈ edges n) (hf : h e.1 = h e.2)
    {z : ℝ × ℝ} (hz : z ∈ edgeTile h hS.faceValues e)
    {a : Vertex n} (ha : a ∈ ({e.1,e.2} : Set (Vertex n))) :
    IncidentCornerValue h S a z := by
  have heq := flat_edge_stream_eq hS he hf
  have hz₀ : z.1 = h e.2 := by
    have h : z.1 ∈ uIcc (h e.1) (h e.2) := hz.1
    rwa [hf,uIcc_self,mem_singleton_iff] at h
  have hz₁ : z.2 = hS.faceValues (rightFace e) := by
    have h : z.2 ∈ uIcc (hS.faceValues (rightFace e)) (hS.faceValues (leftFace e)) := hz.2
    rwa [heq,uIcc_self,mem_singleton_iff] at h
  obtain ⟨i,j,hi,hj,hij⟩ := rightCorner_offsets he ha
  refine ⟨?_,i,j,hi,hj,?_⟩
  · rw [hz₀]
    rcases (mem_insert_iff.mp ha) with rfl | ha
    · exact hf
    · rw [mem_singleton_iff.mp ha]
  · have hh : S (rightCorner e).val.1 (rightCorner e).val.2 = z.2 := hz₁.symm
    rw [hij] at hh
    exact hh

theorem exists_nondegenerate_incident_tile_or_all_flat {n : ℕ} (hn : 0 < n) {p : ℝ}
    {h : Vertex n → ℝ} {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    {a : Vertex n} {z : ℝ × ℝ} (ha : IncidentCornerValue h S a z) :
    (∃ e ∈ edges n, a ∈ ({e.1,e.2} : Set (Vertex n)) ∧ h e.1 ≠ h e.2 ∧ z ∈ edgeTile h hS.faceValues e) ∨
    (∀ e ∈ edges n, a ∈ ({e.1,e.2} : Set (Vertex n)) → h e.1 = h e.2 ∧ z ∈ edgeTile h hS.faceValues e) := by
  by_cases hex : ∃ e ∈ edges n, a ∈ ({e.1,e.2} : Set (Vertex n)) ∧
      h e.1 ≠ h e.2 ∧ z ∈ edgeTile h hS.faceValues e
  · exact Or.inl hex
  right
  obtain ⟨hvol,i,j,hi,hj,hSij⟩ := ha
  have hAt (e : Vertex n × Vertex n) (ha : a ∈ ({e.1,e.2} : Set (Vertex n))) :
      z.1 ∈ uIcc (h e.1) (h e.2) := by
    rw [← hvol]
    rcases mem_insert_iff.mp ha with rfl | ha
    · exact left_mem_uIcc
    · rw [mem_singleton_iff.mp ha]
      exact right_mem_uIcc
  have hstay {s t : ℝ} (hst : IncidentVertexStreamStep a S s t) (hs : s = z.2) : t = z.2 := by
    obtain ⟨e,he,ha,heq⟩ := hst
    have hEq : uIcc (hS.faceValues (rightFace e)) (hS.faceValues (leftFace e)) = uIcc s t := heq
    have hz : z ∈ edgeTile h hS.faceValues e :=
      ⟨hAt e ha, by rw [hEq,← hs]; exact left_mem_uIcc⟩
    have hf : h e.1 = h e.2 := by by_contra he'; exact hex ⟨e,he,ha,he',hz⟩
    rw [flat_edge_stream_eq hS he hf,uIcc_self] at hEq
    have h₀ : s ∈ ({hS.faceValues (rightFace e)} : Set ℝ) := hEq ▸ (left_mem_uIcc : s ∈ uIcc s t)
    have h₁ : t ∈ ({hS.faceValues (rightFace e)} : Set ℝ) := hEq ▸ (right_mem_uIcc : t ∈ uIcc s t)
    exact (mem_singleton_iff.mp h₁).trans ((mem_singleton_iff.mp h₀).symm.trans hs)
  have hall (u v : ℕ) (hu : u ≤ 1) (hv : v ≤ 1) :
      S (a.val.1.val+u) (a.val.2.val+v) = z.2 := by
    have hpath {t : ℝ} (hw : ReflTransGen (IncidentVertexStreamStep a S)
        (S (a.val.1.val+i) (a.val.2.val+j)) t) : t = z.2 := by
      induction hw with
      | refl => exact hSij
      | tail _ hstep ih => exact hstay hstep ih
    exact hpath (incidentVertexStreamSteps hn hS a hi hj hu hv)
  intro e he hm
  obtain ⟨u,v,hu,hv,heq⟩ := rightCorner_offsets he hm
  have hsR : hS.faceValues (rightFace e) = z.2 := by
    change S (rightCorner e).val.1 (rightCorner e).val.2 = z.2
    rw [heq]
    exact hall u v hu hv
  have hz : z ∈ edgeTile h hS.faceValues e :=
    ⟨hAt e hm, by rw [← hsR]; exact left_mem_uIcc⟩
  exact ⟨by by_contra hf; exact hex ⟨e,he,hm,hf,hz⟩,hz⟩

theorem exists_nondegenerate_tile_reachable_at_point {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) {S : ℕ → ℕ → ℝ}
    (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    {z : ℝ × ℝ} {e : Vertex n × Vertex n} (he : e ∈ edges n) (hz : z ∈ edgeTile h hS.faceValues e) :
    let P := TileMarked h hS.faceValues {z}
    ∃ f ∈ edges n, z ∈ edgeTile h hS.faceValues f ∧ h f.1 ≠ h f.2 ∧
      ReflTransGen (fun a b ↦ P a ∧ P b ∧ TileEdgeLink a b) e f := by
  let P := TileMarked h hS.faceValues {z}
  let R (a b : Vertex n × Vertex n) := P a ∧ P b ∧ TileEdgeLink a b
  let Reach (a : Vertex n) := ∃ f ∈ edges n, z ∈ edgeTile h hS.faceValues f ∧
    a ∈ ({f.1,f.2} : Set (Vertex n)) ∧ ReflTransGen R e f
  change ∃ f ∈ edges n, z ∈ edgeTile h hS.faceValues f ∧ h f.1 ≠ h f.2 ∧ ReflTransGen R e f
  by_contra hNo
  have hnext (u v : Vertex n) (hu : Reach u) (huv : (sideGraph n).Adj u v) : Reach v := by
    obtain ⟨f,hf,hzf,huf,hR⟩ := hu
    have hflat : h f.1 = h f.2 := by
      by_contra hnf
      exact hNo ⟨f,hf,hzf,hnf,hR⟩
    have huC := incidentCornerValue_of_flat_tile hS hf hflat hzf huf
    have hinc (g : Vertex n × Vertex n) (hg : g ∈ edges n) (hu' : u ∈ ({g.1,g.2} : Set (Vertex n))) :
        z ∈ edgeTile h hS.faceValues g ∧ ReflTransGen R e g := by
      rcases exists_nondegenerate_incident_tile_or_all_flat hn hS huC with
        ⟨l,hl,huL,hneL,hzL⟩ | hall
      · exact False.elim (hNo ⟨l,hl,hzL,hneL,
          hR.tail ⟨⟨hf,z,hzf,rfl⟩,⟨hl,z,hzL,rfl⟩,Or.inl ⟨u,huf,huL⟩⟩⟩)
      · have hzg := (hall g hg hu').2
        exact ⟨hzg,hR.tail ⟨⟨hf,z,hzf,rfl⟩,⟨hg,z,hzg,rfl⟩,Or.inl ⟨u,huf,hu'⟩⟩⟩
    rcases (show IsSideEdge u v ∨ IsSideEdge v u from huv) with he' | he'
    · have hmem : (u,v) ∈ edges n := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he'⟩
      obtain ⟨hzg,hRg⟩ := hinc (u,v) hmem (Or.inl rfl)
      exact ⟨(u,v),hmem,hzg,Or.inr rfl,hRg⟩
    · have hmem : (v,u) ∈ edges n := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he'⟩
      obtain ⟨hzg,hRg⟩ := hinc (v,u) hmem (Or.inr rfl)
      exact ⟨(v,u),hmem,hzg,Or.inl rfl,hRg⟩
  have hAll (a : Vertex n) : Reach a := by
    have hstart : Reach e.1 := ⟨e,he,hz,Or.inl rfl,.refl⟩
    have hw := (SimpleGraph.reachable_iff_reflTransGen e.1 a).mp ((sideGraph_connected n).preconnected e.1 a)
    induction hw with
    | refl => exact hstart
    | tail _ hAdj ih => exact hnext _ _ ih hAdj
  have hflatAll (g : Vertex n × Vertex n) (hg : g ∈ edges n) : h g.1 = h g.2 := by
    obtain ⟨f,hf,hzf,huf,hR⟩ := hAll g.1
    have hflat : h f.1 = h f.2 := by by_contra hnf; exact hNo ⟨f,hf,hzf,hnf,hR⟩
    have hgC := incidentCornerValue_of_flat_tile hS hf hflat hzf huf
    rcases exists_nondegenerate_incident_tile_or_all_flat hn hS hgC with ⟨l,hl,huL,hneL,hzL⟩ | hall
    · exact False.elim (hNo ⟨l,hl,hzL,hneL,
        hR.tail ⟨⟨hf,z,hzf,rfl⟩,⟨hl,z,hzL,rfl⟩,Or.inl ⟨g.1,huf,huL⟩⟩⟩)
    · exact (hall g hg (Or.inl rfl)).1
  have hE : voltageEnergy p h = 0 := by
    unfold voltageEnergy
    exact Finset.sum_eq_zero fun g hg ↦ by
      rw [hflatAll g hg,sub_self,abs_zero,Real.zero_rpow (zero_lt_one.trans hp).ne']
  exact (voltageEnergy_pos (p := p) hh).ne' hE

theorem tiles_at_point_connected {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc 0 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 < S 0 (3 ^ n))
    (hleft : MonotoneOn (S 0) (Iic (3 ^ n))) (hright : MonotoneOn (S (3 ^ n)) (Iic (3 ^ n)))
    {z : ℝ × ℝ} {e g : Vertex n × Vertex n} (he : e ∈ edges n) (hg : g ∈ edges n)
    (hez : z ∈ edgeTile h hS.faceValues e) (hgz : z ∈ edgeTile h hS.faceValues g) :
    let P := TileMarked h hS.faceValues {z}
    ReflTransGen (fun a b ↦ P a ∧ P b ∧ TileEdgeLink a b) e g := by
  obtain ⟨f,hf,hfz,hf',hR⟩ := exists_nondegenerate_tile_reachable_at_point hn hp hh hS he hez
  obtain ⟨i,hi,hiz,hi',hQ⟩ := exists_nondegenerate_tile_reachable_at_point hn hp hh hS hg hgz
  let P := TileMarked h hS.faceValues {z}
  have hsym : Std.Symm (fun a b ↦ P a ∧ P b ∧ TileEdgeLink a b) :=
    ⟨fun _ _ h ↦ ⟨h.2.1,h.1,tileEdgeLink_symm.symm _ _ h.2.2⟩⟩
  exact hR.trans ((nondegenerate_tiles_at_point_connected hn hp hh hrange hS hheight hleft hright hf hi hfz hiz hf' hi').trans
    ((symmetric_reflTransGen_of_symmetric hsym).symm _ _ hQ))

end AttainmentCarpet
