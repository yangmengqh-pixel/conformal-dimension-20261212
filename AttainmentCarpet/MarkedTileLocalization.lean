module

public import AttainmentCarpet.ConvergentModelTiling
public import AttainmentCarpet.HoleCellContainment
public import AttainmentCarpet.CellBoundaries

/-!
# First-exit localization for a marked tile rectangle

A neighborhood containing the entire peripheral part of the relevant
fibre cannot be left by marked paths in sufficiently small rectangles.
-/

public section

open Set Filter Relation
open scoped Topology

namespace AttainmentCarpet

/-- Points coincide or lie on the same peripheral circle. -/
@[expose] def SamePeripheralClass (x y : Carpet) : Prop :=
  x = y ∨ ∃ (d : ℕ) (a : Vertex d),
    x ∈ (MissingBlock.center a.val).perimeter ∧ y ∈ (MissingBlock.center a.val).perimeter

theorem SamePeripheralClass.symm {x y : Carpet} (h : SamePeripheralClass x y) : SamePeripheralClass y x := by
  rcases h with he | ⟨d,a,hx,hy⟩
  · exact Or.inl he.symm
  · exact Or.inr ⟨d,a,hy,hx⟩

theorem SamePeripheralClass.trans {x y z : Carpet} (h : SamePeripheralClass x y)
    (h' : SamePeripheralClass y z) : SamePeripheralClass x z := by
  rcases h with rfl | ⟨d,a,hx,hy⟩
  · exact h'
  rcases h' with rfl | ⟨e,b,hy',hz⟩
  · exact Or.inr ⟨d,a,hx,hy⟩
  have he := MissingBlock.perimeter_eq_of_common_point
    (A := MissingBlock.center a.val) (B := MissingBlock.center b.val) a.property b.property hy hy'
  exact Or.inr ⟨d,a,hx,he.symm ▸ hz⟩

theorem SamePeripheralClass.mem_model_interior {k : ℕ} (A : Vertex k) {x y : Carpet}
    (hx : x ∈ gridCellInterior A) (h : SamePeripheralClass x y) : y ∈ gridCellInterior A := by
  rcases h with rfl | ⟨d,a,hx',hy⟩
  · exact hx
  · exact MissingBlock.center_perimeter_subset_of_meets_interior A a hx' hx hy

namespace ConvergentModelTiling

variable {K : Set Carpet} {F : Carpet → ℝ × ℝ}

/-- The marked original edge comes from a model midpoint in the neighborhood. -/
@[expose] def InModelNeighborhood (T : ConvergentModelTiling K F) (V : Set Carpet) (j : ℕ)
    (g : ↥(edges (T.k j+T.m j))) : Prop :=
  ∃ e : ↥(edges (T.m j)), subcellEdge (T.cell j) e = g ∧ edgeMidpointInCarpet e ∈ V

theorem eventually_all_marked_tiles_local (T : ConvergentModelTiling K F)
    (hF : ContinuousOn F K) {k : ℕ} (A : Vertex k)
    (hAK : gridCellInterior A ⊆ K)
    {V : Set Carpet} (hV : IsOpen V) (hVO : closure V ⊆ gridCellInterior A)
    {x : Carpet} (hx : x ∈ V)
    (hstable : ∀ u ∈ closure V, F u = F x → ∀ v, SamePeripheralClass u v → F v = F x → v ∈ V) :
    ∃ r > (0 : ℝ), ∀ᶠ j in atTop, ∀ e : ↥(edges (T.k j+T.m j)),
      (T.tile j e ∩ Metric.closedBall (F x) r).Nonempty → T.InModelNeighborhood V j e := by
  classical
  let O := gridCellInterior A
  have hO : IsOpen O := isOpen_gridCellInterior A
  have hxO : x ∈ O := hVO (subset_closure hx)
  let z := F x
  obtain ⟨e₀,z₀,hz₀,he₀,hz₀t⟩ := T.exists_tile_samples hF hO hAK hxO
  have hstart : ∀ᶠ j in atTop, edgeMidpointInCarpet (e₀ j) ∈ V :=
    he₀.eventually (hV.mem_nhds hx)
  by_contra! hbad
  let r (n : ℕ) := ((3 : ℝ)^n)⁻¹
  have hρ (n : ℕ) : 0 < r n := by dsimp [r]; positivity
  let Buffered (n : ℕ) := ∀ (a : Vertex n) (x : Carpet), x ∈ gridCellInCarpet a → x ∈ closure V →
    ∀ j, 0 < gridIndex a j ∧ gridIndex a j+1 < 3^n
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  have hBuf : ∀ᶠ j in atTop, Buffered (T.m j) :=
    T.depth.eventually (eventually_buffered_vertices_on_compact A isClosed_closure.isCompact hVO)
  have choiceSeq (n : ℕ) : ∃ᶠ j in atTop,
      (edgeMidpointInCarpet (e₀ j) ∈ V ∧ z₀ j ∈ Metric.closedBall z (r n) ∧ Buffered (T.m j)) ∧
      ∃ g : ↥(edges (T.k j+T.m j)), (T.tile j g ∩ Metric.closedBall z (r n)).Nonempty ∧
        ¬ T.InModelNeighborhood V j g := by
    have h := hbad (r n) (hρ n)
    have hf : ∃ᶠ j in atTop, ∃ g : ↥(edges (T.k j+T.m j)),
        (T.tile j g ∩ Metric.closedBall z (r n)).Nonempty ∧ ¬ T.InModelNeighborhood V j g := by
      simpa only [Filter.Frequently,not_forall,not_imp,z] using h
    exact (hf.and_eventually (hstart.and
      (((Metric.tendsto_nhds.mp hz₀t (r n) (hρ n)).mono (fun j h ↦ h.le)).and
        hBuf))).mono (fun _ h ↦ h.symm)
  obtain ⟨σ,hσ,hseq⟩ := extraction_forall_of_frequently choiceSeq
  have hstep (n : ℕ) : ∃ (e g : ↥(edges (T.m (σ n)))) (z₁ z₂ : ℝ × ℝ),
      edgeMidpointInCarpet e ∈ V ∧ edgeMidpointInCarpet g ∉ V ∧ TileEdgeLink e.val g.val ∧
      z₁ ∈ T.tile (σ n) (subcellEdge (T.cell (σ n)) e) ∧ z₁ ∈ Metric.closedBall z (r n) ∧
      z₂ ∈ T.tile (σ n) (subcellEdge (T.cell (σ n)) g) ∧ z₂ ∈ Metric.closedBall z (r n) := by
    obtain ⟨⟨he,hz,hm⟩,g,hg,hOut⟩ := hseq n
    have heM : T.InModelNeighborhood V (σ n) (subcellEdge (T.cell (σ n)) (e₀ (σ n))) := ⟨_,rfl,he⟩
    have hpath := T.marked_path (σ n) z (r n) _ g ⟨z₀ (σ n),hz₀ (σ n),hz⟩ hg
    obtain ⟨u,v,hu,hv,huIn,hvOut,hLink⟩ := exists_first_marked_exit hpath heM hOut
    obtain ⟨a,rfl,ha⟩ := huIn
    have hbuf₁ := hm a.val.1 (edgeMidpointInCarpet a)
      (edgeMidpointInCarpet_mem_cells a).1 (subset_closure ha)
    have hbuf₂ := hm a.val.2 (edgeMidpointInCarpet a)
      (edgeMidpointInCarpet_mem_cells a).2 (subset_closure ha)
    obtain ⟨b,rfl,hab⟩ := modelTileLink_lifts (T.cell (σ n)) a v hbuf₁ hbuf₂ hLink
    obtain ⟨z₁,h₁,hz₁⟩ := hu
    obtain ⟨z₂,h₂,hz₂⟩ := hv
    exact ⟨a,b,z₁,z₂,ha,fun hb ↦ hvOut ⟨b,rfl,hb⟩,hab,h₁,hz₁,h₂,hz₂⟩
  choose e g w₁ w₂ he hg hlink hw₁ hw₁z hw₂ hw₂z using hstep
  let q (j : ℕ) := (edgeMidpointInCarpet (e j),edgeMidpointInCarpet (g j))
  obtain ⟨⟨u,v⟩,τ,hτ,hlim⟩ := CompactSpace.tendsto_subseq q
  have hu := (continuous_fst.tendsto (u,v)).comp hlim
  have hv := (continuous_snd.tendsto (u,v)).comp hlim
  have huC : u ∈ closure V :=
    isClosed_closure.mem_of_tendsto hu (.of_forall fun j ↦ subset_closure (he (τ j)))
  have huO : u ∈ O := hVO huC
  let σ' := σ ∘ τ
  have hσ' : Tendsto σ' atTop atTop := hσ.tendsto_atTop.comp hτ.tendsto_atTop
  have huv : SamePeripheralClass u v :=
    linked_model_midpoint_limits (T.depth.comp hσ') (fun j ↦ e (τ j)) (fun j ↦ g (τ j))
      (.of_forall fun j ↦ hlink (τ j)) hu hv
  have hvO : v ∈ O := SamePeripheralClass.mem_model_interior A huO huv
  have wlim (w : ℕ → ℝ × ℝ) (hw : ∀ j, w j ∈ Metric.closedBall z (r j)) :
      Tendsto (w ∘ τ) atTop (𝓝 z) := by
    apply (Metric.tendsto_nhds.mpr ?_).comp hτ.tendsto_atTop
    intro ε hε
    filter_upwards [tendsto_grid_mesh_zero.eventually_lt_const hε] with j hj
    exact (Metric.mem_closedBall.mp (hw j)).trans_lt hj
  have huz : F u = z := tendsto_nhds_unique
    (T.tendsto_image_of_marked_model_tiles hF hO hAK hσ' (fun j ↦ e (τ j)) huO hu (w₁ ∘ τ)
      (fun j ↦ hw₁ (τ j))) (wlim w₁ hw₁z)
  have hvz : F v = z := tendsto_nhds_unique
    (T.tendsto_image_of_marked_model_tiles hF hO hAK hσ' (fun j ↦ g (τ j)) hvO hv (w₂ ∘ τ)
      (fun j ↦ hw₂ (τ j))) (wlim w₂ hw₂z)
  have hvV := hstable u huC huz v huv hvz
  obtain ⟨j,hj⟩ := (hv.eventually (hV.mem_nhds hvV)).exists
  exact hg (τ j) hj

end ConvergentModelTiling

end AttainmentCarpet
