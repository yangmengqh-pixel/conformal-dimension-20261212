module

public import AttainmentCarpet.LocalModelChart
public import AttainmentCarpet.ModelColumnTypes
public import AttainmentCarpet.FaceCellSupport
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Logarithmic columns on the whole model

Each segment is localized using a compact neighborhood of its full
preimage. The localization and the energy use the same cutoff plateau.
-/

public section

open Set Filter MeasureTheory
open scoped ENNReal

namespace AttainmentCarpet

theorem gridCellInCarpet_corner_zero : gridCellInCarpet (cornerVertex 0) = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  obtain ⟨a,ha⟩ := exists_gridCellInCarpet_mem 0 x
  have he : a = cornerVertex 0 := by
    apply Subtype.ext
    apply Prod.ext <;> apply Fin.ext <;> have := a.property <;> omega
  exact he ▸ ha

namespace ConvergentModelTiling

variable {F : Carpet → ℝ × ℝ}

theorem eventually_localize_whole_model_image (T : ConvergentModelTiling univ F)
    (hF : Continuous F)
    (hfinite : ∀ z ∈ F '' gridCellInterior (cornerVertex 0), (F ⁻¹' {z}).Finite)
    {B : Set (ℝ × ℝ)} (hB : IsCompact B) (hBI : B ⊆ F '' gridCellInterior (cornerVertex 0))
    {N : Set Carpet} (hN : IsOpen N) (hNB : F ⁻¹' B ⊆ N) :
    ∀ᶠ j in atTop, B ⊆ Ioo (T.lo j).1 (T.hi j).1 ×ˢ Ioo (T.lo j).2 (T.hi j).2 ∧
      ∀ e : ↥(edges (T.k j+T.m j)), (T.tile j e ∩ B).Nonempty → T.InModelNeighborhood N j e := by
  classical
  have localize (z : B) : ∃ r > (0 : ℝ), ∀ᶠ j in atTop,
      Metric.closedBall z.val r ⊆ Ioo (T.lo j).1 (T.hi j).1 ×ˢ Ioo (T.lo j).2 (T.hi j).2 ∧
      ∀ e : ↥(edges (T.k j+T.m j)),
        (T.tile j e ∩ Metric.closedBall z.val r).Nonempty → T.InModelNeighborhood N j e := by
    obtain ⟨x,hx,hxz⟩ := hBI z.property
    have hfin : {y | y ∈ gridCellInCarpet (cornerVertex 0) ∧ F y = F x}.Finite := by
      rw [gridCellInCarpet_corner_zero,hxz]
      simpa only [mem_univ,true_and,preimage_singleton] using hfinite z (hBI z.property)
    obtain ⟨_,r,hr,_,h⟩ := T.local_chart_at hF.continuousOn (cornerVertex 0)
      isOpen_univ Subset.rfl (subset_univ _) hx hfin hN
      (fun y _ hyF _ ↦ hNB (show F y ∈ B by rw [hyF,hxz]; exact z.property))
    exact ⟨r,hr,by simpa only [hxz] using h⟩
  choose r hr he using localize
  obtain ⟨C,hC⟩ := hB.elim_finite_subcover (fun z : B ↦ Metric.ball z.val (r z))
    (fun _ ↦ Metric.isOpen_ball) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z,hz⟩,Metric.mem_ball_self (hr ⟨z,hz⟩)⟩)
  filter_upwards [C.eventually_all.mpr (fun z _ ↦ he z)] with j hj
  refine ⟨?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,hy'⟩ := mem_iUnion₂.mp (hC hy)
    exact (hj z hz).1 (Metric.ball_subset_closedBall hy')
  · rintro e ⟨y,hy,hyB⟩
    obtain ⟨z,hz,hy'⟩ := mem_iUnion₂.mp (hC hyB)
    exact (hj z hz).2 e ⟨y,hy,Metric.ball_subset_closedBall hy'⟩

theorem ae_whole_model_column_log_bound_of_cutoff
    (T : ConvergentModelTiling univ F) (hF : Continuous F)
    (hfinite : ∀ z ∈ F '' gridCellInterior (cornerVertex 0), (F ⁻¹' {z}).Finite)
    (H : Carpet → ℝ) (hH : Continuous H) (hpos : ∀ x, 0 ≤ H x)
    (Hj : ∀ j, GridFace (T.m j) → ℝ) (G : ℝ × ℝ → ℝ)
    (Q : Set (ℝ × ℝ)) (hQ : Q ⊆ F '' gridCellInterior (cornerVertex 0))
    (hfib : ∀ x, F x ∈ Q → H x = G (F x))
    (hconv : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ x : Carpet, ∀ a : Vertex (T.m j),
      x ∈ gridCellInCarpet a → ∀ f, CellTouchesFace a f → |Hj j f-H x| < ε)
    (N : Set Carpet) (hN : IsOpen N) (hNQ : F ⁻¹' Q ⊆ N)
    (P : ∀ j, Finset (Vertex (T.m j) × Vertex (T.m j)))
    (hP : ∀ᶠ j in atTop, ∀ e : ↥(edges (T.m j)), edgeMidpointInCarpet e ∈ N → e.val ∈ P j)
    {C : ℝ≥0∞} (hC : C < ∞)
    (hbound : ∀ m : ℕ, liminf (fun j ↦ ∫⁻ t, T.modelColumnEnergy P Hj (1/((m:ℝ)+1)) j t) atTop ≤ C) :
    ∀ᵐ t : ℝ, ∃ M ≥ (0:ℝ), ∀ a b : ℝ, ({t} ×ˢ Icc a b) ⊆ Q → a < b →
      ∀ m : ℕ, (Real.log (G (t,b)+1/((m:ℝ)+1))-
        Real.log (G (t,a)+1/((m:ℝ)+1)))^2 ≤ (b-a)*M := by
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  let O := gridCellInterior (cornerVertex 0)
  have hO : IsOpen O := isOpen_gridCellInterior _
  have compactSeg (t a b : ℝ) : IsCompact ({t} ×ˢ Icc a b) :=
    isCompact_singleton.prod isCompact_Icc
  have localize (t a b : ℝ) (hseg : ({t} ×ˢ Icc a b) ⊆ Q) :
      ∀ᶠ j in atTop, ({t} ×ˢ Icc a b) ⊆ Ioo (T.lo j).1 (T.hi j).1 ×ˢ Ioo (T.lo j).2 (T.hi j).2 ∧
      ∀ e : ↥(edges (T.k j+T.m j)), (T.tile j e ∩ ({t} ×ˢ Icc a b)).Nonempty →
        ∃ d : ↥(edges (T.m j)), subcellEdge (T.cell j) d = e ∧
          (leftCorner d.val).StrictInterior ∧ (rightCorner d.val).StrictInterior ∧ d.val ∈ P j := by
    let B : Set (ℝ × ℝ) := {t} ×ˢ Icc a b
    have hB := compactSeg t a b
    have hBI := hseg.trans hQ
    have hE : IsCompact (F ⁻¹' B) := (hB.isClosed.preimage hF).isCompact
    have hEO : F ⁻¹' B ⊆ O := by
      intro x hx
      obtain ⟨y,hy,hyF⟩ := hBI hx
      have hfinite' : {z | z ∈ gridCellInCarpet (cornerVertex 0) ∧ F z = F y}.Finite := by
        rw [gridCellInCarpet_corner_zero]
        exact (hfinite (F y) (mem_image_of_mem F hy)).subset (fun _ hz ↦ hz.2)
      have h := (T.local_chart_at hF.continuousOn (cornerVertex 0) isOpen_univ
        Subset.rfl (subset_univ _) hy hfinite' isOpen_univ (fun _ _ _ _ ↦ mem_univ _)).1
      exact (h x (gridCellInCarpet_corner_zero.symm ▸ mem_univ x) hyF.symm).1
    have hEN : F ⁻¹' B ⊆ O ∩ N := fun _ hx ↦ ⟨hEO hx,hNQ (hseg hx)⟩
    obtain ⟨r,hr,hrN⟩ := hE.exists_cthickening_subset_open (hO.inter hN) hEN
    let W := Metric.thickening r (F ⁻¹' B)
    have hW : IsOpen W := Metric.isOpen_thickening
    have hEW : F ⁻¹' B ⊆ W := Metric.self_subset_thickening hr _
    have hW' : closure W ⊆ O ∩ N :=
      (closure_minimal (Metric.thickening_subset_cthickening _ _) Metric.isClosed_cthickening).trans hrN
    have hloc := T.eventually_localize_whole_model_image hF hfinite hB hBI hW hEW
    have hbuf := T.depth.eventually (eventually_buffered_vertices_on_compact (cornerVertex 0)
      (isClosed_closure.isCompact (s := closure W)) (hW'.trans inter_subset_left))
    filter_upwards [hloc,hbuf,hP] with j hj hjbuf hjP
    refine ⟨hj.1,?_⟩
    intro e he
    obtain ⟨d,hd,hdW⟩ := hj.2 e he
    have hdclose := subset_closure hdW
    obtain ⟨hL,hR⟩ := strictInterior_corners_of_buffered d (hjbuf d.val.1 _
      (edgeMidpointInCarpet_mem_cells d).1 hdclose)
    exact ⟨d,hd,hL,hR,hjP d (hW' hdclose).2⟩
  apply T.ae_model_column_log_bound (K' := univ) isCompact_univ Subset.rfl hF.continuousOn H hH.continuousOn Hj G Q P
    (hconv := fun ε hε ↦ (hconv ε hε).mono (fun _ hj x _ ↦ hj x))
    (hC := hC) (hbound := hbound)
  · intro z hz
    obtain ⟨x,hx,rfl⟩ := hQ hz
    rw [← hfib x hz]
    exact hpos x
  · intro z hz x _ hx
    rw [← hx] at hz ⊢
    exact hfib x hz
  · exact fun t a b hseg ↦ (localize t a b hseg).mono (fun _ h ↦ h.1)
  · intro t a b hseg
    filter_upwards [localize t a b hseg] with j hj e he
    obtain ⟨d,hd,hL,hR,hdP⟩ := hj.2 e he
    exact ⟨d,hd,mem_univ _,hL,hR,hdP⟩
  · intro ε hε
    filter_upwards [hconv ε hε] with j hj f
    obtain ⟨a,ha⟩ := exists_cellTouchesFace f
    let o : Carpet := ⟨0,outerPerimeter_subset_carpet ⟨by simp [stage],0,Or.inl rfl⟩⟩
    have hex : (gridCellInCarpet a).Nonempty := by
      rw [← range_gridMapOnCarpet]
      exact ⟨_,mem_range_self o⟩
    obtain ⟨x,hx⟩ := hex
    have h := (abs_lt.mp (hj x a hx f ha)).1
    linarith only [h,hpos x]

end ConvergentModelTiling

end AttainmentCarpet
