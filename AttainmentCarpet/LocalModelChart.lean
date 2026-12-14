module

public import AttainmentCarpet.TileBoxLocalization

/-!
# Local chart fibres and the open image of the model interior

A finite fibre can be isolated near one peripheral class. The
first-exit theorem removes all other candidates for the same fibre.
-/

public section

open Set Filter
open scoped Topology

namespace AttainmentCarpet

private theorem exists_open_of_finite_closure_subset {X : Type*} [MetricSpace X]
    {E U : Set X} (hE : E.Finite) (hU : IsOpen U) (hEU : E ⊆ U) :
    ∃ V : Set X, IsOpen V ∧ E ⊆ V ∧ closure V ⊆ U := by
  have hdis : Disjoint E Uᶜ := Set.disjoint_left.mpr fun x hx hxe ↦ hxe (hEU hx)
  obtain ⟨V,W,hV,hW,hEV,hUW,hVW⟩ := normal_separation hE.isClosed hU.isClosed_compl hdis
  refine ⟨V,hV,hEV,(closure_minimal ?_ hW.isClosed_compl).trans ?_⟩
  · intro x hx hw
    exact Set.disjoint_left.mp hVW hx hw
  · intro x hx
    by_contra hxu
    exact hx (hUW hxu)

namespace ConvergentModelTiling

variable {K : Set Carpet} {F : Carpet → ℝ × ℝ}

theorem local_chart_at (T : ConvergentModelTiling K F)
    (hF : ContinuousOn F K) {k : ℕ} (A : Vertex k)
    {U : Set Carpet} (hU : IsOpen U) (hUK : U ⊆ K) (hAU : gridCellInCarpet A ⊆ U)
    {x : Carpet} (hx : x ∈ gridCellInterior A)
    (hfinite : {y | y ∈ gridCellInCarpet A ∧ F y = F x}.Finite)
    {N : Set Carpet} (hN : IsOpen N)
    (hNf : ∀ y ∈ gridCellInCarpet A, F y = F x → SamePeripheralClass x y → y ∈ N) :
    (∀ y ∈ gridCellInCarpet A, F y = F x → y ∈ gridCellInterior A ∧ SamePeripheralClass x y) ∧
      ∃ r > (0 : ℝ), Metric.closedBall (F x) r ⊆ F '' gridCellInterior A ∧
        ∀ᶠ j in atTop, Metric.closedBall (F x) r ⊆
          Ioo (T.lo j).1 (T.hi j).1 ×ˢ Ioo (T.lo j).2 (T.hi j).2 ∧
        ∀ e : ↥(edges (T.k j+T.m j)),
          (T.tile j e ∩ Metric.closedBall (F x) r).Nonempty → T.InModelNeighborhood N j e := by
  let O := gridCellInterior A
  let Z := {y | y ∈ gridCellInCarpet A ∧ F y = F x}
  let E := {y ∈ Z | SamePeripheralClass x y}
  have hE : E.Finite := hfinite.subset (fun _ hy ↦ hy.1)
  have hZE : (Z ∩ Eᶜ).Finite := hfinite.subset inter_subset_left
  let W := (O ∩ N) ∩ (Z ∩ Eᶜ)ᶜ
  have hW : IsOpen W := ((isOpen_gridCellInterior A).inter hN).inter hZE.isClosed.isOpen_compl
  have hEW : E ⊆ W := by
    intro y hy
    have hyo := SamePeripheralClass.mem_model_interior A hx hy.2
    exact ⟨⟨hyo,hNf _ hy.1.1 hy.1.2 hy.2⟩,fun h ↦ h.2 hy⟩
  obtain ⟨V,hV,hEV,hVW⟩ := exists_open_of_finite_closure_subset hE hW hEW
  have hVO : closure V ⊆ O := fun _ h ↦ (hVW h).1.1
  have hVN : V ⊆ N := fun _ h ↦ (hVW (subset_closure h)).1.2
  have hxV : x ∈ V := hEV ⟨⟨gridCellInterior_subset A hx,rfl⟩,Or.inl rfl⟩
  have hE' (y : Carpet) (hy : y ∈ closure V) (hyF : F y = F x) : y ∈ E := by
    have hyZ : y ∈ Z := ⟨gridCellInterior_subset A (hVO hy),hyF⟩
    by_contra hyE
    exact (hVW hy).2 ⟨hyZ,hyE⟩
  have hstable (u : Carpet) (hu : u ∈ closure V) (huF : F u = F x)
      (v : Carpet) (hv : SamePeripheralClass u v) (hvF : F v = F x) : v ∈ V :=
    hEV ⟨⟨gridCellInterior_subset A (SamePeripheralClass.mem_model_interior A (hVO hu) hv),hvF⟩,
      (hE' _ hu huF).2.trans hv⟩
  have hOK : O ⊆ K := (gridCellInterior_subset A).trans (hAU.trans hUK)
  obtain ⟨r,hr,hlocal⟩ := T.eventually_all_marked_tiles_local hF A hOK hV hVO hxV hstable
  have hFib (y : Carpet) (hy : y ∈ gridCellInCarpet A) (hyF : F y = F x) :
      y ∈ O ∧ SamePeripheralClass x y := by
    have hyC := T.preimage_in_closure_of_local_tiles hF hU hUK hr hlocal (hAU hy) hyF
    exact ⟨hVO hyC,(hE' _ hyC hyF).2⟩
  have hbox := T.eventually_closedBall_in_open_box hF A hOK hVO hx hr hlocal
  have hImg := T.closedBall_subset_image_of_local_tiles hF (hVO.trans hOK) hlocal
    (hbox.mono (fun j hj ↦ hj.trans (fun _ h ↦ ⟨Ioo_subset_Icc_self h.1,Ioo_subset_Icc_self h.2⟩)))
  refine ⟨hFib,r,hr,hImg.trans (image_mono hVO),?_⟩
  filter_upwards [hbox,hlocal] with j hjbox hjloc
  refine ⟨hjbox,?_⟩
  intro e he
  obtain ⟨a,ha,haV⟩ := hjloc e he
  exact ⟨a,ha,hVN haV⟩

theorem isOpen_model_image (T : ConvergentModelTiling K F)
    (hF : ContinuousOn F K) {k : ℕ} (A : Vertex k)
    {U : Set Carpet} (hU : IsOpen U) (hUK : U ⊆ K) (hAU : gridCellInCarpet A ⊆ U)
    (hfinite : ∀ z, {y | y ∈ gridCellInCarpet A ∧ F y = z}.Finite) :
    IsOpen (F '' gridCellInterior A) := by
  apply Metric.isOpen_iff.mpr
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨_,r,hr,hball,_⟩ := T.local_chart_at hF A hU hUK hAU hx (hfinite (F x)) isOpen_univ
    (fun _ _ _ _ ↦ mem_univ _)
  exact ⟨r,hr,Metric.ball_subset_closedBall.trans hball⟩

theorem eventually_localize_compact_image (T : ConvergentModelTiling K F)
    (hF : ContinuousOn F K) {k : ℕ} (A : Vertex k)
    {U : Set Carpet} (hU : IsOpen U) (hUK : U ⊆ K) (hAU : gridCellInCarpet A ⊆ U)
    (hfinite : ∀ z, {y | y ∈ gridCellInCarpet A ∧ F y = z}.Finite)
    {B : Set (ℝ × ℝ)} (hB : IsCompact B) (hBI : B ⊆ F '' gridCellInterior A)
    {N : Set Carpet} (hN : IsOpen N) (hNB : ∀ x ∈ gridCellInCarpet A, F x ∈ B → x ∈ N) :
    ∀ᶠ j in atTop, B ⊆ Ioo (T.lo j).1 (T.hi j).1 ×ˢ Ioo (T.lo j).2 (T.hi j).2 ∧
      ∀ e : ↥(edges (T.k j+T.m j)), (T.tile j e ∩ B).Nonempty → T.InModelNeighborhood N j e := by
  have localize (z : B) : ∃ r > (0 : ℝ), ∀ᶠ j in atTop,
      Metric.closedBall z.val r ⊆ Ioo (T.lo j).1 (T.hi j).1 ×ˢ Ioo (T.lo j).2 (T.hi j).2 ∧
      ∀ e : ↥(edges (T.k j+T.m j)), (T.tile j e ∩ Metric.closedBall z.val r).Nonempty →
        T.InModelNeighborhood N j e := by
    obtain ⟨x,hx,hxz⟩ := hBI z.property
    obtain ⟨_,r,hr,_,h⟩ := T.local_chart_at hF A hU hUK hAU hx (hfinite (F x)) hN
      (fun y hy hyF _ ↦ hNB y hy ((hyF.trans hxz).symm ▸ z.property))
    exact ⟨r,hr,by simpa only [hxz] using h⟩
  choose r hr he using localize
  obtain ⟨C,hC⟩ := hB.elim_finite_subcover (fun z : B ↦ Metric.ball z.val (r z))
    (fun _ ↦ Metric.isOpen_ball) (fun z hz ↦ mem_iUnion.mpr ⟨⟨z,hz⟩,Metric.mem_ball_self (hr ⟨z,hz⟩)⟩)
  have hev := C.eventually_all.mpr (fun z _ ↦ he z)
  filter_upwards [hev] with j hj
  refine ⟨?_,?_⟩
  · intro y hy
    obtain ⟨z,hz,hy'⟩ := mem_iUnion₂.mp (hC hy)
    exact (hj z hz).1 (Metric.ball_subset_closedBall hy')
  · intro e heB
    obtain ⟨y,hy,hyB⟩ := heB
    obtain ⟨z,hz,hy'⟩ := mem_iUnion₂.mp (hC hyB)
    exact (hj z hz).2 e ⟨y,hy,Metric.ball_subset_closedBall hy'⟩

end ConvergentModelTiling

end AttainmentCarpet
