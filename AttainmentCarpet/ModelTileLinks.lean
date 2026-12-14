module

public import AttainmentCarpet.SubcellInteriorFaces
public import AttainmentCarpet.RectangleMarkedTiles
public import AttainmentCarpet.FaceCellSupport

/-!
# A marked-edge link out of a buffered model edge

The next original edge in a tile path is still a model edge. A shared
vertex is handled by the side adjacency, and a shared face by saturation.
-/

public section

open Set Relation

namespace AttainmentCarpet

theorem subcellFace_eq_of_interior_eq {k m : ℕ} (A : Vertex k) {u v : GridCorner m}
    (hu : u.StrictInterior) (h : subcellFace A (Quot.mk _ u) = subcellFace A (Quot.mk _ v)) :
    (Quot.mk MissingPrimalEdge u : GridFace m) = Quot.mk _ v := by
  have he : subcellFace A (Quot.mk _ u) = Quot.mk _ (subcellCorner A v) := h
  obtain ⟨w,_,hEq,hw⟩ := subcellFace_interior_representative A hu he
  exact (subcellCorner_injective A hEq) ▸ hw.symm

private theorem mem_range_subcellEdge_of_adjacent_to_buffered_cell {k m : ℕ} (A : Vertex k)
    {a : Vertex m} (ha : ∀ l, 0 < gridIndex a l ∧ gridIndex a l+1 < 3^m)
    (f : ↥(edges (k+m))) (hf : subcellVertex A a ∈ ({f.val.1,f.val.2} : Set _)) :
    f ∈ range (subcellEdge A) := by
  have h₀ : ∀ l, 3^m*gridIndex A l < gridIndex (subcellVertex A a) l ∧
      gridIndex (subcellVertex A a) l+1 < 3^m*gridIndex A l+3^m := by
    intro l
    rw [gridIndex_subcellVertex]
    have := ha l
    omega
  have he := (Finset.mem_filter.mp f.property).2
  have hℓ (l : Fin 2) : gridIndex f.val.1 l ≤ gridIndex f.val.2 l ∧
      gridIndex f.val.2 l ≤ gridIndex f.val.1 l+1 := by
    rcases he with ⟨hx,hy⟩ | ⟨hy,hx⟩
    · fin_cases l
      · change f.val.1.val.1.val ≤ f.val.2.val.1.val ∧ f.val.2.val.1.val ≤ f.val.1.val.1.val+1
        omega
      · change f.val.1.val.2.val ≤ f.val.2.val.2.val ∧ f.val.2.val.2.val ≤ f.val.1.val.2.val+1
        omega
    · fin_cases l
      · change f.val.1.val.1.val ≤ f.val.2.val.1.val ∧ f.val.2.val.1.val ≤ f.val.1.val.1.val+1
        omega
      · change f.val.1.val.2.val ≤ f.val.2.val.2.val ∧ f.val.2.val.2.val ≤ f.val.1.val.2.val+1
        omega
  have hboth (l : Fin 2) :
      (3^m*gridIndex A l ≤ gridIndex f.val.1 l ∧ gridIndex f.val.1 l < 3^m*gridIndex A l+3^m) ∧
      (3^m*gridIndex A l ≤ gridIndex f.val.2 l ∧ gridIndex f.val.2 l < 3^m*gridIndex A l+3^m) := by
    have h := h₀ l
    have hh := hℓ l
    rcases mem_insert_iff.mp hf with hEq | hEq
    · rw [hEq] at h
      omega
    · rw [mem_singleton_iff.mp hEq] at h
      omega
  obtain ⟨u,hu⟩ := (mem_range_subcellVertex_iff A f.val.1).mpr (fun l ↦ (hboth l).1)
  obtain ⟨v,hv⟩ := (mem_range_subcellVertex_iff A f.val.2).mpr (fun l ↦ (hboth l).2)
  have hE : (u,v) ∈ edges m := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (isSideEdge_subcellVertex_iff A u v).mp (by rwa [hu,hv])⟩
  exact ⟨⟨(u,v),hE⟩,Subtype.ext (Prod.ext hu hv)⟩

theorem strictInterior_corners_of_buffered {m : ℕ} (e : ↥(edges m))
    (he : ∀ l, 0 < gridIndex e.val.1 l ∧ gridIndex e.val.1 l+1 < 3^m) :
    (leftCorner e.val).StrictInterior ∧ (rightCorner e.val).StrictInterior := by
  have h₀ := he 0
  have h₁ := he 1
  change 0 < e.val.1.val.1.val ∧ e.val.1.val.1.val+1 < 3^m at h₀
  change 0 < e.val.1.val.2.val ∧ e.val.1.val.2.val+1 < 3^m at h₁
  have ⟨hL,_,hR,_⟩ := cellTouchesCorner_left_right e
  obtain ⟨_,_,_,_⟩ := hL
  obtain ⟨_,_,_,_⟩ := hR
  unfold GridCorner.StrictInterior
  omega

theorem modelTileLink_lifts {k m : ℕ} (A : Vertex k) (e : ↥(edges m)) (g : ↥(edges (k+m)))
    (h₁ : ∀ l, 0 < gridIndex e.val.1 l ∧ gridIndex e.val.1 l+1 < 3^m)
    (h₂ : ∀ l, 0 < gridIndex e.val.2 l ∧ gridIndex e.val.2 l+1 < 3^m)
    (h : TileEdgeLink (subcellEdge A e).val g.val) :
    ∃ f : ↥(edges m), subcellEdge A f = g ∧ TileEdgeLink e.val f.val := by
  have ⟨hL,hR⟩ := strictInterior_corners_of_buffered e h₁
  rcases h with ⟨a,ha,hg⟩ | ⟨f,hfe,hfg⟩
  · have hm : g ∈ range (subcellEdge A) := by
      rcases mem_insert_iff.mp ha with he | he
      · exact mem_range_subcellEdge_of_adjacent_to_buffered_cell A h₁ g
          ((show a = subcellVertex A e.val.1 from he) ▸ hg)
      · exact mem_range_subcellEdge_of_adjacent_to_buffered_cell A h₂ g
          ((show a = subcellVertex A e.val.2 from mem_singleton_iff.mp he) ▸ hg)
    obtain ⟨f,rfl⟩ := hm
    have he (v : Vertex (k+m)) (hv : v ∈ ({(subcellEdge A e).val.1,(subcellEdge A e).val.2} : Set _)) :
        ∃ w ∈ ({e.val.1,e.val.2} : Set _), subcellVertex A w = v := by
      rcases mem_insert_iff.mp hv with h | h
      · exact ⟨_,mem_insert _ _,h.symm⟩
      · exact ⟨_,mem_insert_of_mem _ (mem_singleton _),(mem_singleton_iff.mp h).symm⟩
    obtain ⟨w,hw,hwa⟩ := he a ha
    have hf : w ∈ ({f.val.1,f.val.2} : Set _) := by
      rcases mem_insert_iff.mp hg with h | h
      · exact mem_insert_iff.mpr (Or.inl (injective_subcellVertex A (hwa.trans h)))
      · exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr
          (injective_subcellVertex A (hwa.trans (mem_singleton_iff.mp h)))))
    exact ⟨f,rfl,Or.inl ⟨w,hw,hf⟩⟩
  · obtain ⟨u,hu,huc,heq⟩ : ∃ u : GridCorner m, u.StrictInterior ∧
      Quot.mk _ u ∈ ({leftFace e.val,rightFace e.val} : Set (GridFace m)) ∧ subcellFace A (Quot.mk _ u) = f := by
      rcases mem_insert_iff.mp hfe with hl | hr
      · exact ⟨leftCorner e.val,hL,mem_insert _ _,(subcellFace_leftFace A e).trans hl.symm⟩
      · exact ⟨rightCorner e.val,hR,mem_insert_of_mem _ (mem_singleton _),
          (subcellFace_rightFace A e).trans (mem_singleton_iff.mp hr).symm⟩
    have hg : leftFace g.val = subcellFace A (Quot.mk _ u) ∨ rightFace g.val = subcellFace A (Quot.mk _ u) := by
      rw [heq]
      rcases mem_insert_iff.mp hfg with hl | hr
      · exact Or.inl hl.symm
      · exact Or.inr (mem_singleton_iff.mp hr).symm
    obtain ⟨v,rfl⟩ := mem_range_subcellEdge_of_interior_face A hu g hg
    have hv : Quot.mk _ u ∈ ({leftFace v.val,rightFace v.val} : Set (GridFace m)) := by
      rcases hg with h | h
      · rw [← subcellFace_leftFace] at h
        exact mem_insert_iff.mpr (Or.inl (subcellFace_eq_of_interior_eq A hu h.symm))
      · rw [← subcellFace_rightFace] at h
        exact mem_insert_iff.mpr (Or.inr (mem_singleton_iff.mpr (subcellFace_eq_of_interior_eq A hu h.symm)))
    exact ⟨v,rfl,Or.inr ⟨_,huc,hv⟩⟩

theorem exists_first_marked_exit {E : Type*} {P G : E → Prop} {R : E → E → Prop} {a b : E}
    (h : ReflTransGen (fun u v ↦ P u ∧ P v ∧ R u v) a b) (ha : G a) (hb : ¬ G b) :
    ∃ u v, P u ∧ P v ∧ G u ∧ ¬ G v ∧ R u v := by
  induction h with
  | refl => exact (hb ha).elim
  | @tail x y _ hxy ih =>
    by_cases hg : G x
    · exact ⟨x,y,hxy.1,hxy.2.1,hg,hb,hxy.2.2⟩
    · exact ih hg

end AttainmentCarpet
