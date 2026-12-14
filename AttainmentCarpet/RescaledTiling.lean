module

public import AttainmentCarpet.RectangleMarkedTiles
public import AttainmentCarpet.RestrictedTiles
public import AttainmentCarpet.BoxBoundaryTiles

/-!
# Keeping whole tilings under positive affine normalization

The edges keep their original incidence. The normalized marks of a
rectangle can be joined in the intersection of its original image
with the whole tiling box.
-/

public section

open Function Relation Set

namespace AttainmentCarpet

structure TileCoordinates where
  voltageCenter : ℝ
  streamCenter : ℝ
  voltageScale : ℝ
  streamScale : ℝ
  voltageScale_pos : 0 < voltageScale
  streamScale_pos : 0 < streamScale

@[expose] noncomputable def TileCoordinates.normalize (P : TileCoordinates) (z : ℝ × ℝ) : ℝ × ℝ :=
  ((z.1-P.voltageCenter)/P.voltageScale,(z.2-P.streamCenter)/P.streamScale)

@[expose] def TileCoordinates.original (P : TileCoordinates) (z : ℝ × ℝ) : ℝ × ℝ :=
  (P.voltageScale*z.1+P.voltageCenter,P.streamScale*z.2+P.streamCenter)

theorem TileCoordinates.normalize_original (P : TileCoordinates) (z : ℝ × ℝ) :
    P.normalize (P.original z) = z := by
  apply Prod.ext
  · simp only [TileCoordinates.normalize,TileCoordinates.original,add_sub_cancel_right]
    rw [mul_comm,mul_div_cancel_right₀ _ P.voltageScale_pos.ne']
  · simp only [TileCoordinates.normalize,TileCoordinates.original,add_sub_cancel_right]
    rw [mul_comm,mul_div_cancel_right₀ _ P.streamScale_pos.ne']

theorem TileCoordinates.original_normalize (P : TileCoordinates) (z : ℝ × ℝ) :
    P.original (P.normalize z) = z := by
  apply Prod.ext
  · simp only [TileCoordinates.normalize,TileCoordinates.original,mul_div_cancel₀ _ P.voltageScale_pos.ne',
      sub_add_cancel]
  · simp only [TileCoordinates.normalize,TileCoordinates.original,mul_div_cancel₀ _ P.streamScale_pos.ne',
      sub_add_cancel]

private theorem affine_mem_Icc_iff {t : ℝ} (ht : 0 < t) (c a b x : ℝ) :
    t*x+c ∈ Icc a b ↔ x ∈ Icc ((a-c)/t) ((b-c)/t) := by
  rw [mem_Icc,mem_Icc,div_le_iff₀ ht,le_div_iff₀ ht]
  constructor
  · intro h
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩
  · intro h
    exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

private theorem affine_mem_uIcc_iff {t : ℝ} (ht : 0 < t) (c a b x : ℝ) :
    t*x+c ∈ uIcc a b ↔ x ∈ uIcc ((a-c)/t) ((b-c)/t) := by
  have h : Monotone (fun u : ℝ ↦ (u-c)/t) := fun _ _ hab ↦
    div_le_div_of_nonneg_right (sub_le_sub_right hab c) ht.le
  unfold uIcc
  rw [affine_mem_Icc_iff ht,← h.map_min,← h.map_max]

theorem TileCoordinates.original_mem_rectangle_iff (P : TileCoordinates) {a b c d : ℝ} {z : ℝ × ℝ} :
    P.original z ∈ Icc a b ×ˢ Icc c d ↔
      z ∈ Icc ((a-P.voltageCenter)/P.voltageScale) ((b-P.voltageCenter)/P.voltageScale) ×ˢ
        Icc ((c-P.streamCenter)/P.streamScale) ((d-P.streamCenter)/P.streamScale) := by
  exact and_congr (affine_mem_Icc_iff P.voltageScale_pos _ _ _ _)
    (affine_mem_Icc_iff P.streamScale_pos _ _ _ _)

theorem TileCoordinates.original_image_rectangle (P : TileCoordinates) (a b c d : ℝ) :
    P.original '' (Icc a b ×ˢ Icc c d) = Icc (P.voltageScale*a+P.voltageCenter)
      (P.voltageScale*b+P.voltageCenter) ×ˢ Icc (P.streamScale*c+P.streamCenter)
        (P.streamScale*d+P.streamCenter) := by
  have h (z : ℝ × ℝ) :
      P.original z ∈ Icc (P.voltageScale*a+P.voltageCenter) (P.voltageScale*b+P.voltageCenter) ×ˢ
        Icc (P.streamScale*c+P.streamCenter) (P.streamScale*d+P.streamCenter) ↔
        z ∈ Icc a b ×ˢ Icc c d := by
    rw [P.original_mem_rectangle_iff]
    simp only [add_sub_cancel_right,mul_comm P.voltageScale,
      mul_comm P.streamScale,mul_div_cancel_right₀ _ P.voltageScale_pos.ne',mul_div_cancel_right₀ _ P.streamScale_pos.ne']
  ext z
  constructor
  · rintro ⟨v,hv,rfl⟩
    exact (h v).mpr hv
  · intro hz
    refine ⟨P.normalize z,(h _).mp ?_,P.original_normalize z⟩
    rwa [P.original_normalize]

theorem TileCoordinates.original_mem_edgeTile_iff (P : TileCoordinates) {n : ℕ} (H : Vertex n → ℝ)
    (S : GridFace n → ℝ) (e : Vertex n × Vertex n) (z : ℝ × ℝ) :
    P.original z ∈ edgeTile H S e ↔
      z ∈ edgeTile (fun a ↦ (H a-P.voltageCenter)/P.voltageScale)
        (fun f ↦ (S f-P.streamCenter)/P.streamScale) e :=
  and_congr (affine_mem_uIcc_iff P.voltageScale_pos _ _ _ _)
    (affine_mem_uIcc_iff P.streamScale_pos _ _ _ _)

theorem TileCoordinates.original_mem_subcellTile_iff (P : TileCoordinates) {k m : ℕ}
    (A : Vertex k) (H : Vertex (k+m) → ℝ) (S : ℕ → ℕ → ℝ)
    {J : Vertex (k+m) × Vertex (k+m) → ℝ} (hS : IsGridStream J S)
    (e : ↥(edges m)) (z : ℝ × ℝ) :
    P.original z ∈ edgeTile H hS.faceValues (subcellEdge A e).val ↔
      z ∈ cornerTile (fun a ↦ (H (subcellVertex A a)-P.voltageCenter)/P.voltageScale)
        (fun i j ↦ (S (3^m*gridIndex A 0+i) (3^m*gridIndex A 1+j)-P.streamCenter)/P.streamScale) e.val := by
  rw [P.original_mem_edgeTile_iff]
  simp only [edgeTile,cornerTile,leftFace,rightFace,IsGridStream.faceValues_mk]
  rw [← subcellCorner_leftCorner A e,← subcellCorner_rightCorner A e]
  rfl

private theorem isPreconnected_inter_closed_rectangles (a b c d a' b' c' d' : ℝ) :
    IsPreconnected ((Icc a b ×ˢ Icc c d) ∩ (Icc a' b' ×ˢ Icc c' d')) := by
  rw [prod_inter_prod,Icc_inter_Icc,Icc_inter_Icc]
  exact isPreconnected_Icc.prod isPreconnected_Icc

theorem TileCoordinates.marked_tiles_connected_on_rectangle {n : ℕ} (P : TileCoordinates) (hn : 0 < n)
    {p : ℝ} (hp : 1 < p) {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc 0 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 < S 0 (3 ^ n))
    (hleft : MonotoneOn (S 0) (Iic (3 ^ n))) (hright : MonotoneOn (S (3 ^ n)) (Iic (3 ^ n)))
    {a b c d : ℝ} {e g : Vertex n × Vertex n}
    (he : TileMarked h hS.faceValues (P.original '' (Icc a b ×ˢ Icc c d)) e)
    (hg : TileMarked h hS.faceValues (P.original '' (Icc a b ×ˢ Icc c d)) g) :
    let M := TileMarked h hS.faceValues (P.original '' (Icc a b ×ˢ Icc c d))
    ReflTransGen (fun u v ↦ M u ∧ M v ∧ TileEdgeLink u v) e g := by
  let Q := P.original '' (Icc a b ×ˢ Icc c d)
  let box := Icc (0 : ℝ) 1 ×ˢ Icc (S 0 0) (S 0 (3^n))
  have hcover := edgeTiles_cover hn hp hh hrange hS hheight hleft hright
  have htrim (u : Vertex n × Vertex n) (hu : TileMarked h hS.faceValues Q u) :
      TileMarked h hS.faceValues (Q ∩ box) u := by
    obtain ⟨v,hv,hvQ⟩ := hu.2
    have hvB : v ∈ box := by
      change v ∈ Icc (0 : ℝ) 1 ×ˢ Icc (S 0 0) (S 0 (3^n))
      rw [← hcover]
      exact mem_iUnion₂.mpr ⟨u,hu.1,hv⟩
    exact ⟨hu.1,v,hv,hvQ,hvB⟩
  have hConn : IsPreconnected (Q ∩ box) := by
    dsimp only [Q,box]
    rw [P.original_image_rectangle]
    exact isPreconnected_inter_closed_rectangles _ _ _ _ _ _ _ _
  have hpath := marked_tiles_connected_on_preconnected_set hn hp hh hrange hS hheight hleft hright
    (inter_subset_right : Q ∩ box ⊆ box) hConn (htrim e he) (htrim g hg)
  have huntrim (u : Vertex n × Vertex n) (hu : TileMarked h hS.faceValues (Q ∩ box) u) :
      TileMarked h hS.faceValues Q u := by
    obtain ⟨v,hv,hvQ,_⟩ := hu.2
    exact ⟨hu.1,v,hv,hvQ⟩
  exact ReflTransGen.mono (fun u v h ↦ ⟨huntrim u h.1,huntrim v h.2.1,h.2.2⟩) _ _ hpath

theorem TileCoordinates.normalized_tiles_cover {n : ℕ} (P : TileCoordinates) (hn : 0 < n)
    {p : ℝ} (hp : 1 < p) {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc 0 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 < S 0 (3 ^ n))
    (hleft : MonotoneOn (S 0) (Iic (3 ^ n))) (hright : MonotoneOn (S (3 ^ n)) (Iic (3 ^ n))) :
    (⋃ e : ↥(edges n), P.original ⁻¹' edgeTile h hS.faceValues e.val) =
      Icc (P.normalize (0,S 0 0)).1 (P.normalize (1,S 0 (3^n))).1 ×ˢ
        Icc (P.normalize (0,S 0 0)).2 (P.normalize (1,S 0 (3^n))).2 := by
  have hcover := edgeTiles_cover hn hp hh hrange hS hheight hleft hright
  ext z
  simp only [TileCoordinates.normalize]
  rw [← P.original_mem_rectangle_iff]
  rw [← hcover]
  constructor
  · intro hz
    obtain ⟨e,he⟩ := mem_iUnion.mp hz
    exact mem_iUnion₂.mpr ⟨e.val,e.property,he⟩
  · intro hz
    obtain ⟨e,he,hez⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion.mpr ⟨⟨e,he⟩,hez⟩

theorem TileCoordinates.normalized_box_boundary_tile {n : ℕ} (P : TileCoordinates) (hn : 0 < n)
    {p : ℝ} {h : Vertex n → ℝ} (hh : HasElectrodeValues h)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    {z : ℝ × ℝ}
    (hz : z ∈ Icc (P.normalize (0,S 0 0)).1 (P.normalize (1,S 0 (3^n))).1 ×ˢ
        Icc (P.normalize (0,S 0 0)).2 (P.normalize (1,S 0 (3^n))).2)
    (hB : z.1 = (P.normalize (0,S 0 0)).1 ∨ z.1 = (P.normalize (1,S 0 (3^n))).1 ∨
      z.2 = (P.normalize (0,S 0 0)).2 ∨ z.2 = (P.normalize (1,S 0 (3^n))).2) :
    ∃ e : ↥(edges n), P.original z ∈ edgeTile h hS.faceValues e.val ∧
      (OnWholeGridBoundary e.val.1 ∨ OnWholeGridBoundary e.val.2) := by
  have hz' := P.original_mem_rectangle_iff.mpr hz
  have hB' : (P.original z).1 = 0 ∨ (P.original z).1 = 1 ∨
      (P.original z).2 = S 0 0 ∨ (P.original z).2 = S 0 (3^n) := by
    have h₀₁ := congrArg Prod.fst (P.original_normalize (0,S 0 0))
    have h₁₁ := congrArg Prod.fst (P.original_normalize (1,S 0 (3^n)))
    have h₀₂ := congrArg Prod.snd (P.original_normalize (0,S 0 0))
    have h₁₂ := congrArg Prod.snd (P.original_normalize (1,S 0 (3^n)))
    rcases hB with h | h | h | h
    · exact Or.inl ((congrArg (fun t ↦ P.voltageScale*t+P.voltageCenter) h).trans h₀₁)
    · exact Or.inr (Or.inl ((congrArg (fun t ↦ P.voltageScale*t+P.voltageCenter) h).trans h₁₁))
    · exact Or.inr (Or.inr (Or.inl ((congrArg (fun t ↦ P.streamScale*t+P.streamCenter) h).trans h₀₂)))
    · exact Or.inr (Or.inr (Or.inr ((congrArg (fun t ↦ P.streamScale*t+P.streamCenter) h).trans h₁₂)))
  obtain ⟨e,he,heB,hez⟩ := exists_whole_boundary_tile_at_box_boundary hn hh hS hz' hB'
  exact ⟨⟨e,he⟩,hez,heB⟩

private theorem product_closedBall_eq_rectangle (z : ℝ × ℝ) (r : ℝ) :
    Metric.closedBall z r = Icc (z.1-r) (z.1+r) ×ˢ Icc (z.2-r) (z.2+r) := by
  ext w
  rw [Metric.mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq,abs_le,abs_le,mem_prod,mem_Icc,mem_Icc]
  refine and_congr ?_ ?_ <;> constructor <;> intro h <;> constructor <;> linarith only [h.1,h.2]

private theorem lift_marked_path_to_edges {n : ℕ} {P : Vertex n × Vertex n → Prop}
    (hP : ∀ e, P e → e ∈ edges n) {e g : Vertex n × Vertex n}
    (h : ReflTransGen (fun u v ↦ P u ∧ P v ∧ TileEdgeLink u v) e g)
    (he : e ∈ edges n) (hg : g ∈ edges n) :
    ReflTransGen (fun u v : ↥(edges n) ↦ P u.val ∧ P v.val ∧ TileEdgeLink u.val v.val) ⟨e,he⟩ ⟨g,hg⟩ := by
  induction h with
  | refl => exact .refl
  | @tail u v _ huv ih => exact (ih (hP u huv.1)).tail huv

theorem TileCoordinates.normalized_marked_path {n : ℕ} (P : TileCoordinates) (hn : 0 < n)
    {p : ℝ} (hp : 1 < p) {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc 0 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 < S 0 (3 ^ n))
    (hleft : MonotoneOn (S 0) (Iic (3 ^ n))) (hright : MonotoneOn (S (3 ^ n)) (Iic (3 ^ n)))
    (z : ℝ × ℝ) (r : ℝ) (e g : ↥(edges n)) :
    let M (u : ↥(edges n)) := ((P.original ⁻¹' edgeTile h hS.faceValues u.val) ∩ Metric.closedBall z r).Nonempty
    M e → M g → ReflTransGen (fun u v ↦ M u ∧ M v ∧ TileEdgeLink u.val v.val) e g := by
  let Q := Metric.closedBall z r
  let M (u : ↥(edges n)) := ((P.original ⁻¹' edgeTile h hS.faceValues u.val) ∩ Q).Nonempty
  let N := TileMarked h hS.faceValues (P.original '' Q)
  have hmark (u : ↥(edges n)) : N u.val ↔ M u := by
    constructor
    · rintro ⟨_,v,hv,w,hw,rfl⟩
      exact ⟨w,hv,hw⟩
    · rintro ⟨w,hw,hwQ⟩
      exact ⟨u.property,P.original w,hw,w,hwQ,rfl⟩
  change M e → M g → ReflTransGen (fun u v ↦ M u ∧ M v ∧ TileEdgeLink u.val v.val) e g
  intro he hg
  have hpath : ReflTransGen (fun u v ↦ N u ∧ N v ∧ TileEdgeLink u v) e.val g.val := by
    have h₀ := (hmark e).mpr he
    have h₁ := (hmark g).mpr hg
    dsimp only [N,Q] at h₀ h₁ ⊢
    rw [product_closedBall_eq_rectangle] at h₀ h₁ ⊢
    exact P.marked_tiles_connected_on_rectangle hn hp hh hrange hS hheight hleft hright h₀ h₁
  exact ReflTransGen.mono (fun u v h ↦ ⟨(hmark u).mp h.1,(hmark v).mp h.2.1,h.2.2⟩) _ _
    (lift_marked_path_to_edges (fun _ h ↦ h.1) hpath e.property g.property)

end AttainmentCarpet
