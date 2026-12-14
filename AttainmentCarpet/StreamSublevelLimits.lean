module

public import AttainmentCarpet.FiniteSublevelCells
public import AttainmentCarpet.ContinuumLimits
public import AttainmentCarpet.SubcellFaces

/-!
# Boundary-reaching sublevels for limiting stream differences

Uniform convergence on each incident face controls the entire physical
union along a finite sublevel path, including the boundary face.
-/

public section

open Set Filter

namespace AttainmentCarpet

theorem exists_stream_sublevel_continuum_of_incident_limits
    (m : ℕ → ℕ) (g : ∀ j, GridFace (m j) → ℝ) (G : Carpet → ℝ) (hG : Continuous G)
    (hpath : ∀ j (f : GridFace (m j)), ∃ b ∈ boundaryFaces (m j),
      (dualFaceGraph (m j)).SublevelReachable (g j) f b)
    (hconv : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ (x : Carpet) (a : Vertex (m j)) (f : GridFace (m j)),
      x ∈ gridCellInCarpet a → CellTouchesFace a f → |g j f-G x| < ε)
    (x : Carpet) :
    ∃ C : Set Carpet, IsCompact C ∧ IsPreconnected C ∧ x ∈ C ∧
      (C ∩ gridPerimeterInCarpet (cornerVertex 0)).Nonempty ∧ ∀ y ∈ C, G y ≤ G x := by
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  apply exists_continuum_of_approximate_sublevels _ (isCompact_gridPerimeterInCarpet _).isClosed G hG x
  intro ε hε
  obtain ⟨j,hj⟩ := (hconv (ε/2) (half_pos hε)).exists
  obtain ⟨a,ha⟩ := exists_gridCellInCarpet_mem (m j) x
  let z : GridCorner (m j) := ⟨(gridIndex a 0,gridIndex a 1),a.val.1.isLt.le,a.val.2.isLt.le⟩
  let f : GridFace (m j) := Quot.mk _ z
  have haf : CellTouchesFace a f := ⟨z,⟨le_rfl,Nat.le_succ _,le_rfl,Nat.le_succ _⟩,rfl⟩
  obtain ⟨b,hb,hfb⟩ := hpath j f
  obtain ⟨C,hC,hConn,hCf,hCB,hlevel⟩ := exists_finite_sublevel_cells hb hfb
  refine ⟨C,hC,hConn,hCf (gridCell_subset_faceCellSupport haf ha),hCB,?_⟩
  intro y hy
  obtain ⟨f',hle,hyf⟩ := hlevel y hy
  obtain ⟨a',ha'⟩ := mem_iUnion.mp hyf
  have hxnear := abs_lt.mp (hj x a f ha haf)
  have hynear := abs_lt.mp (hj y a'.val f' ha' a'.property)
  linarith only [hxnear.2,hynear.1,hle]

theorem exists_stream_difference_sublevel_continuum {p a b : ℝ}
    (hp : 1 < p) (ha : 0 < a) (hb : 0 < b) (c : ℝ)
    (m : ℕ → ℕ) (hm : ∀ j, 0 < m j)
    (U V : ∀ j, Vertex (m j) → ℝ) (S T : ∀ j, GridFace (m j) → ℝ)
    (hS : ∀ j e, e ∈ edges (m j) → (dualFaceGraph (m j)).increment (S j) e =
      signedPower p (U j e.2-U j e.1))
    (hT : ∀ j e, e ∈ edges (m j) → (dualFaceGraph (m j)).increment (T j) e =
      signedPower p (V j e.2-V j e.1))
    (S₀ T₀ : Carpet → ℝ) (hS₀ : Continuous S₀) (hT₀ : Continuous T₀)
    (hconv : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ (x : Carpet) (u : Vertex (m j)) (f : GridFace (m j)),
      x ∈ gridCellInCarpet u → CellTouchesFace u f → |S j f - S₀ x| < ε ∧ |T j f - T₀ x| < ε)
    (x : Carpet) :
    let H y := a*S₀ y - b*T₀ y + c
    ∃ C : Set Carpet, IsCompact C ∧ IsPreconnected C ∧ x ∈ C ∧
      (C ∩ gridPerimeterInCarpet (cornerVertex 0)).Nonempty ∧ ∀ y ∈ C, H y ≤ H x := by
  let H (y : Carpet) := a*S₀ y - b*T₀ y + c
  let g (j : ℕ) (f : GridFace (m j)) := a*S j f-b*T j f+c
  have hH : Continuous H :=
    ((continuous_const.mul hS₀).sub (continuous_const.mul hT₀)).add continuous_const
  apply exists_stream_sublevel_continuum_of_incident_limits m g H hH
    (fun j f ↦ gridFaceComparison_sublevel (hm j) hp ha hb (U j) (V j) (S j) (T j) (hS j) (hT j) c f) _ x
  intro ε hε
  let δ := ε/(a+b)
  have hd : 0 < δ := div_pos hε (add_pos ha hb)
  filter_upwards [hconv δ hd] with j hj
  intro y u f hy hf
  obtain ⟨hs,ht⟩ := hj y u f hy hf
  change |a*S j f-b*T j f+c-(a*S₀ y-b*T₀ y+c)| < ε
  rw [show a*S j f-b*T j f+c-(a*S₀ y-b*T₀ y+c) =
    a*(S j f-S₀ y)-b*(T j f-T₀ y) by ring]
  calc
    _ ≤ |a*(S j f-S₀ y)| + |b*(T j f-T₀ y)| := abs_sub _ _
    _ = a*|S j f-S₀ y| + b*|T j f-T₀ y| := by rw [abs_mul,abs_mul,abs_of_pos ha,abs_of_pos hb]
    _ < a*δ+b*δ := add_lt_add (mul_lt_mul_of_pos_left hs ha) (mul_lt_mul_of_pos_left ht hb)
    _ = ε := by rw [← add_mul]; exact mul_div_cancel₀ _ (add_pos ha hb).ne'

theorem exists_stream_difference_superlevel_continuum {p a b : ℝ}
    (hp : 1 < p) (ha : 0 < a) (hb : 0 < b) (c : ℝ)
    (m : ℕ → ℕ) (hm : ∀ j, 0 < m j)
    (U V : ∀ j, Vertex (m j) → ℝ) (S T : ∀ j, GridFace (m j) → ℝ)
    (hS : ∀ j e, e ∈ edges (m j) → (dualFaceGraph (m j)).increment (S j) e =
      signedPower p (U j e.2-U j e.1))
    (hT : ∀ j e, e ∈ edges (m j) → (dualFaceGraph (m j)).increment (T j) e =
      signedPower p (V j e.2-V j e.1))
    (S₀ T₀ : Carpet → ℝ) (hS₀ : Continuous S₀) (hT₀ : Continuous T₀)
    (hconv : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ (x : Carpet) (u : Vertex (m j)) (f : GridFace (m j)),
      x ∈ gridCellInCarpet u → CellTouchesFace u f → |S j f - S₀ x| < ε ∧ |T j f - T₀ x| < ε)
    (x : Carpet) :
    let H y := a*S₀ y - b*T₀ y + c
    ∃ C : Set Carpet, IsCompact C ∧ IsPreconnected C ∧ x ∈ C ∧
      (C ∩ gridPerimeterInCarpet (cornerVertex 0)).Nonempty ∧ ∀ y ∈ C, H x ≤ H y := by
  have hconv' (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ (y : Carpet) (u : Vertex (m j)) (f : GridFace (m j)),
      y ∈ gridCellInCarpet u → CellTouchesFace u f → |T j f-T₀ y|<ε ∧ |S j f-S₀ y|<ε := by
    filter_upwards [hconv ε hε] with j hj
    exact fun y u f hy hf ↦ (hj y u f hy hf).symm
  obtain ⟨C,hC,hConn,hx,hCB,hsub⟩ :=
    exists_stream_difference_sublevel_continuum hp hb ha (-c) m hm V U T S hT hS T₀ S₀ hT₀ hS₀ hconv' x
  refine ⟨C,hC,hConn,hx,hCB,?_⟩
  intro y hy
  linarith only [hsub y hy]

end AttainmentCarpet
