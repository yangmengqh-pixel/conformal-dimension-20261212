module

public import AttainmentCarpet.ModelComparisonBottom
public import AttainmentCarpet.ModelComparisonEquality
public import AttainmentCarpet.NestedFaceIncidence

/-!
# Whole equilibrium tilings from simultaneous model restrictions

Each row retains its original graph. The selected cell and the
normalizations may vary with the row.
-/

public section

open Set Filter
open scoped BigOperators

namespace AttainmentCarpet

structure ModelTilingSource (p : ℝ) (m : ℕ → ℕ) where
  k : ℕ → ℕ
  cell : ∀ j, Vertex (k j)
  voltage : ∀ j, Vertex (k j+m j) → ℝ
  stream : ℕ → ℕ → ℕ → ℝ
  centerVoltage : ℕ → ℝ
  centerStream : ℕ → ℝ
  scale : ℕ → ℝ
  scale_pos : ∀ j, 0 < scale j
  electrode : ∀ j, HasElectrodeValues (voltage j)
  range_voltage : ∀ j a, voltage j a ∈ Icc 0 1
  is_stream : ∀ j, IsGridStream (fun e ↦ signedPower p (voltage j e.2-voltage j e.1)) (stream j)
  height : ∀ j, stream j 0 0 < stream j 0 (3^(k j+m j))
  left_mono : ∀ j, MonotoneOn (stream j 0) (Iic (3^(k j+m j)))
  right_mono : ∀ j, MonotoneOn (stream j (3^(k j+m j))) (Iic (3^(k j+m j)))

namespace ModelTilingSource

variable {p : ℝ} {m : ℕ → ℕ} (W : ModelTilingSource p m)

@[expose] noncomputable def coordinates (j : ℕ) : TileCoordinates :=
  ⟨W.centerVoltage j,W.centerStream j,W.scale j,(W.scale j)^(p-1),
    W.scale_pos j,Real.rpow_pos_of_pos (W.scale_pos j) _⟩

@[expose] noncomputable def voltageLabel (j : ℕ) (u : Vertex (m j)) : ℝ :=
  (W.voltage j (subcellVertex (W.cell j) u)-W.centerVoltage j)/W.scale j

@[expose] noncomputable def streamLabel (j : ℕ) (f : GridFace (m j)) : ℝ :=
  ((W.is_stream j).faceValues (subcellFace (W.cell j) f)-W.centerStream j)/(W.scale j)^(p-1)

theorem conjugate (j : ℕ) (e : Vertex (m j) × Vertex (m j)) (he : e ∈ edges (m j)) :
    (dualFaceGraph (m j)).increment (W.streamLabel j) e =
      signedPower p (W.voltageLabel j e.2-W.voltageLabel j e.1) :=
  faceIncrement_rescale_subcell (W.cell j) p (W.scale_pos j) _ _ _ _ (W.is_stream j) ⟨e,he⟩

/-- Incident convergence on the Euclidean carrier of the model. -/
@[expose] def IncidentLimit (F : Carpet → ℝ × ℝ) : Prop :=
  (∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ (x : Carpet) (u : Vertex (m j)), x ∈ gridCellInCarpet u →
    |W.voltageLabel j u-(F x).1| < ε) ∧
  (∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ (x : Carpet) (u : Vertex (m j)) (f : GridFace (m j)),
    x ∈ gridCellInCarpet u → CellTouchesFace u f → |W.streamLabel j f-(F x).2| < ε)

@[expose] noncomputable def toTiling (hp : 1 < p) (hm : Tendsto m atTop atTop)
    (hm₀ : ∀ j, 0 < m j) (F : Carpet → ℝ × ℝ) (hF : W.IncidentLimit F) :
    ConvergentModelTiling univ F := by
  let hn (j : ℕ) : 0 < W.k j+m j := Nat.zero_lt_of_lt (Nat.lt_add_of_pos_right (hm₀ j))
  let P := W.coordinates
  let lo (j : ℕ) := (P j).normalize (0,W.stream j 0 0)
  let hi (j : ℕ) := (P j).normalize (1,W.stream j 0 (3^(W.k j+m j)))
  let V (j : ℕ) (a : Vertex (W.k j+m j)) := (W.voltage j a-(P j).voltageCenter)/(P j).voltageScale
  let S (j : ℕ) (f : GridFace (W.k j+m j)) :=
    ((W.is_stream j).faceValues f-(P j).streamCenter)/(P j).streamScale
  let tile (j : ℕ) (e : ↥(edges (W.k j+m j))) :=
    (P j).original ⁻¹' edgeTile (W.voltage j) (W.is_stream j).faceValues e.val
  refine ⟨W.k,m,W.cell,hm,hm₀,lo,hi,V,S,tile,?_,?_,?_,?_,?_,?_,?_⟩
  · intro j e
    ext z
    exact (P j).original_mem_edgeTile_iff (W.voltage j) (W.is_stream j).faceValues e.val z
  · intro j t ht hreg
    exact (P j).exists_normalized_vertical_path_order (hn j) hp (W.electrode j)
      (W.range_voltage j) (W.is_stream j) (W.height j) (W.left_mono j) (W.right_mono j) ht hreg
  · intro j e
    let b := (W.voltage j e.val.1,(W.is_stream j).faceValues (rightFace e.val))
    have hb : b ∈ edgeTile (W.voltage j) (W.is_stream j).faceValues e.val :=
      ⟨left_mem_uIcc,left_mem_uIcc⟩
    refine ⟨(P j).normalize b,?_⟩
    change (P j).original ((P j).normalize b) ∈ edgeTile (W.voltage j) (W.is_stream j).faceValues e.val
    rwa [(P j).original_normalize]
  · exact fun j ↦ (P j).normalized_tiles_cover (hn j) hp (W.electrode j) (W.range_voltage j)
      (W.is_stream j) (W.height j) (W.left_mono j) (W.right_mono j)
  · exact fun j _ hz hB ↦ (P j).normalized_box_boundary_tile (hn j) (W.electrode j) (W.is_stream j) hz hB
  · exact fun j z r e g ↦ (P j).normalized_marked_path (hn j) hp (W.electrode j) (W.range_voltage j)
      (W.is_stream j) (W.height j) (W.left_mono j) (W.right_mono j) z r e g
  · intro ε hε
    filter_upwards [hF.1 ε hε,hF.2 ε hε] with j hjV hjS e _ z hz
    let u := edgeMidpointInCarpet e
    have hu := edgeMidpointInCarpet_mem_cells e
    have hz' : z ∈ edgeTile (W.voltageLabel j) (W.streamLabel j) e.val := by
      have hh := ((P j).original_mem_edgeTile_iff _ _ _ _).mp hz
      simp only [edgeTile,voltageLabel,streamLabel,subcellFace_leftFace,subcellFace_rightFace]
      simpa only [edgeTile,P,coordinates,subcellEdge,subcellEdgeEmbedding,Function.Embedding.coeFn_mk]
        using hh
    rw [Metric.mem_closedBall,Prod.dist_eq,max_le_iff,Real.dist_eq,Real.dist_eq]
    have hV₁ := hjV u e.val.1 hu.1
    have hV₂ := hjV u e.val.2 hu.2
    have hfaces := cellTouchesFace_left_right e
    have hS₁ := hjS u e.val.1 (leftFace e.val) hu.1 hfaces.1
    have hS₂ := hjS u e.val.1 (rightFace e.val) hu.1 hfaces.2.2.1
    change z.1 ∈ uIcc (W.voltageLabel j e.val.1) (W.voltageLabel j e.val.2) ∧
      z.2 ∈ uIcc (W.streamLabel j (rightFace e.val)) (W.streamLabel j (leftFace e.val)) at hz'
    have h (x a b c : ℝ) (hx : x ∈ uIcc a b) (ha : |a-c| < ε) (hb : |b-c| < ε) : |x-c| ≤ ε := by
      rcases le_total a b with hab | hba
      · rw [uIcc_of_le hab] at hx
        exact abs_le.mpr ⟨by linarith only [hx.1,(abs_lt.mp ha).1],by linarith only [hx.2,(abs_lt.mp hb).2]⟩
      · rw [uIcc_comm,uIcc_of_le hba] at hx
        exact abs_le.mpr ⟨by linarith only [hx.1,(abs_lt.mp hb).1],by linarith only [hx.2,(abs_lt.mp ha).2]⟩
    exact ⟨h _ _ _ _ hz'.1 hV₁ hV₂,h _ _ _ _ hz'.2 hS₂ hS₁⟩

theorem toTiling_m (hp : 1 < p) (hm : Tendsto m atTop atTop)
    (hm₀ : ∀ j, 0 < m j) (F : Carpet → ℝ × ℝ) (hF : W.IncidentLimit F) :
    (W.toTiling hp hm hm₀ F hF).m = m := rfl

theorem modelVoltageLabel_toTiling (hp : 1 < p) (hm : Tendsto m atTop atTop)
    (hm₀ : ∀ j, 0 < m j) (F : Carpet → ℝ × ℝ) (hF : W.IncidentLimit F)
    (j : ℕ) (u : Vertex (m j)) :
    (W.toTiling hp hm hm₀ F hF).modelVoltageLabel j u = W.voltageLabel j u := rfl

theorem modelStreamLabel_toTiling (hp : 1 < p) (hm : Tendsto m atTop atTop)
    (hm₀ : ∀ j, 0 < m j) (F : Carpet → ℝ × ℝ) (hF : W.IncidentLimit F)
    (j : ℕ) (u : GridFace (m j)) :
    (W.toTiling hp hm hm₀ F hF).modelStreamLabel j u = W.streamLabel j u := rfl

@[expose] noncomputable def compare (W' : ModelTilingSource p m) (hp : 1 < p) (hm : Tendsto m atTop atTop)
    (hm₀ : ∀ j, 0 < m j) (F F' : Carpet → ℝ × ℝ) (hF : W.IncidentLimit F) (hF' : W'.IncidentLimit F')
    (hE : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop,
      (∑ e ∈ edges (m j), |(dualFaceGraph (m j)).increment (W.streamLabel j) e|^(p/(p-1))) ≤ C ∧
      (∑ e ∈ edges (m j), |(dualFaceGraph (m j)).increment (W'.streamLabel j) e|^(p/(p-1))) ≤ C) :
    ModelComparisonArrays (W.toTiling hp hm hm₀ F hF) p F' := by
  refine ⟨W'.voltageLabel,W'.streamLabel,W.conjugate,W'.conjugate,?_,?_,hE⟩
  · intro ε hε
    filter_upwards [hF.1 ε hε,hF'.1 ε hε] with j h₁ h₂ x u hu
    exact ⟨h₁ x u hu,h₂ x u hu⟩
  · intro ε hε
    filter_upwards [hF.2 ε hε,hF'.2 ε hε] with j h₁ h₂ x u f hu hf
    exact ⟨h₁ x u f hu hf,h₂ x u f hu hf⟩

theorem compare_stream (W' : ModelTilingSource p m) (hp : 1 < p) (hm : Tendsto m atTop atTop)
    (hm₀ : ∀ j, 0 < m j) (F F' : Carpet → ℝ × ℝ) (hF : W.IncidentLimit F) (hF' : W'.IncidentLimit F')
    (hE : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ j in atTop,
      (∑ e ∈ edges (m j), |(dualFaceGraph (m j)).increment (W.streamLabel j) e|^(p/(p-1))) ≤ C ∧
      (∑ e ∈ edges (m j), |(dualFaceGraph (m j)).increment (W'.streamLabel j) e|^(p/(p-1))) ≤ C)
    (j : ℕ) (f : GridFace (m j)) :
    (W.compare W' hp hm hm₀ F F' hF hF' hE).stream j f = W'.streamLabel j f := rfl

end ModelTilingSource

end AttainmentCarpet
