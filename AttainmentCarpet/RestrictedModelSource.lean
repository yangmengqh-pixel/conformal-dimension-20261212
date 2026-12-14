module

public import AttainmentCarpet.ModelTilingSource
public import AttainmentCarpet.EquilibriumPeripheral

/-!
# Descendant restrictions of the original equilibrium arrays

The depth identification changes the type of the whole graph. The
voltage, stream, and geometry still come from that same original row.
-/

public section

noncomputable section

open Set Filter MeasureTheory
open scoped ENNReal

namespace AttainmentCarpet

namespace ModelTilingSource

variable {p : ℝ} {M : ℕ → ℕ} (W : ModelTilingSource p M)

theorem electrode_depth {n m : ℕ} (e : n = m) (U : Vertex m → ℝ)
    (hU : HasElectrodeValues U) : HasElectrodeValues (U ∘ vertexDepthEquiv e) := by
  subst n
  exact hU

theorem stream_depth {n m : ℕ} (e : n = m) (p : ℝ) (U : Vertex m → ℝ)
    (S : ℕ → ℕ → ℝ) (hS : IsGridStream (fun e ↦ signedPower p (U e.2-U e.1)) S) :
    IsGridStream (fun w : Vertex n × Vertex n ↦
      signedPower p (U (vertexDepthEquiv e w.2)-U (vertexDepthEquiv e w.1))) S := by
  subst n
  exact hS

@[expose] def restrict (σ n m : ℕ → ℕ) (h : ∀ j, n j+m j = M (σ j))
    (a : ∀ j, Vertex (n j)) (v s t : ℕ → ℝ) (ht : ∀ j, 0 < t j) :
    ModelTilingSource p m where
  k j := W.k (σ j)+n j
  cell j := subcellVertex (W.cell (σ j)) (a j)
  voltage j u := W.voltage (σ j) (vertexDepthEquiv ((Nat.add_assoc _ _ _).trans (congrArg (W.k (σ j)+·) (h j))) u)
  stream j := W.stream (σ j)
  centerVoltage := v
  centerStream := s
  scale := t
  scale_pos := ht
  electrode j := electrode_depth _ _ (W.electrode (σ j))
  range_voltage j u := W.range_voltage (σ j) _
  is_stream j := stream_depth _ p _ _ (W.is_stream (σ j))
  height j := by simpa only [Nat.add_assoc,h j] using W.height (σ j)
  left_mono j := by simpa only [Nat.add_assoc,h j] using W.left_mono (σ j)
  right_mono j := by simpa only [Nat.add_assoc,h j] using W.right_mono (σ j)

theorem vertexDepthEquiv_subcellVertex {k n m : ℕ} {l : ℕ} (h : n+m = l)
    (a : Vertex k) (v : Vertex (n+m)) :
    vertexDepthEquiv (congrArg (k+·) h) (subcellVertex a v) =
      subcellVertex a (vertexDepthEquiv h v) := by
  subst l
  rfl

theorem faceDepthEquiv_subcellFace {k n m l : ℕ} (h : n+m = l)
    (a : Vertex k) (f : GridFace (n+m)) :
    faceDepthEquiv (congrArg (k+·) h) (subcellFace a f) =
      subcellFace a (faceDepthEquiv h f) := by
  subst l
  rfl

theorem vertexDepthEquiv_trans {n m k : ℕ} (h : n = m) (h' : m = k) (v : Vertex n) :
    vertexDepthEquiv (h.trans h') v = vertexDepthEquiv h' (vertexDepthEquiv h v) := by
  subst m k
  rfl

theorem faceDepthEquiv_trans {n m k : ℕ} (h : n = m) (h' : m = k) (v : GridFace n) :
    faceDepthEquiv (h.trans h') v = faceDepthEquiv h' (faceDepthEquiv h v) := by
  subst m k
  rfl

theorem restrict_voltageLabel (σ n m : ℕ → ℕ) (h : ∀ j, n j+m j = M (σ j))
    (a : ∀ j, Vertex (n j)) (v s t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (j : ℕ) (u : Vertex (m j)) :
    (W.restrict σ n m h a v s t ht).voltageLabel j u =
      (W.voltage (σ j) (subcellVertex (W.cell (σ j)) (vertexDepthEquiv (h j) (subcellVertex (a j) u)))-v j)/t j := by
  simp only [voltageLabel,restrict]
  rw [vertexDepthEquiv_trans (Nat.add_assoc (W.k (σ j)) (n j) (m j)) (congrArg (W.k (σ j)+·) (h j)),
    vertexDepthEquiv_subcellVertex_assoc,vertexDepthEquiv_subcellVertex]

private theorem faceValues_depth {n m : ℕ} (h : n = m) {J : Vertex n × Vertex n → ℝ}
    {J' : Vertex m × Vertex m → ℝ} {S : ℕ → ℕ → ℝ} (hS : IsGridStream J S) (hS' : IsGridStream J' S)
    (f : GridFace n) : hS.faceValues f = hS'.faceValues (faceDepthEquiv h f) := by
  induction f using Quot.inductionOn with
  | h z => rw [faceDepthEquiv_mk,IsGridStream.faceValues_mk,IsGridStream.faceValues_mk,cornerDepthEquiv_val]

theorem restrict_streamLabel (σ n m : ℕ → ℕ) (h : ∀ j, n j+m j = M (σ j))
    (a : ∀ j, Vertex (n j)) (v s t : ℕ → ℝ) (ht : ∀ j, 0 < t j) (j : ℕ) (f : GridFace (m j)) :
    (W.restrict σ n m h a v s t ht).streamLabel j f =
      ((W.is_stream (σ j)).faceValues (subcellFace (W.cell (σ j)) (faceDepthEquiv (h j) (subcellFace (a j) f)))-s j)/
        (t j)^(p-1) := by
  let R := W.restrict σ n m h a v s t ht
  have he : R.k j+m j = W.k (σ j)+M (σ j) := (Nat.add_assoc _ _ _).trans (congrArg (W.k (σ j)+·) (h j))
  change ((R.is_stream j).faceValues (subcellFace (R.cell j) f)-s j)/(t j)^(p-1) = _
  rw [faceValues_depth he (R.is_stream j) (W.is_stream (σ j))]
  have ho : faceDepthEquiv ((Nat.add_assoc _ _ _).trans (congrArg (W.k (σ j)+·) (h j)))
      (subcellFace (subcellVertex (W.cell (σ j)) (a j)) f) =
      subcellFace (W.cell (σ j)) (faceDepthEquiv (h j) (subcellFace (a j) f)) := by
    rw [faceDepthEquiv_trans (Nat.add_assoc (W.k (σ j)) (n j) (m j)) (congrArg (W.k (σ j)+·) (h j)),
      faceDepthEquiv_subcellFace_assoc,faceDepthEquiv_subcellFace]
  exact congrArg (fun z ↦ ((W.is_stream (σ j)).faceValues z-s j)/(t j)^(p-1)) ho

end ModelTilingSource

namespace EquilibriumInteriorArrays

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]

local instance restrictedModelSourceMeasurableSpace : MeasurableSpace Carpet := borelIn[dCarpet]
local instance restrictedModelSourceBorelSpace : BorelSpace Carpet := euclideanCarpet_borelSpace

@[expose] noncomputable def toModelTilingSource {θ θ₀ : MetricSpace Carpet}
    {ν : @FiniteMeasure Carpet (borelIn[dCarpet])} {p : ℝ}
    {Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ}
    (W : @EquilibriumInteriorArrays θ θ₀ (borelIn[dCarpet]) euclideanCarpet_borelSpace ν p Φ)
    (hp : 1 < p) (hθ : IsQuasisymmetricIdentity dCarpet θ) : ModelTilingSource p W.m where
  k := W.k
  cell := W.A
  voltage := W.H
  stream := W.S
  centerVoltage := W.voltageCenter
  centerStream := W.streamCenter
  scale j := diamIn[θ] (gridCellInCarpet (W.A j))
  scale_pos j := by
    obtain ⟨_,_,_,hD⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
    exact (hD _ (W.A j)).1
  electrode j := (W.wholeState j).1
  range_voltage j := (W.wholeState j).2.1
  is_stream j := (W.wholeState j).2.2.2.1
  height j := by
    rw [(W.wholeState j).2.2.2.2.1,(W.wholeState j).2.2.2.2.2.1,(W.wholeState j).2.2.1]
    exact oppositeColumnCapacity_pos (W.positiveDepth j) (zero_le_one.trans hp.le)
  left_mono j := (W.wholeState j).2.2.2.2.2.2.1
  right_mono j := (W.wholeState j).2.2.2.2.2.2.2

end EquilibriumInteriorArrays

end AttainmentCarpet

end
