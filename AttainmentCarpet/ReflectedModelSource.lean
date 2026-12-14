module

public import AttainmentCarpet.ModelTilingSource
public import AttainmentCarpet.CarpetHorizontalMirror

/-!
# Reflected equilibrium rows

Reflect the original grid and replace its voltage by one minus the
reflected voltage. The model labels are the negated reflected
voltage and the reflected stream after the corresponding centering.
-/

public section

open Set Filter

namespace AttainmentCarpet

theorem horizontalMirror_subcellVertex {k m : ℕ} (a : Vertex k) (u : Vertex m) :
    horizontalMirror (subcellVertex a u) =
      subcellVertex (horizontalMirror a) (horizontalMirror u) := by
  apply gridPosition_injective _
  apply Prod.ext
  · have hA := a.val.1.isLt
    have hu := u.val.1.isLt
    have hs := (subcellVertex a u).val.1.isLt
    have h₀ := gridIndex_subcellVertex a u 0
    have h₁ := gridIndex_subcellVertex (horizontalMirror a) (horizontalMirror u) 0
    change (subcellVertex a u).val.1.val = 3^m*a.val.1.val+u.val.1.val at h₀
    change (subcellVertex (horizontalMirror a) (horizontalMirror u)).val.1.val =
      3^m*(3^k-(a.val.1.val+1))+(3^m-(u.val.1.val+1)) at h₁
    change 3^(k+m)-((subcellVertex a u).val.1.val+1) =
      (subcellVertex (horizontalMirror a) (horizontalMirror u)).val.1.val
    rw [h₀,h₁,pow_add,Nat.mul_sub_left_distrib,Nat.mul_add,Nat.mul_one,mul_comm (3^k)]
    have h₂ := Nat.mul_le_mul_left (3^m) hA
    change 3^m*(a.val.1.val+1) ≤ 3^m*3^k at h₂
    rw [Nat.mul_add,Nat.mul_one] at h₂
    omega
  · have h₀ := gridIndex_subcellVertex a u 1
    have h₁ := gridIndex_subcellVertex (horizontalMirror a) (horizontalMirror u) 1
    exact h₀.trans h₁.symm

theorem horizontalMirrorCorner_subcellCorner {k m : ℕ} (a : Vertex k) (z : GridCorner m) :
    horizontalMirrorCorner (subcellCorner a z) =
      subcellCorner (horizontalMirror a) (horizontalMirrorCorner z) := by
  apply Subtype.ext
  apply Prod.ext
  · have hA := a.val.1.isLt
    have hZ := z.property.1
    change 3^(k+m)-(3^m*a.val.1.val+z.val.1) =
      3^m*(3^k-(a.val.1.val+1))+(3^m-z.val.1)
    rw [pow_add,Nat.mul_sub_left_distrib,Nat.mul_add,Nat.mul_one,mul_comm (3^k)]
    have h₂ := Nat.mul_le_mul_left (3^m) hA
    change 3^m*(a.val.1.val+1) ≤ 3^m*3^k at h₂
    rw [Nat.mul_add,Nat.mul_one] at h₂
    omega
  · rfl

theorem horizontalMirrorFace_subcellFace {k m : ℕ} (a : Vertex k) (f : GridFace m) :
    horizontalMirrorFace (subcellFace a f) =
      subcellFace (horizontalMirror a) (horizontalMirrorFace f) := by
  induction f using Quot.inductionOn with
  | h z => exact congrArg (Quot.mk _) (horizontalMirrorCorner_subcellCorner a z)

namespace ModelTilingSource

variable {p : ℝ} {m : ℕ → ℕ} (W : ModelTilingSource p m)

@[expose] def reflect_horizontally : ModelTilingSource p m where
  k := W.k
  cell j := horizontalMirror (W.cell j)
  voltage j u := 1-W.voltage j (horizontalMirror u)
  stream j i l := W.stream j (3^(W.k j+m j)-i) l
  centerVoltage j := 1-W.centerVoltage j
  centerStream := W.centerStream
  scale := W.scale
  scale_pos := W.scale_pos
  electrode j := by
    constructor
    · intro u hu
      change 1-W.voltage j (horizontalMirror u) = 0
      rw [(W.electrode j).2 _ ((horizontalMirror_on_right_iff u).mpr hu),sub_self]
    · intro u hu
      change 1-W.voltage j (horizontalMirror u) = 1
      rw [(W.electrode j).1 _ ((horizontalMirror_on_left_iff u).mpr hu),sub_zero]
  range_voltage j u := ⟨sub_nonneg.mpr (W.range_voltage j _).2,sub_le_self _ (W.range_voltage j _).1⟩
  is_stream j := (W.is_stream j).reflect_horizontally
  height j := by
    rw [Nat.sub_zero,(W.is_stream j).bottom _ le_rfl,(W.is_stream j).top _ le_rfl]
    exact W.height j
  left_mono j := by simpa only [Nat.sub_zero] using W.right_mono j
  right_mono j := by simpa only [Nat.sub_self] using W.left_mono j

theorem reflect_horizontally_voltageLabel (j : ℕ) (u : Vertex (m j)) :
    W.reflect_horizontally.voltageLabel j u = -W.voltageLabel j (horizontalMirror u) := by
  simp only [voltageLabel,reflect_horizontally,horizontalMirror_subcellVertex,horizontalMirror_horizontalMirror,
    show ∀ v c : ℝ, 1-v-(1-c) = -(v-c) by intros; ring,neg_div]

theorem reflect_horizontally_streamLabel (j : ℕ) (f : GridFace (m j)) :
    W.reflect_horizontally.streamLabel j f = W.streamLabel j (horizontalMirrorFace f) := by
  have he (f' : GridFace (W.k j+m j)) :
      (W.is_stream j).reflect_horizontally.faceValues f' =
        (W.is_stream j).faceValues (horizontalMirrorFace f') := by
    induction f' using Quot.inductionOn with
    | h z => rfl
  change ((W.is_stream j).reflect_horizontally.faceValues (subcellFace (horizontalMirror (W.cell j)) f)-
    W.centerStream j)/(W.scale j)^(p-1) = _
  rw [he,horizontalMirrorFace_subcellFace,horizontalMirror_horizontalMirror]
  rfl

theorem reflect_horizontally_incidentLimit {F : Carpet → ℝ × ℝ} (hF : W.IncidentLimit F) :
    W.reflect_horizontally.IncidentLimit (fun x ↦ (-(F (horizontalMirrorCarpet x)).1,(F (horizontalMirrorCarpet x)).2)) := by
  constructor
  · intro ε hε
    filter_upwards [hF.1 ε hε] with j hj x u hxu
    rw [reflect_horizontally_voltageLabel,neg_sub_neg,abs_sub_comm]
    exact hj _ _ (horizontalMirrorCarpet_mem_gridCell u hxu)
  · intro ε hε
    filter_upwards [hF.2 ε hε] with j hj x u f hxu huf
    rw [reflect_horizontally_streamLabel]
    exact hj _ _ _ (horizontalMirrorCarpet_mem_gridCell u hxu) huf.horizontalMirror

end ModelTilingSource

end AttainmentCarpet
