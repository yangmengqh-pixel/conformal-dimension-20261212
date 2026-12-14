module

public import AttainmentCarpet.ModelComparisonReady
public import AttainmentCarpet.NegatedModelTiling

/-!
# Comparison data under simultaneous sign reversal

The finite conjugacy, energy and incident limits pass under the
half-turn of both pairs. This permits whichever common sign makes
the bank streams positive above the bottom.
-/

public section

open Set Filter Function
open scoped BigOperators

namespace AttainmentCarpet

namespace ModelComparisonArrays

variable {F F' : Carpet → ℝ × ℝ} {p : ℝ} {T : ConvergentModelTiling univ F}

@[expose] def negate (D : ModelComparisonArrays T p F') :
    ModelComparisonArrays T.negate p (fun x ↦ -F' x) where
  voltage j v := -D.voltage j v
  stream j f := -D.stream j f
  conjugate₁ j e he := by
    change -T.modelStreamLabel j (leftFace e)-(-T.modelStreamLabel j (rightFace e)) =
      signedPower p (-T.modelVoltageLabel j e.2-(-T.modelVoltageLabel j e.1))
    rw [neg_sub_neg,neg_sub_neg,← neg_sub _ (T.modelVoltageLabel j e.1),signedPower_neg,
      ← neg_sub _ (T.modelStreamLabel j (rightFace e))]
    exact congrArg Neg.neg (D.conjugate₁ j e he)
  conjugate₂ j e he := by
    change -D.stream j (leftFace e)-(-D.stream j (rightFace e)) =
      signedPower p (-D.voltage j e.2-(-D.voltage j e.1))
    rw [neg_sub_neg,neg_sub_neg,← neg_sub _ (D.voltage j e.1),signedPower_neg,
      ← neg_sub _ (D.stream j (rightFace e))]
    exact congrArg Neg.neg (D.conjugate₂ j e he)
  vertex_limit ε hε := by
    filter_upwards [D.vertex_limit ε hε] with j hj x u hxu
    change |-T.modelVoltageLabel j u-(-(F x).1)| < ε ∧ |-D.voltage j u-(-(F' x).1)| < ε
    simpa only [neg_sub_neg,abs_sub_comm] using hj x u hxu
  face_limit ε hε := by
    filter_upwards [D.face_limit ε hε] with j hj x u f hxu huf
    change |-T.modelStreamLabel j f-(-(F x).2)| < ε ∧ |-D.stream j f-(-(F' x).2)| < ε
    simpa only [neg_sub_neg,abs_sub_comm] using hj x u f hxu huf
  energy := by
    obtain ⟨C,hC,hE⟩ := D.energy
    refine ⟨C,hC,?_⟩
    filter_upwards [hE] with j hj
    change (∑ e ∈ edges (T.m j), |-T.modelStreamLabel j (leftFace e)-(-T.modelStreamLabel j (rightFace e))|^(p/(p-1))) ≤ C ∧
      (∑ e ∈ edges (T.m j), |-D.stream j (leftFace e)-(-D.stream j (rightFace e))|^(p/(p-1))) ≤ C
    simpa only [neg_sub_neg,abs_sub_comm,dualFaceGraph,FaceGraph.increment] using hj

end ModelComparisonArrays

namespace ModelComparisonChart

variable {F : Carpet → ℝ × ℝ}

theorem negate (C : ModelComparisonChart F) : ModelComparisonChart (fun x ↦ -F x) where
  continuous := C.continuous.neg
  finite_fibre z := (C.finite_fibre (-z)).subset (by
    intro x hx
    have h : -F x = z := hx
    exact (neg_eq_iff_eq_neg).mp h)
  light_voltage E hE hConn := by
    rintro ⟨t,ht⟩
    exact C.light_voltage E hE hConn ⟨-t,fun x hx ↦ (neg_eq_iff_eq_neg).mp (ht x hx)⟩
  peripheral_stream d u x hx y hy := congrArg Neg.neg (C.peripheral_stream d u x hx y hy)

local notation "O" => gridCellInterior (cornerVertex 0)

theorem slit_negated
    (hSlit : ∀ t u v : ℝ, u < v → (∀ s ∈ Ioo u v, (t,s) ∈ F '' O) →
      ∃ (d : ℕ) (w : Vertex d) (l r s : ℝ), F '' (MissingBlock.center w.val).perimeter = Icc l r ×ˢ {s} ∧
        t ∈ Ioo l r ∧ s ∈ Ioo u v)
    (t u v : ℝ) (huv : u < v) (hSeg : ∀ s ∈ Ioo u v, (t,s) ∈ (fun x ↦ -F x) '' O) :
    ∃ (d : ℕ) (w : Vertex d) (l r s : ℝ), (fun x ↦ -F x) '' (MissingBlock.center w.val).perimeter =
      Icc l r ×ˢ {s} ∧ t ∈ Ioo l r ∧ s ∈ Ioo u v := by
  have hseg' (s : ℝ) (hs : s ∈ Ioo (-v) (-u)) : (-t,s) ∈ F '' O := by
    have hs' : -s ∈ Ioo u v := ⟨lt_neg.mp hs.2,neg_lt.mp hs.1⟩
    obtain ⟨x,hx,hxF⟩ := hSeg (-s) hs'
    have hh := congrArg Neg.neg hxF
    exact ⟨x,hx,by simpa only [neg_neg,Prod.neg_mk] using hh⟩
  obtain ⟨d,w,l,r,s,himg,ht,hs⟩ := hSlit (-t) (-v) (-u) (neg_lt_neg huv) hseg'
  refine ⟨d,w,-r,-l,-s,?_ ,⟨neg_lt.mp ht.2,lt_neg.mp ht.1⟩,⟨lt_neg.mp hs.2,neg_lt.mp hs.1⟩⟩
  ext z
  constructor
  · rintro ⟨x,hx,rfl⟩
    have hh := himg ▸ mem_image_of_mem F hx
    exact ⟨⟨neg_le_neg hh.1.2,neg_le_neg hh.1.1⟩,congrArg Neg.neg hh.2⟩
  · intro hz
    obtain ⟨x,hx,hxF⟩ := himg.symm ▸ (show -z ∈ Icc l r ×ˢ {s} from
      ⟨⟨le_neg.mpr hz.1.2,neg_le.mpr hz.1.1⟩,(neg_eq_iff_eq_neg).mpr hz.2⟩)
    exact ⟨x,hx,(congrArg Neg.neg hxF).trans (neg_neg z)⟩

end ModelComparisonChart

end AttainmentCarpet
