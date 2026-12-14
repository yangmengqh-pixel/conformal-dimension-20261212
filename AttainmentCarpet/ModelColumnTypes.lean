module

public import AttainmentCarpet.ModelColumnWindow
public import AttainmentCarpet.ColumnPathEnergy
public import AttainmentCarpet.ColumnTypes

/-!
# Column comparison in a localized part of the model chart

One exceptional set serves all segments in the chosen region. The
whole-network slice retains its actual length after restriction.
-/

public section

open Set Filter MeasureTheory Function
open scoped BigOperators ENNReal

namespace AttainmentCarpet

namespace ConvergentModelTiling

variable {K : Set Carpet} {F : Carpet → ℝ × ℝ}

@[expose] def regularColumnExceptions (T : ConvergentModelTiling K F) : Set ℝ :=
  ⋃ j, range (T.voltage j)

theorem regularColumnExceptions_null (T : ConvergentModelTiling K F) :
    volume T.regularColumnExceptions = 0 :=
  (countable_iUnion fun j : ℕ ↦ countable_range (T.voltage j)).measure_zero volume

@[expose] noncomputable def modelColumnEnergy (T : ConvergentModelTiling K F)
    (P : ∀ j, Finset (Vertex (T.m j) × Vertex (T.m j))) (Hj : ∀ j, GridFace (T.m j) → ℝ)
    (ε : ℝ) (j : ℕ) (t : ℝ) : ℝ≥0∞ :=
  let U (v : Vertex (T.m j)) := T.voltage j (subcellVertex (T.cell j) v)
  let S (f : GridFace (T.m j)) := T.stream j (subcellFace (T.cell j) f)
  columnEnergy (P j) (fun e ↦ U e.1) (fun e ↦ U e.2)
    (fun e ↦ Hj j (leftFace e)+ε) (fun e ↦ Hj j (rightFace e)+ε)
    (fun e ↦ S (leftFace e)-S (rightFace e)) t

theorem ae_model_column_log_bound
    (T : ConvergentModelTiling K F) {K' : Set Carpet} (hK' : IsCompact K') (hK : K' ⊆ K)
    (hF : ContinuousOn F K) (H : Carpet → ℝ) (hH : ContinuousOn H K')
    (Hj : ∀ j, GridFace (T.m j) → ℝ) (G : ℝ × ℝ → ℝ)
    (Q : Set (ℝ × ℝ)) (P : ∀ j, Finset (Vertex (T.m j) × Vertex (T.m j)))
    (hG : ∀ z ∈ Q, 0 ≤ G z)
    (hfib : ∀ z ∈ Q, ∀ x ∈ K', F x = z → H x = G z)
    (hconv : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ x ∈ K', ∀ a : Vertex (T.m j),
      x ∈ gridCellInCarpet a → ∀ f, CellTouchesFace a f → |Hj j f-H x| < ε)
    (hbox : ∀ t a b : ℝ, ({t} ×ˢ Icc a b) ⊆ Q →
      ∀ᶠ j in atTop, ({t} ×ˢ Icc a b) ⊆ Ioo (T.lo j).1 (T.hi j).1 ×ˢ Ioo (T.lo j).2 (T.hi j).2)
    (hlocal : ∀ t a b : ℝ, ({t} ×ˢ Icc a b) ⊆ Q →
      ∀ᶠ j in atTop, ∀ e : ↥(edges (T.k j+T.m j)),
      (T.tile j e ∩ ({t} ×ˢ Icc a b)).Nonempty →
      ∃ d : ↥(edges (T.m j)), subcellEdge (T.cell j) d = e ∧ edgeMidpointInCarpet d ∈ K' ∧
        (leftCorner d.val).StrictInterior ∧ (rightCorner d.val).StrictInterior ∧ d.val ∈ P j)
    (hpos : ∀ ε > (0:ℝ), ∀ᶠ j in atTop, ∀ f, 0 < Hj j f+ε)
    {C : ℝ≥0∞} (hC : C < ∞)
    (hbound : ∀ m : ℕ, liminf (fun j ↦ ∫⁻ t, T.modelColumnEnergy P Hj (1/((m:ℝ)+1)) j t) atTop ≤ C) :
    ∀ᵐ t : ℝ, ∃ M ≥ (0:ℝ), ∀ a b : ℝ, ({t} ×ˢ Icc a b) ⊆ Q → a < b →
      ∀ m : ℕ, (Real.log (G (t,b)+1/((m:ℝ)+1))-
        Real.log (G (t,a)+1/((m:ℝ)+1)))^2 ≤ (b-a)*M := by
  let ε (m : ℕ) : ℝ := 1/((m:ℝ)+1)
  have hε (m : ℕ) : 0 < ε m := by dsimp [ε]; positivity
  have hεmono (m n : ℕ) (hmn : m ≤ n) : ε n ≤ ε m := by
    apply one_div_le_one_div_of_le (by positivity)
    exact add_le_add_left (Nat.cast_le.mpr hmn) 1
  refine ae_column_log_bound G (fun t a b ↦ ({t} ×ˢ Icc a b) ⊆ Q)
    (fun m ↦ T.modelColumnEnergy P Hj (ε m)) hC ?_ ?_ hbound
    T.regularColumnExceptions T.regularColumnExceptions_null ?_
  · intro m j
    exact measurable_columnEnergy _ _ _ _ _ _
  · intro m n hmn
    filter_upwards [hpos (ε n) (hε n)] with j hP t
    exact columnEnergy_shift_mono _ _ _ _ _ _ (hεmono m n hmn) (fun _ _ ↦ hP _) (fun _ _ ↦ hP _)
  · intro t ht a b hseg hab
    have ha : (t,a) ∈ Q := hseg ⟨rfl,le_rfl,hab.le⟩
    have hb : (t,b) ∈ Q := hseg ⟨rfl,hab.le,le_rfl⟩
    refine ⟨hG _ ha,hG _ hb,?_⟩
    intro m δ hδ
    have hreg (j : ℕ) (v : Vertex (T.k j+T.m j)) : t ≠ T.voltage j v := fun h ↦
      ht (mem_iUnion.mpr ⟨j,v,h.symm⟩)
    have hbox' := hbox t a b hseg
    have hlocal' := hlocal t a b hseg
    have hloc' : ∀ᶠ j in atTop, ∀ e : ↥(edges (T.k j+T.m j)),
        (T.tile j e ∩ ({t} ×ˢ Icc a b)).Nonempty →
        ∃ d : ↥(edges (T.m j)), subcellEdge (T.cell j) d = e ∧ edgeMidpointInCarpet d ∈ K' ∧
          (leftCorner d.val).StrictInterior ∧ (rightCorner d.val).StrictInterior := by
      filter_upwards [hlocal'] with j hj e he
      obtain ⟨d,hd,hmid,hL,hR,_⟩ := hj e he
      exact ⟨d,hd,hmid,hL,hR⟩
    have hW := T.eventually_model_vertical_window hK hab hreg hbox' hloc' (δ/2) (half_pos hδ)
    have hE₀ := T.eventually_endpoint_face_values hK' hK hF H hH Hj hconv (hfib (t,a) ha) δ hδ
    have hE₁ := T.eventually_endpoint_face_values hK' hK hF H hH Hj hconv (hfib (t,b) hb) δ hδ
    filter_upwards [hW,hE₀,hE₁,hpos (ε m) (hε m),hlocal'] with j hW hE₀ hE₁ hpos' hP
    obtain ⟨M,g,d,hM,haEnd,hbEnd,h₀,h₁,h₂,h₃,hpath⟩ := hW
    let S (f : GridFace (T.m j)) := T.stream j (subcellFace (T.cell j) f)
    let U (v : Vertex (T.m j)) := T.voltage j (subcellVertex (T.cell j) v)
    let H' (f : GridFace (T.m j)) := Hj j f+ε m
    let i₀ : Fin M := ⟨0,hM⟩
    let i₁ : Fin M := ⟨M-1,Nat.sub_lt hM Nat.one_pos⟩
    have hf₀ : g 0 ∈ ({leftFace (d i₀).val,rightFace (d i₀).val} : Set (GridFace (T.m j))) := by
      rw [(hpath i₀).2.2.2.1]
      exact mem_insert _ _
    have hf₁ : g M ∈ ({leftFace (d i₁).val,rightFace (d i₁).val} : Set (GridFace (T.m j))) := by
      rw [(hpath i₁).2.2.2.1]
      exact mem_insert_of_mem _ (mem_singleton_iff.mpr (congrArg g (Nat.sub_add_cancel hM)).symm)
    refine ⟨H' (g 0),H' (g M),S (g M)-S (g 0),?_,?_,?_,?_⟩
    · dsimp only [H']
      rw [add_sub_add_right_eq_sub]
      exact (hE₀ (d i₀) (hpath i₀).1 haEnd _ hf₀).le
    · dsimp only [H']
      rw [add_sub_add_right_eq_sub]
      exact (hE₁ (d i₁) (hpath i₁).1 hbEnd _ hf₁).le
    · exact abs_le.mpr ⟨by linarith only [hδ,h₀,h₂],by linarith only [h₁,h₃]⟩
    · apply log_endpoint_sq_le_columnEnergy_of_path (P j) leftFace rightFace
        (fun e ↦ U e.1) (fun e ↦ U e.2) S H' (d.trans (Embedding.subtype _)) g hpos'
      intro i
      obtain ⟨_,hmark,hs,hf,hu⟩ := hpath i
      obtain ⟨e,he,_,_,_,hep⟩ := hP (subcellEdge (T.cell j) (d i)) hmark
      have heq : e = d i := (subcellEdge (T.cell j)).injective he
      subst e
      exact ⟨hep,hf,hs,hu⟩

end ConvergentModelTiling

end AttainmentCarpet
