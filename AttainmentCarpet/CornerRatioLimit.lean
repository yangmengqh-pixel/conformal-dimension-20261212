module

public import AttainmentCarpet.ReflectionCornerBounds
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# The upper corner ratio and the stream inequality of its limits

An upper bound is required on a whole relative corner neighborhood.
The infimum of these bounds survives in every common normalization
of bottom descendants of shrinking corner cells.
-/

public section

open Set Filter
open scoped Topology

namespace AttainmentCarpet

@[expose] def CornerUpperBound (S T : Carpet → ℝ) (C : ℝ) : Prop :=
  ∃ r > (0:ℝ), ∀ x : Carpet, x.val 0 ≤ r → x.val 1 ≤ r → S x ≤ C*T x

noncomputable def cornerUpperRatio (S T : Carpet → ℝ) : ℝ :=
  sInf {C | CornerUpperBound S T C}

theorem one_le_cornerUpperBound {S T : Carpet → ℝ}
    (hseam : ∀ x, x.val 0 = 0 → S x = T x) (hpos : ∀ x, 0 < x.val 1 → 0 < T x)
    {C : ℝ} (hC : CornerUpperBound S T C) : 1 ≤ C := by
  obtain ⟨r,hr,h⟩ := hC
  let t := min r 1
  have ht : 0 < t := lt_min hr zero_lt_one
  let x := modelLeft ⟨t,ht.le,min_le_right _ _⟩
  have hh := h x hr.le (min_le_left r 1)
  have he := hseam x rfl
  rw [he] at hh
  exact (mul_le_mul_iff_of_pos_right (hpos x ht)).mp ((one_mul (T x)).le.trans hh)

theorem cornerUpperBound_mono {S T : Carpet → ℝ} {a b : ℝ}
    (hT : ∀ x, 0 ≤ T x) (hab : a ≤ b) (ha : CornerUpperBound S T a) : CornerUpperBound S T b := by
  obtain ⟨r,hr,hh⟩ := ha
  exact ⟨r,hr,fun x hx hy ↦ (hh x hx hy).trans (mul_le_mul_of_nonneg_right hab (hT x))⟩

theorem one_le_cornerUpperRatio {S T : Carpet → ℝ}
    (hseam : ∀ x, x.val 0 = 0 → S x = T x) (hpos : ∀ x, 0 < x.val 1 → 0 < T x)
    (hb : ∃ C, CornerUpperBound S T C) : 1 ≤ cornerUpperRatio S T :=
  le_csInf hb (fun _ h ↦ one_le_cornerUpperBound hseam hpos h)

theorem cornerUpperBound_of_lt {S T : Carpet → ℝ}
    (hT : ∀ x, 0 ≤ T x)
    (hb : ∃ C, CornerUpperBound S T C) {C : ℝ} (hC : cornerUpperRatio S T < C) :
    CornerUpperBound S T C := by
  obtain ⟨b,hb',hbC⟩ := exists_lt_of_csInf_lt (show {C | CornerUpperBound S T C}.Nonempty from hb) hC
  exact cornerUpperBound_mono hT hbC.le hb'

theorem cornerUpperRatio_le_of_bound {S T : Carpet → ℝ}
    (hseam : ∀ x, x.val 0 = 0 → S x = T x) (hpos : ∀ x, 0 < x.val 1 → 0 < T x)
    {C : ℝ} (hC : CornerUpperBound S T C) : cornerUpperRatio S T ≤ C := by
  exact csInf_le ⟨1,fun _ h ↦ one_le_cornerUpperBound hseam hpos h⟩ hC

theorem corner_stream_limit_nonneg {S T S₀ T₀ : Carpet → ℝ} {C : ℝ}
    (a : ℕ → Carpet → Carpet) (d : ℕ → ℝ) (hd : ∀ j, 0 < d j)
    (hnear : ∀ r > (0:ℝ), ∀ᶠ j in atTop, ∀ x : Carpet, (a j x).val 0 ≤ r ∧ (a j x).val 1 ≤ r)
    (hC : ∀ ε > (0:ℝ), CornerUpperBound S T (C+ε))
    (hS : TendstoUniformly (fun j x ↦ S (a j x)/d j) S₀ atTop)
    (hT : TendstoUniformly (fun j x ↦ T (a j x)/d j) T₀ atTop) :
    ∀ x, S₀ x ≤ C*T₀ x := by
  intro x
  have hε (ε : ℝ) (he : 0 < ε) : S₀ x ≤ (C+ε)*T₀ x := by
    obtain ⟨r,hr,hh⟩ := hC ε he
    apply le_of_tendsto_of_tendsto (hS.tendsto_at x) ((hT.tendsto_at x).const_mul (C+ε))
    filter_upwards [hnear r hr] with j hj
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hh _ (hj x).1 (hj x).2) (hd j).le
  let r (n : ℕ) := 1/((n:ℝ)+1)
  have ht : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hl : Tendsto (fun n ↦ (C+r n)*T₀ x) atTop (𝓝 (C*T₀ x)) := by
    simpa only [add_zero] using (ht.const_add C).mul_const (T₀ x)
  exact ge_of_tendsto hl (Eventually.of_forall fun n ↦ hε (r n) (by dsimp [r]; positivity))

theorem BottomAddress.eventually_append_corner_near (k : ℕ → ℕ) (hk : Tendsto k atTop atTop)
    (w : ℕ → BottomAddress) :
    ∀ r > (0:ℝ), ∀ᶠ j in atTop, ∀ x : Carpet,
      (gridMapOnCarpet (((BottomAddress.corner (k j)).append (w j)).vertex) x).val 0 ≤ r ∧
      (gridMapOnCarpet (((BottomAddress.corner (k j)).append (w j)).vertex) x).val 1 ≤ r := by
  intro r hr
  filter_upwards [hk.eventually (tendsto_grid_mesh_zero.eventually_lt_const hr)] with j hj x
  let z := gridMapOnCarpet (w j).vertex x
  have hMap : gridMapOnCarpet (((BottomAddress.corner (k j)).append (w j)).vertex) x =
      gridMapOnCarpet (BottomAddress.corner (k j)).vertex z := by
    exact (congrArg (fun u : Vertex ((BottomAddress.corner (k j)).depth+(w j).depth) ↦ gridMapOnCarpet u x)
      (BottomAddress.vertex_append _ _)).trans (gridMapOnCarpet_subcellVertex _ _ x)
  rw [hMap]
  have h := (BottomAddress.corner (k j)).embed_coordinates z
  rw [BottomAddress.corner_embed] at h
  have hx := congrArg Prod.fst h
  have hy := congrArg Prod.snd h
  refine ⟨hx.symm.trans_le ?_,hy.symm.trans_le ?_⟩
  · exact (mul_le_of_le_one_right (by positivity) (carpet_mem_unit z 0).2).trans hj.le
  · exact (mul_le_of_le_one_right (by positivity) (carpet_mem_unit z 1).2).trans hj.le

end AttainmentCarpet
