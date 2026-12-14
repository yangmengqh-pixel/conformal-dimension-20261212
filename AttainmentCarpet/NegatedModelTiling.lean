module

public import AttainmentCarpet.ModelTilingSource

/-!
# Simultaneous sign reversal of voltage and stream

A half-turn in the chart keeps the original physical tile marks.
The vertical path is read in reverse order.
-/

public section

open Set Filter Function Relation
open scoped Topology

namespace AttainmentCarpet

namespace ConvergentModelTiling

variable {K : Set Carpet} {F : Carpet → ℝ × ℝ} (T : ConvergentModelTiling K F)

private theorem neg_mem_Icc_iff (z a b : ℝ) : -z ∈ Icc a b ↔ z ∈ Icc (-b) (-a) :=
  ⟨fun h ↦ ⟨neg_le.mp h.2,le_neg.mp h.1⟩,fun h ↦ ⟨le_neg.mpr h.2,neg_le.mpr h.1⟩⟩

private theorem neg_mem_uIcc_iff (z a b : ℝ) : -z ∈ uIcc a b ↔ z ∈ uIcc (-a) (-b) := by
  rcases le_total a b with h | h
  · rw [uIcc_of_le h,uIcc_of_ge (neg_le_neg h)]
    exact neg_mem_Icc_iff z a b
  · rw [uIcc_of_ge h,uIcc_of_le (neg_le_neg h)]
    exact neg_mem_Icc_iff z b a

private theorem neg_mem_Ioo_iff (z a b : ℝ) : -z ∈ Ioo a b ↔ z ∈ Ioo (-b) (-a) :=
  ⟨fun h ↦ ⟨neg_lt.mp h.2,lt_neg.mp h.1⟩,fun h ↦ ⟨lt_neg.mpr h.2,neg_lt.mpr h.1⟩⟩

private theorem neg_mem_closedBall_iff (z w : ℝ × ℝ) (r : ℝ) :
    -z ∈ Metric.closedBall w r ↔ z ∈ Metric.closedBall (-w) r := by
  rw [Metric.mem_closedBall,Metric.mem_closedBall]
  have h := dist_neg_neg z (-w)
  rw [neg_neg] at h
  rw [h]

@[expose] def negate : ConvergentModelTiling K (fun x ↦ -F x) where
  k := T.k
  m := T.m
  cell := T.cell
  depth := T.depth
  depth_pos := T.depth_pos
  lo j := -T.hi j
  hi j := -T.lo j
  voltage j v := -T.voltage j v
  stream j f := -T.stream j f
  tile j e := (fun z : ℝ × ℝ ↦ -z) ⁻¹' T.tile j e
  tile_eq j e := by
    ext z
    rw [mem_preimage,T.tile_eq j e]
    exact and_congr (neg_mem_uIcc_iff _ _ _) (neg_mem_uIcc_iff _ _ _)
  vertical_path j t ht htreg := by
    have ht' : -t ∈ Ioo (T.lo j).1 (T.hi j).1 := (neg_mem_Ioo_iff _ _ _).mpr ht
    have htreg' (u : Vertex (T.k j+T.m j)) : -t ≠ T.voltage j u := fun h ↦
      htreg u ((neg_neg t).symm.trans (congrArg Neg.neg h))
    obtain ⟨N,f,e,hf₀,hfN,he⟩ := T.vertical_path j (-t) ht' htreg'
    let g (i : ℕ) := f (N-i)
    let e' := (Fin.revPerm (n := N)).toEmbedding.trans e
    refine ⟨N,g,e',?_,?_,?_⟩
    · simp only [g,Nat.sub_zero,hfN]
      rfl
    · simp only [g,Nat.sub_self,hf₀]
      rfl
    · intro i
      have hi := i.isLt
      have heq : i.rev.val = N-(i.val+1) := by rw [Fin.val_rev]
      have heq' : N-(i.val+1)+1 = N-i.val := by omega
      have h := he i.rev
      change -T.stream j (g i.val) < -T.stream j (g (i.val+1)) ∧ _ ∧ _ ∧ _ 
      have hface : ({leftFace (e i.rev).val,rightFace (e i.rev).val} : Set (GridFace (T.k j+T.m j))) =
          {g i.val,g (i.val+1)} := by
        dsimp only [g]
        rw [← heq',← heq,pair_comm (f (i.rev.val+1)) (f i.rev.val)]
        exact h.2.1
      refine ⟨neg_lt_neg (by simpa only [g,heq,heq'] using h.1),hface,?_ ,?_⟩
      · change t ∈ Ioo (min (-T.voltage j (e i.rev).val.1) (-T.voltage j (e i.rev).val.2))
          (max (-T.voltage j (e i.rev).val.1) (-T.voltage j (e i.rev).val.2))
        rw [min_neg_neg,max_neg_neg]
        exact (neg_mem_Ioo_iff _ _ _).mp h.2.2.1
      · intro v
        change (-t,-v) ∈ T.tile j (e i.rev) ↔ v ∈ Icc (-T.stream j (g i.val)) (-T.stream j (g (i.val+1)))
        rw [h.2.2.2 (-v),neg_mem_Icc_iff]
        simp only [g,heq,heq']
  nonempty_tile j e := by
    obtain ⟨z,hz⟩ := T.nonempty_tile j e
    exact ⟨-z,by simpa only [mem_preimage,neg_neg] using hz⟩
  covering j := by
    ext z
    rw [← preimage_iUnion,T.covering j,mem_preimage]
    exact and_congr (neg_mem_Icc_iff _ _ _) (neg_mem_Icc_iff _ _ _)
  perimeter_tile j z hz hb := by
    have hZ : -z ∈ T.box j := ⟨(neg_mem_Icc_iff _ _ _).mpr hz.1,(neg_mem_Icc_iff _ _ _).mpr hz.2⟩
    have hB : (-z).1 = (T.lo j).1 ∨ (-z).1 = (T.hi j).1 ∨
        (-z).2 = (T.lo j).2 ∨ (-z).2 = (T.hi j).2 := by
      rcases hb with h | h | h | h
      · exact Or.inr (Or.inl (by change -z.1 = _; rw [show z.1 = -(T.hi j).1 from h,neg_neg]))
      · exact Or.inl (by change -z.1 = _; rw [show z.1 = -(T.lo j).1 from h,neg_neg])
      · exact Or.inr (Or.inr (Or.inr (by change -z.2 = _; rw [show z.2 = -(T.hi j).2 from h,neg_neg])))
      · exact Or.inr (Or.inr (Or.inl (by change -z.2 = _; rw [show z.2 = -(T.lo j).2 from h,neg_neg])))
    exact T.perimeter_tile j (-z) hZ hB
  marked_path j z r e g he hg := by
    have hmark (e : ↥(edges (T.k j+T.m j))) :
        (((fun z : ℝ × ℝ ↦ -z) ⁻¹' T.tile j e) ∩ Metric.closedBall z r).Nonempty ↔
          (T.tile j e ∩ Metric.closedBall (-z) r).Nonempty := by
      constructor
      · rintro ⟨y,hy,hy'⟩
        exact ⟨-y,hy,(neg_mem_closedBall_iff y (-z) r).mpr (by simpa only [neg_neg] using hy')⟩
      · rintro ⟨y,hy,hy'⟩
        exact ⟨-y,by simpa only [mem_preimage,neg_neg] using hy,(neg_mem_closedBall_iff y z r).mpr hy'⟩
    exact ReflTransGen.mono (fun u v h ↦ ⟨(hmark u).mpr h.1,(hmark v).mpr h.2.1,h.2.2⟩) _ _
      (T.marked_path j (-z) r e g ((hmark e).mp he) ((hmark g).mp hg))
  proximity ε hε := by
    filter_upwards [T.proximity ε hε] with j hj e he z hz
    exact (neg_mem_closedBall_iff _ _ _).mp (hj e he hz)

theorem modelVoltageLabel_negate (j : ℕ) (u : Vertex (T.m j)) :
    T.negate.modelVoltageLabel j u = -T.modelVoltageLabel j u := rfl

theorem modelStreamLabel_negate (j : ℕ) (f : GridFace (T.m j)) :
    T.negate.modelStreamLabel j f = -T.modelStreamLabel j f := rfl

end ConvergentModelTiling

end AttainmentCarpet
