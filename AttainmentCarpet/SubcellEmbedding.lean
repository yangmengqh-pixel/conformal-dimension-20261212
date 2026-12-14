module

public import AttainmentCarpet.NormalizedCells
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Fine networks inside a retained square

Appending the retained digits of a model vertex identifies it with a
fine vertex of a fixed square. The identification preserves side edges
and their geometric midpoints.
-/

public section

open Function Set

namespace AttainmentCarpet

private theorem vertex_eq_of_gridIndex {n : ℕ} {a b : Vertex n}
    (h : ∀ j, gridIndex a j = gridIndex b j) : a = b :=
  Subtype.ext (Prod.ext (Fin.ext (h 0)) (Fin.ext (h 1)))

theorem gridIndex_childVertex {n : ℕ} (a : Vertex n) (d : Vertex 1) (j : Fin 2) :
    gridIndex (childVertex a d) j = 3 * gridIndex a j + gridIndex d j := by
  fin_cases j <;> rfl

private theorem gridIndex_parentVertex {n : ℕ} (a : Vertex (n + 1)) (j : Fin 2) :
    gridIndex (parentVertex a) j = gridIndex a j / 3 := by
  fin_cases j <;> rfl

private theorem gridIndex_finalDigit {n : ℕ} (a : Vertex (n + 1)) (j : Fin 2) :
    gridIndex (finalDigit a) j = gridIndex a j % 3 := by
  fin_cases j <;> rfl

/-- Prepend the address of the coarse square to a fine model address. -/
@[expose] def subcellVertex {k : ℕ} (a : Vertex k) : {m : ℕ} → Vertex m → Vertex (k + m)
  | 0, _ => a
  | m + 1, b => childVertex (subcellVertex (m := m) a (parentVertex b)) (finalDigit b)

theorem gridIndex_subcellVertex {k m : ℕ} (a : Vertex k) (b : Vertex m) (j : Fin 2) :
    gridIndex (subcellVertex a b) j = 3 ^ m * gridIndex a j + gridIndex b j := by
  induction m with
  | zero =>
    have h : gridIndex b j = 0 := by
      fin_cases j
      · exact Fin.val_eq_zero b.val.1
      · exact Fin.val_eq_zero b.val.2
    simp only [subcellVertex, h, pow_zero, one_mul, add_zero]
  | succ m ih =>
    rw [subcellVertex, gridIndex_childVertex, ih, gridIndex_parentVertex, gridIndex_finalDigit]
    calc
      _ = 3 ^ (m + 1) * gridIndex a j + (gridIndex b j % 3 + 3 * (gridIndex b j / 3)) := by
        rw [pow_succ]
        ring
      _ = _ := by rw [Nat.mod_add_div]

theorem gridMapOnCarpet_subcellVertex {k m : ℕ} (a : Vertex k) (b : Vertex m) (x : Carpet) :
    gridMapOnCarpet (subcellVertex a b) x = gridMapOnCarpet a (gridMapOnCarpet b x) := by
  apply Subtype.ext
  apply PiLp.ext
  intro j
  change gridMap (subcellVertex a b) x.val j = gridMap a (gridMap b x.val) j
  have hidx : (gridIndex (subcellVertex a b) j : ℝ) = (3:ℝ)^m*gridIndex a j+gridIndex b j := by
    exact_mod_cast gridIndex_subcellVertex a b j
  rw [gridMap_apply,gridMap_apply,gridMap_apply,hidx,pow_add]
  field_simp [show (3:ℝ)^k ≠ 0 by positivity,show (3:ℝ)^m ≠ 0 by positivity]
  ring

theorem gridCellInCarpet_subcell_subset {k m : ℕ} (a : Vertex k) (b : Vertex m) :
    gridCellInCarpet (subcellVertex a b) ⊆ gridCellInCarpet a := by
  rw [← range_gridMapOnCarpet,← range_gridMapOnCarpet]
  rintro _ ⟨x,rfl⟩
  exact ⟨gridMapOnCarpet b x,(gridMapOnCarpet_subcellVertex a b x).symm⟩

theorem injective_subcellVertex {k m : ℕ} (a : Vertex k) :
    Injective (subcellVertex (m := m) a) := by
  intro b c h
  apply vertex_eq_of_gridIndex
  intro j
  have hj := congrArg (fun v ↦ gridIndex v j) h
  simpa only [gridIndex_subcellVertex, Nat.add_left_cancel_iff] using hj

theorem gridIndex_subcellVertex_div {k m : ℕ} (a : Vertex k) (b : Vertex m) (j : Fin 2) :
    gridIndex (subcellVertex a b) j / 3 ^ m = gridIndex a j := by
  have hj : gridIndex b j < 3 ^ m := by
    fin_cases j
    · exact b.val.1.isLt
    · exact b.val.2.isLt
  rw [gridIndex_subcellVertex, Nat.mul_add_div (grid_width_pos m), Nat.div_eq_of_lt hj, add_zero]

theorem subcellVertex_ranges_disjoint {k m : ℕ} {a b : Vertex k} (hab : a ≠ b) :
    Disjoint (range (subcellVertex (m := m) a)) (range (subcellVertex (m := m) b)) := by
  refine Set.disjoint_left.mpr fun x hx hy ↦ ?_
  obtain ⟨u, hu⟩ := hx
  obtain ⟨v, hv⟩ := hy
  apply hab
  apply vertex_eq_of_gridIndex
  intro j
  have he := congrArg (fun w : Vertex (k + m) ↦ gridIndex w j / 3 ^ m) (hu.trans hv.symm)
  simpa only [gridIndex_subcellVertex_div] using he

theorem mem_range_subcellVertex_iff {k m : ℕ} (a : Vertex k) (b : Vertex (k + m)) :
    b ∈ range (subcellVertex (m := m) a) ↔ ∀ j,
      3 ^ m * gridIndex a j ≤ gridIndex b j ∧ gridIndex b j < 3 ^ m * gridIndex a j + 3 ^ m := by
  constructor
  · rintro ⟨d, rfl⟩ j
    rw [gridIndex_subcellVertex]
    have hj : gridIndex d j < 3 ^ m := by
      fin_cases j
      · exact d.val.1.isLt
      · exact d.val.2.isLt
    omega
  · induction m with
    | zero =>
      intro h
      refine ⟨cornerVertex 0, vertex_eq_of_gridIndex fun j ↦ ?_⟩
      have hj := h j
      rw [pow_zero, one_mul] at hj
      change gridIndex a j = gridIndex b j
      omega
    | succ m ih =>
      intro h
      have hp (j : Fin 2) : 3 ^ m * gridIndex a j ≤ gridIndex (parentVertex b) j ∧
          gridIndex (parentVertex b) j < 3 ^ m * gridIndex a j + 3 ^ m := by
        rw [gridIndex_parentVertex]
        have hj := h j
        rw [pow_succ', mul_assoc] at hj
        omega
      obtain ⟨d, hd⟩ := ih (parentVertex b) hp
      exact ⟨childVertex d (finalDigit b), by
        rw [subcellVertex, parentVertex_childVertex, finalDigit_childVertex, hd,
          childVertex_parent_finalDigit]⟩

theorem gridMap_subcellVertex {k m : ℕ} (a : Vertex k) (b : Vertex m) (x : Plane) :
    gridMap (subcellVertex a b) x = gridMap a (gridMap b x) := by
  apply PiLp.ext
  intro j
  rw [gridMap_apply, gridMap_apply, gridMap_apply, gridIndex_subcellVertex,
    Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, pow_add]
  field_simp
  ring

private theorem isSideEdge_iff_gridIndex {n : ℕ} {a b : Vertex n} :
    IsSideEdge a b ↔
      (gridIndex b 0 = gridIndex a 0 + 1 ∧ gridIndex b 1 = gridIndex a 1) ∨
      (gridIndex b 1 = gridIndex a 1 + 1 ∧ gridIndex b 0 = gridIndex a 0) := by
  constructor
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inl ⟨h, congrArg Fin.val h'⟩
    · exact Or.inr ⟨h, congrArg Fin.val h'⟩
  · rintro (⟨h, h'⟩ | ⟨h, h'⟩)
    · exact Or.inl ⟨h, Fin.ext h'⟩
    · exact Or.inr ⟨h, Fin.ext h'⟩

theorem isSideEdge_subcellVertex_iff {k m : ℕ} (a : Vertex k) (b c : Vertex m) :
    IsSideEdge (subcellVertex a b) (subcellVertex a c) ↔ IsSideEdge b c := by
  simp only [isSideEdge_iff_gridIndex, gridIndex_subcellVertex]
  omega

/-- Map both endpoints of an ordered pair into the coarse cell. -/
@[expose] def subcellEdgeEmbedding {k m : ℕ} (a : Vertex k) :
    (Vertex m × Vertex m) ↪ (Vertex (k + m) × Vertex (k + m)) where
  toFun e := (subcellVertex a e.1, subcellVertex a e.2)
  inj' := by
    intro e f hef
    exact Prod.ext (injective_subcellVertex a (congrArg Prod.fst hef))
      (injective_subcellVertex a (congrArg Prod.snd hef))

theorem subcellEdgeEmbedding_mem_edges {k m : ℕ} (a : Vertex k) {e : Vertex m × Vertex m}
    (he : e ∈ edges m) : subcellEdgeEmbedding a e ∈ edges (k + m) :=
  Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, (isSideEdge_subcellVertex_iff a _ _).mpr (Finset.mem_filter.mp he).2⟩

/-- The embedding of ordered side edges into the full fine network. -/
@[expose] def subcellEdge {k m : ℕ} (a : Vertex k) :
    ↥(edges m) ↪ ↥(edges (k + m)) where
  toFun e := ⟨subcellEdgeEmbedding a e.val, subcellEdgeEmbedding_mem_edges a e.property⟩
  inj' := fun _ _ h ↦ Subtype.ext ((subcellEdgeEmbedding a).injective (congrArg Subtype.val h))

theorem edgeMidpoint_subcellEdge {k m : ℕ} (a : Vertex k) (e : ↥(edges m)) :
    edgeMidpointInCarpet (subcellEdge a e) = gridMapOnCarpet a (edgeMidpointInCarpet e) := by
  apply Subtype.ext
  rw [edgeMidpointInCarpet_val, show (gridMapOnCarpet a (edgeMidpointInCarpet e)).val =
    gridMap a (edgeMidpointInCarpet e).val from rfl, edgeMidpointInCarpet_val]
  change gridSideMidpoint (subcellVertex a e.val.1, subcellVertex a e.val.2) =
    gridMap a (gridSideMidpoint e.val)
  have h : (subcellVertex a e.val.1).val.2 = (subcellVertex a e.val.2).val.2 ↔
      e.val.1.val.2 = e.val.2.val.2 := by
    rw [Fin.ext_iff, Fin.ext_iff]
    change gridIndex (subcellVertex a e.val.1) 1 = gridIndex (subcellVertex a e.val.2) 1 ↔
      gridIndex e.val.1 1 = gridIndex e.val.2 1
    simp only [gridIndex_subcellVertex, Nat.add_left_cancel_iff]
  unfold gridSideMidpoint
  simp only [h, gridMap_subcellVertex]
  split_ifs <;> rfl

theorem edgeMidpoint_unit_coordinates {m : ℕ} (e : ↥(edges m)) (j : Fin 2) :
    0 < (edgeMidpointInCarpet e).val j ∧ (edgeMidpointInCarpet e).val j < 1 := by
  have hpow : 0 < (3 : ℝ) ^ m := by positivity
  have hscaled (q : Plane) (i : Fin 2) :
      (3 : ℝ) ^ m * gridMap e.val.1 q i = q i + gridIndex e.val.1 i := by
    rw [gridMap_apply, mul_div_cancel₀ _ hpow.ne']
  have h : 0 < (3 : ℝ) ^ m * (edgeMidpointInCarpet e).val j ∧
      (3 : ℝ) ^ m * (edgeMidpointInCarpet e).val j < (3 : ℝ) ^ m := by
    rw [edgeMidpointInCarpet_val]
    rcases (Finset.mem_filter.mp e.property).2 with ⟨hstep, hsame⟩ | ⟨hstep, hsame⟩
    · rw [gridSideMidpoint, ite_eq_left hsame.symm, hscaled]
      fin_cases j
      · change 0 < 1 + (e.val.1.val.1.val : ℝ) ∧
          1 + (e.val.1.val.1.val : ℝ) < (3 : ℝ) ^ m
        have hs : (e.val.2.val.1.val : ℝ) = (e.val.1.val.1.val : ℝ) + 1 := by exact_mod_cast hstep
        have hb : (e.val.2.val.1.val : ℝ) < (3 : ℝ) ^ m := by exact_mod_cast e.val.2.val.1.isLt
        exact ⟨by positivity, by linarith only [hs, hb]⟩
      · change 0 < 1 / 2 + (e.val.1.val.2.val : ℝ) ∧
          1 / 2 + (e.val.1.val.2.val : ℝ) < (3 : ℝ) ^ m
        have hb : (e.val.1.val.2.val : ℝ) + 1 ≤ (3 : ℝ) ^ m := by
          exact_mod_cast Nat.succ_le_of_lt e.val.1.val.2.isLt
        exact ⟨by positivity, by linarith only [hb]⟩
    · have hne : e.val.1.val.2 ≠ e.val.2.val.2 := by
        intro he
        have hv := congrArg Fin.val he
        omega
      rw [gridSideMidpoint, ite_eq_right hne, hscaled]
      fin_cases j
      · change 0 < 1 / 2 + (e.val.1.val.1.val : ℝ) ∧
          1 / 2 + (e.val.1.val.1.val : ℝ) < (3 : ℝ) ^ m
        have hb : (e.val.1.val.1.val : ℝ) + 1 ≤ (3 : ℝ) ^ m := by
          exact_mod_cast Nat.succ_le_of_lt e.val.1.val.1.isLt
        exact ⟨by positivity, by linarith only [hb]⟩
      · change 0 < 1 + (e.val.1.val.2.val : ℝ) ∧
          1 + (e.val.1.val.2.val : ℝ) < (3 : ℝ) ^ m
        have hs : (e.val.2.val.2.val : ℝ) = (e.val.1.val.2.val : ℝ) + 1 := by exact_mod_cast hstep
        have hb : (e.val.2.val.2.val : ℝ) < (3 : ℝ) ^ m := by exact_mod_cast e.val.2.val.2.isLt
        exact ⟨by positivity, by linarith only [hs, hb]⟩
  refine ⟨lt_of_mul_lt_mul_left ?_ hpow.le, lt_of_mul_lt_mul_left ?_ hpow.le⟩
  · rw [mul_zero]
    exact h.1
  · rw [mul_one]
    exact h.2

theorem edgeMidpoint_subcellEdge_mem_interior {k m : ℕ} (a : Vertex k) (e : ↥(edges m)) :
    edgeMidpointInCarpet (subcellEdge a e) ∈ gridCellInterior a := by
  rw [edgeMidpoint_subcellEdge]
  intro j
  have h := edgeMidpoint_unit_coordinates e j
  have hscale : (3 : ℝ) ^ k * gridMap a (edgeMidpointInCarpet e).val j =
      (edgeMidpointInCarpet e).val j + (gridIndex a j : ℝ) := by
    rw [gridMap_apply, mul_div_cancel₀ _ (by positivity)]
  change (gridIndex a j : ℝ) < (3 : ℝ) ^ k * gridMap a (edgeMidpointInCarpet e).val j ∧
    (3 : ℝ) ^ k * gridMap a (edgeMidpointInCarpet e).val j < (gridIndex a j : ℝ) + 1
  rw [hscale]
  exact ⟨by linarith only [h.1], by linarith only [h.2]⟩

/-- The edges of the local network are precisely the full-network edges
with midpoint in the open coarse square. -/
theorem mem_range_subcellEdge_iff {k m : ℕ} (a : Vertex k) (e : ↥(edges (k + m))) :
    e ∈ range (subcellEdge (m := m) a) ↔ edgeMidpointInCarpet e ∈ gridCellInterior a := by
  constructor
  · rintro ⟨e, rfl⟩
    exact edgeMidpoint_subcellEdge_mem_interior a e
  · intro he
    let z := edgeMidpointInCarpet e
    have hcell (b : Vertex (k + m)) (hb : z.val ∈ gridCell b) :
        b ∈ range (subcellVertex (m := m) a) := by
      apply (mem_range_subcellVertex_iff a b).mpr
      intro j
      have hscale : (3 : ℝ) ^ (k + m) * z.val j = (3 : ℝ) ^ m * ((3 : ℝ) ^ k * z.val j) := by
        rw [pow_add]
        ring
      have hj := he j
      have hpow : 0 < (3 : ℝ) ^ m := by positivity
      have hlo : (3 : ℝ) ^ m * (gridIndex a j : ℝ) < (3 : ℝ) ^ (k + m) * z.val j :=
        hscale.symm ▸ mul_lt_mul_of_pos_left hj.1 hpow
      have hhi : (3 : ℝ) ^ (k + m) * z.val j <
          (3 : ℝ) ^ m * (gridIndex a j : ℝ) + (3 : ℝ) ^ m := by
        rw [hscale]
        calc
          _ < (3 : ℝ) ^ m * ((gridIndex a j : ℝ) + 1) := mul_lt_mul_of_pos_left hj.2 hpow
          _ = _ := by rw [mul_add, mul_one]
      have hsq := mem_gridSquare_iff.mp (gridCell_subset_gridSquare _ hb) j
      have hn : (3 : ℕ) ^ m * gridIndex a j < gridIndex b j + 1 := by
        exact_mod_cast hlo.trans_le hsq.2
      exact ⟨Nat.lt_succ_iff.mp hn, by exact_mod_cast hsq.1.trans_lt hhi⟩
    obtain ⟨b, hb⟩ := hcell e.val.1 (edgeMidpointInCarpet_mem_cells e).1
    obtain ⟨c, hc⟩ := hcell e.val.2 (edgeMidpointInCarpet_mem_cells e).2
    have hs : IsSideEdge (subcellVertex a b) (subcellVertex a c) := by
      rw [hb, hc]
      exact (Finset.mem_filter.mp e.property).2
    let e' : ↥(edges m) := ⟨(b, c), Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (isSideEdge_subcellVertex_iff a b c).mp hs⟩⟩
    exact ⟨e', Subtype.ext (Prod.ext hb hc)⟩

end AttainmentCarpet
