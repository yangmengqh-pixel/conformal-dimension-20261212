module

public import AttainmentCarpet.EnclosingBlockCurrent
public import AttainmentCarpet.SideFlows
public import AttainmentCarpet.MissingBlocks
public import AttainmentCarpet.BoxBoundaryTiles
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# A cycle of coarse perimeter blocks

The frame uses every outer block once in counterclockwise order.
The first bottom seam is its only crossing of the selected lower ray.
-/

public section

open Function Set
open scoped BigOperators

namespace AttainmentCarpet

private def framePosition (l i : ℕ) : ℕ × ℕ :=
  if i < l then (i,0)
  else if i < 2*l then (l,i-l)
  else if i < 3*l then (3*l-i,l)
  else (0,4*l-i)

private theorem framePosition_bounds {l i : ℕ} (hi : i < 4*l) :
    (framePosition l i).1 ≤ l ∧ (framePosition l i).2 ≤ l ∧
      ((framePosition l i).1 = 0 ∨ (framePosition l i).1 = l ∨
        (framePosition l i).2 = 0 ∨ (framePosition l i).2 = l) := by
  unfold framePosition
  split_ifs <;> dsimp <;> omega

private theorem framePosition_injective {l : ℕ} :
    Injective (fun i : Fin (4*l) ↦ framePosition l i) := by
  intro i j h
  apply Fin.ext
  have hi := i.isLt
  have hj := j.isLt
  dsimp only [framePosition] at h
  split_ifs at h <;> simp only [Prod.mk.injEq,and_true,true_and] at h <;> omega

private def frameEntry {l : ℕ} (i : Fin (4*l)) : SquareSide :=
  if i.val = 0 then .top else if i.val ≤ l then .left
  else if i.val ≤ 2*l then .bottom else if i.val ≤ 3*l then .right else .top

private def frameExit {l : ℕ} (i : Fin (4*l)) : SquareSide :=
  if i.val < l then .right else if i.val < 2*l then .top
  else if i.val < 3*l then .left else .bottom

private theorem frameEntry_ne_exit {l : ℕ} (hl : 0 < l) (i : Fin (4*l)) : frameEntry i ≠ frameExit i := by
  unfold frameEntry frameExit
  split_ifs <;> first | decide | omega

private theorem frameNext_val {l : ℕ} (i : Fin (4*l)) :
    (finRotate (4*l) i).val = if i.val+1 < 4*l then i.val+1 else 0 := by
  generalize he : 4*l = L at i ⊢
  have hL : 0 < L := (Nat.zero_le i.val).trans_lt i.isLt
  obtain ⟨L,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hL.ne'
  rw [coe_finRotate]
  split_ifs
  · have hEq : i.val = L := congrArg Fin.val ‹i = Fin.last L›
    omega
  · rfl
  · rfl
  · have hNe : i.val ≠ L := fun h ↦ ‹i ≠ Fin.last L› (Fin.ext h)
    have hi := i.isLt
    omega

private theorem frameNext_ne {l : ℕ} (i : Fin (4*l)) :
    finRotate (4*l) i ≠ i := by
  intro he
  have h := congrArg Fin.val he
  rw [frameNext_val] at h
  split_ifs at h <;> omega

private theorem frameNext_twice_ne {l : ℕ} (hl : 1 < l) (i : Fin (4*l)) :
    finRotate (4*l) (finRotate (4*l) i) ≠ i := by
  intro he
  have h := congrArg Fin.val he
  rw [frameNext_val,frameNext_val] at h
  split_ifs at h <;> omega

private theorem frame_port_step {l : ℕ} (hl : 1 < l) (i : Fin (4*l)) :
    let a := framePosition l i
    let b := framePosition l (finRotate (4*l) i)
    let s := frameExit i
    let t := frameEntry (finRotate (4*l) i)
    (s = .right ∧ t = .left ∧ b.1 = a.1 + 1 ∧ b.2 = a.2) ∨
    (s = .top ∧ t = .bottom ∧ b.2 = a.2 + 1 ∧ b.1 = a.1) ∨
    (s = .left ∧ t = .right ∧ a.1 = b.1 + 1 ∧ a.2 = b.2) ∨
    (s = .bottom ∧ t = .top ∧ a.2 = b.2 + 1 ∧ a.1 = b.1) := by
  have hi := i.isLt
  dsimp only [framePosition,frameExit,frameEntry]
  rw [frameNext_val]
  split_ifs <;> simp <;> omega

private theorem frame_crossing_at_top {l : ℕ} (hl : 1 < l) (i : Fin (4*l)) (hi : i.val ≠ 0) :
    let a := framePosition l i
    let b := framePosition l (finRotate (4*l) i)
    ((a.1+1 = 1 ∧ b.1 = 1) ∨ (b.1+1 = 1 ∧ a.1 = 1)) → a.2 = l ∧ b.2 = l := by
  have hport := frame_port_step hl i
  dsimp only at hport ⊢
  intro hcross
  rcases hport with ⟨hout,_,hx,hy⟩ | ⟨_,_,_,hx⟩ | ⟨hout,_,hx,hy⟩ | ⟨_,_,_,hx⟩
  · have hb : i.val < l := by
      unfold frameExit at hout
      split_ifs at hout
      assumption
    have ha : (framePosition l i).1 = i.val := by simp [framePosition,hb]
    rcases hcross with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;> omega
  · rcases hcross with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;> omega
  · have hb : 2*l ≤ i.val ∧ i.val < 3*l := by
      unfold frameExit at hout
      split_ifs at hout
      omega
    have ha : (framePosition l i).2 = l := by
      simp [framePosition,show ¬i.val < l by omega,not_lt.mpr hb.1,hb.2]
    exact ⟨ha,hy.symm.trans ha⟩
  · rcases hcross with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;> omega

theorem isRetained_of_outer_row {n : ℕ} {a : Grid n}
    (h : a.1.val = 0 ∨ a.1.val+1 = 3^n ∨ a.2.val = 0 ∨ a.2.val+1 = 3^n) :
    IsRetained a := by
  cases he : missingBlockLabel a with
  | none => exact (missingBlockLabel_eq_none_iff a).mp he
  | some B =>
    obtain ⟨_,hB⟩ := (missingBlockLabel_eq_some_iff a B).mp he
    have ⟨_,hx,hX,hy,hY⟩ := B.bounds_strictly_inside
    obtain ⟨h₀,h₁,h₂,h₃⟩ := hB
    omega

private theorem frameVertex_retained {k : ℕ} (i : Fin (4*(3^k-1)))
    (hx : (framePosition (3^k-1) i).1 < 3^k) (hy : (framePosition (3^k-1) i).2 < 3^k) :
    IsRetained (⟨(framePosition (3^k-1) i).1,hx⟩,⟨(framePosition (3^k-1) i).2,hy⟩) := by
  apply isRetained_of_outer_row
  have h := (framePosition_bounds i.isLt).2.2
  have h₃ := grid_width_pos k
  change (framePosition (3^k-1) i).1 = 0 ∨ (framePosition (3^k-1) i).1+1 = 3^k ∨
    (framePosition (3^k-1) i).2 = 0 ∨ (framePosition (3^k-1) i).2+1 = 3^k
  omega

private def frameVertex {k : ℕ} (i : Fin (4*(3^k-1))) : Vertex k :=
  let hx := (framePosition_bounds i.isLt).1.trans_lt (Nat.sub_lt (grid_width_pos k) (by decide))
  let hy := (framePosition_bounds i.isLt).2.1.trans_lt (Nat.sub_lt (grid_width_pos k) (by decide))
  ⟨(⟨_,hx⟩,⟨_,hy⟩),frameVertex_retained i hx hy⟩

private theorem frameVertex_injective {k : ℕ} : Injective (@frameVertex k) :=
  fun _ _ h ↦ framePosition_injective (congrArg gridPosition h)

private theorem frameVertex_ports {k : ℕ} (hk : 0 < k) (i : Fin (4*(3^k-1))) :
    JoinedPorts (frameVertex i) (frameExit i) (frameVertex (finRotate _ i)) (frameEntry (finRotate _ i)) := by
  have h : 1 < 3^k-1 := by
    have h₃ : 3 ≤ 3^k := Nat.le_pow hk
    omega
  rcases frame_port_step h i with ⟨hs,ht,h₁,h₂⟩ | ⟨hs,ht,h₁,h₂⟩ | ⟨hs,ht,h₁,h₂⟩ | ⟨hs,ht,h₁,h₂⟩
  · exact hs ▸ ht ▸ JoinedPorts.east h₁ (Fin.ext h₂)
  · exact hs ▸ ht ▸ JoinedPorts.north h₁ (Fin.ext h₂)
  · exact hs ▸ ht ▸ JoinedPorts.west h₁ (Fin.ext h₂)
  · exact hs ▸ ht ▸ JoinedPorts.south h₁ (Fin.ext h₂)

theorem exists_outerBlockCycle_current {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {p : ℝ} (hp : 1 < p) :
    let q := p/(p-1)
    let C := (2 : ℝ)^(q-1) * oppositeColumnCapacity m p ^ (1-q)
    ∃ J : Vertex (k+m) × Vertex (k+m) → ℝ,
      (∀ a, vertexCharge J a = 0) ∧ (∑ e ∈ edges (k+m), |J e|^q) ≤ (4*(3^k-1) : ℕ)*(C+1) ∧
      lowerRayFlux J (3^m) (3^m) = 1 ∧
      ∀ e, J e ≠ 0 → ∃ a b : Vertex k, OnWholeGridBoundary a ∧ OnWholeGridBoundary b ∧
        e.1 ∈ range (subcellVertex (m := m) a) ∧ e.2 ∈ range (subcellVertex (m := m) b) := by
  dsimp only
  let l := 3^k-1
  have hl : 1 < l := by
    have h₃ : 3 ≤ 3^k := Nat.le_pow hk
    dsimp only [l]
    omega
  let a : Fin (4*l) ↪ Vertex k := ⟨frameVertex,frameVertex_injective⟩
  let next := finRotate (4*l)
  let hit : Fin (4*l) := ⟨0,by omega⟩
  have ha (u : Fin (4*l)) : OnWholeGridBoundary (a u) := by
    have h := (framePosition_bounds u.isLt).2.2
    change (framePosition l u).1 = 0 ∨ (framePosition l u).1+1 = 3^k ∨
      (framePosition l u).2 = 0 ∨ (framePosition l u).2+1 = 3^k
    have hl' : l+1=3^k := Nat.sub_add_cancel (grid_width_pos k)
    omega
  have hNext : (next hit).val = 1 := by
    change (finRotate (4*l) hit).val = 1
    rw [frameNext_val]
    change (if 0+1 < 4*l then 0+1 else 0)=1
    rw [ite_eq_left (by omega)]
  have hpos : framePosition l (next hit) = (1,0) := by rw [hNext]; exact ite_eq_left hl
  have hhit : framePosition l hit = (0,0) := ite_eq_left (by change 0<l; omega)
  have hX : gridIndex (a (next hit)) 0 = gridIndex (a hit) 0 + 1 :=
    (congrArg Prod.fst hpos).trans (congrArg (·+1) (congrArg Prod.fst hhit).symm)
  have hAt : gridIndex (a (next hit)) 0 = 1 := congrArg Prod.fst hpos
  have hY : 3^m*(gridIndex (a hit) 1+1) ≤ 3^m := by
    change 3^m*((framePosition l hit).2+1) ≤ _
    rw [hhit]
    simp
  have havoid (u : Fin (4*l)) (hu : u ≠ hit) :
      ¬ CoarseRayCrossing m (a u) (a (next u)) 1 (3^m) ∧
      ¬ CoarseRayCrossing m (a (next u)) (a u) 1 (3^m) := by
    have h := frame_crossing_at_top hl u (fun h ↦ hu (Fin.ext h))
    constructor
    · rintro ⟨h₁,h₂,_,h₃⟩
      have he : (framePosition l u).2 = l := (h (Or.inl ⟨h₁,h₂⟩)).1
      change 3^m*(framePosition l u).2 < 3^m at h₃
      rw [he] at h₃
      exact h₃.not_ge (Nat.le_mul_of_pos_right _ (by omega))
    · rintro ⟨h₁,h₂,_,h₃⟩
      have he : (framePosition l (next u)).2 = l := (h (Or.inr ⟨h₁,h₂⟩)).2
      change 3^m*(framePosition l (next u)).2 < 3^m at h₃
      rw [he] at h₃
      exact h₃.not_ge (Nat.le_mul_of_pos_right _ (by omega))
  obtain ⟨W,hW,hsym,hflow⟩ := exists_common_side_flows hm hp
  have hq : 1 ≤ p/(p-1) := (le_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith)
  obtain ⟨J,hJ,hE,hflux,hs⟩ := exists_cycleCurrent_with_unit_ray_flux a next frameNext_ne
    (frameNext_twice_ne hl) frameEntry frameExit (frameEntry_ne_exit (by omega))
    (frameVertex_ports hk) W hW (fun s z ↦ (hsym s z).1) (fun s z ↦ (hsym s z).2)
    hq hflow hit hX hAt hY havoid
  refine ⟨J,hJ,?_,?_,?_⟩
  · simpa only [Fintype.card_fin] using hE
  · simpa only [Nat.mul_one] using hflux
  · intro e he
    obtain ⟨u,v,hu,hv⟩ := hs e he
    exact ⟨a u,a v,ha u,ha v,hu,hv⟩

private def bottomRouteIndex {l : ℕ} (hl : 0 < l) (j : Fin (3*l+1)) : Fin (4*l) :=
  if h : j.val = 3*l then ⟨0,by omega⟩ else ⟨l+j.val,by have := j.isLt; omega⟩

private theorem bottomRouteIndex_injective {l : ℕ} (hl : 0 < l) :
    Injective (bottomRouteIndex hl) := by
  intro i j h
  apply Fin.ext
  have he := congrArg Fin.val h
  simp only [bottomRouteIndex,apply_dite Fin.val] at he
  split_ifs at he <;> omega

private theorem bottomRouteIndex_step {l : ℕ} (hl : 0 < l) (j : Fin (3*l)) :
    finRotate (4*l) (bottomRouteIndex hl j.castSucc) = bottomRouteIndex hl j.succ := by
  apply Fin.ext
  have hj := j.isLt
  rw [frameNext_val]
  simp only [bottomRouteIndex,apply_dite Fin.val,Fin.val_castSucc,Fin.val_succ,dite_eq_ite]
  rw [ite_eq_right hj.ne]
  split_ifs <;> omega

private theorem bottomRoute_on_outer_sides {l : ℕ} (hl : 0 < l) (j : Fin (3*l+1)) :
    let b := framePosition l (bottomRouteIndex hl j)
    b.1 = 0 ∨ b.1 = l ∨ b.2 = l := by
  simp only [bottomRouteIndex,apply_dite Fin.val,dite_eq_ite,framePosition]
  have hj := j.isLt
  split_ifs <;> dsimp <;> omega

private theorem bottom_subcell_probability {k m : ℕ} (a : Vertex k) (ha : gridIndex a 1 = 0)
    (μ : Vertex m → ℝ) (hμ : IsPortProbability SquareSide.bottom.Contains μ) :
    let P (i : Fin (3^(k+m))) := subcellWeight a μ (SquareSide.bottom.portVertex (k+m) i)
    (∀ i, 0 ≤ P i) ∧ (∑ i, P i = 1) ∧
      (∀ i, P i ≠ 0 → 3^m*gridIndex a 0 ≤ i.val ∧ i.val < 3^m*(gridIndex a 0+1)) ∧
      ∀ z : Vertex (k+m), 0 < z.val.2.val → subcellWeight a μ z = 0 := by
  have hsupp (z : Vertex (k+m)) (h : subcellWeight a μ z ≠ 0) :
      ∃ b : Vertex m, z = subcellVertex a b ∧ gridIndex b 1 = 0 := by
    by_contra hn
    apply h
    unfold subcellWeight
    apply Finset.sum_eq_zero
    intro b _
    split_ifs with he
    · exact hμ.support b (fun hb ↦ hn ⟨b,he.symm,hb⟩)
    · rfl
  have hrow (z : Vertex (k+m)) (h : subcellWeight a μ z ≠ 0) : gridIndex z 1 = 0 := by
    obtain ⟨b,rfl,hb⟩ := hsupp z h
    rw [gridIndex_subcellVertex,ha,hb,mul_zero,zero_add]
  dsimp only
  refine ⟨?_,?_,?_,fun z hz ↦ by_contra fun h ↦ hz.ne' (hrow z h)⟩
  · intro i
    unfold subcellWeight
    exact Finset.sum_nonneg fun b _ ↦ by split_ifs <;> first | exact hμ.nonneg b | exact le_rfl
  · rw [SquareSide.sum_portVertex_of_supported SquareSide.bottom _
      (fun z hz ↦ by_contra fun h ↦ hz ((SquareSide.contains_bottom_iff z).mpr (hrow z h)))]
    unfold subcellWeight
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq,Finset.mem_univ,ite_true] using hμ.total
  · intro i hi
    obtain ⟨b,hb,_⟩ := hsupp _ hi
    have h := congrArg (fun z ↦ gridIndex z 0) hb
    rw [gridIndex_subcellVertex] at h
    change i.val = 3^m*gridIndex a 0+gridIndex b 0 at h
    have hlt : gridIndex b 0 < 3^m := b.val.1.isLt
    rw [h,Nat.mul_add,Nat.mul_one]
    omega

theorem exists_outerBlockChain_current {k m : ℕ} (hk : 0 < k) (hm : 0 < m) {p : ℝ} (hp : 1 < p) :
    let q := p/(p-1)
    let C := (2 : ℝ)^(q-1) * oppositeColumnCapacity m p ^ (1-q)
    let d := 3^m
    let r := d*(3^k-1)
    ∃ (J : Vertex (k+m) × Vertex (k+m) → ℝ) (P Q : Fin (3^(k+m)) → ℝ),
      (∀ i, 0 ≤ P i ∧ 0 ≤ Q i) ∧ (∑ i, P i = 1) ∧ (∑ i, Q i = 1) ∧
      (∀ i, P i ≠ 0 → i.val < d) ∧ (∀ i, Q i ≠ 0 → r ≤ i.val) ∧
      (∀ z : Vertex (k+m), 0 < z.val.2.val → vertexCharge J z = 0) ∧
      (∀ i, vertexCharge J (SquareSide.bottom.portVertex (k+m) i) = P i-Q i) ∧
      (∑ e ∈ edges (k+m), |J e|^q) ≤ ((3*(3^k-1)+1 : ℕ) : ℝ)*(C+1) ∧
      ∀ e, J e ≠ 0 → ∃ a b : Vertex k,
        (gridIndex a 0 = 0 ∨ gridIndex a 0 = 3^k-1 ∨ gridIndex a 1 = 3^k-1) ∧
        (gridIndex b 0 = 0 ∨ gridIndex b 0 = 3^k-1 ∨ gridIndex b 1 = 3^k-1) ∧
        e.1 ∈ range (subcellVertex (m := m) a) ∧ e.2 ∈ range (subcellVertex (m := m) b) := by
  dsimp only
  let l := 3^k-1
  have hl : 1 < l := by
    have h₃ : 3 ≤ 3^k := Nat.le_pow hk
    dsimp only [l]
    omega
  let idx := bottomRouteIndex (l := l) (zero_lt_one.trans hl)
  let a : Fin (3*l+1) ↪ Vertex k := ⟨fun j ↦ frameVertex (idx j),
    frameVertex_injective.comp (bottomRouteIndex_injective _)⟩
  let s (j : Fin (3*l+1)) := if j.val = 0 then SquareSide.bottom else frameEntry (idx j)
  let t (j : Fin (3*l+1)) := if j.val = 3*l then SquareSide.bottom else frameExit (idx j)
  have hstart : (idx 0).val = l := by
    change (bottomRouteIndex _ (0 : Fin (3*l+1))).val = l
    simp only [bottomRouteIndex,apply_dite Fin.val,dite_eq_ite]
    change (if 0=3*l then 0 else l+0) = l
    rw [ite_eq_right (by omega),Nat.add_zero]
  have hend : (idx (Fin.last (3*l))).val = 0 := by
    simp [idx,bottomRouteIndex]
  have hst (j : Fin (3*l+1)) : s j ≠ t j := by
    by_cases h₀ : j.val = 0
    · have he : j = 0 := Fin.ext h₀
      subst j
      simp [s,t,frameExit,hstart,show l < 2*l by omega,show l ≠ 0 by omega]
    by_cases h₁ : j.val = 3*l
    · have he : j = Fin.last (3*l) := Fin.ext h₁
      subst j
      simp [s,t,frameEntry,hend,show 3*l ≠ 0 by omega]
    · simpa only [s,t,ite_eq_right h₀,ite_eq_right h₁] using frameEntry_ne_exit (zero_lt_one.trans hl) (idx j)
  have hjoin (j : Fin (3*l)) : JoinedPorts (a j.castSucc) (t j.castSucc) (a j.succ) (s j.succ) := by
    have he : finRotate (4*l) (idx j.castSucc) = idx j.succ := bottomRouteIndex_step _ j
    have h := frameVertex_ports hk (idx j.castSucc)
    change JoinedPorts (frameVertex (idx j.castSucc)) (frameExit (idx j.castSucc))
      (frameVertex (finRotate (4*l) (idx j.castSucc))) (frameEntry (finRotate (4*l) (idx j.castSucc))) at h
    rw [he] at h
    simpa only [a,s,t,Fin.val_castSucc,Fin.val_succ,ite_eq_right j.isLt.ne,
      ite_eq_right (Nat.add_one_ne_zero _),Function.Embedding.coeFn_mk] using h
  have hstartPos : framePosition l (idx 0) = (l,0) := by
    rw [hstart]
    simp [framePosition,show l < 2*l by omega]
  have hendPos : framePosition l (idx (Fin.last (3*l))) = (0,0) := by
    rw [hend]
    simp [framePosition,show 0 < l by omega]
  obtain ⟨W,hW,hsym,hflow⟩ := exists_common_side_flows hm hp
  have hq : 1 ≤ p/(p-1) := (le_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith)
  obtain ⟨J,hJ,hE,hs⟩ := exists_chainCurrent a s t hst hjoin W hW
    (fun s z ↦ (hsym s z).1) (fun s z ↦ (hsym s z).2) hq hflow
  let A := a (Fin.last (3*l))
  let B := a 0
  have hA₀ : gridIndex A 0 = 0 := congrArg Prod.fst hendPos
  have hA₁ : gridIndex A 1 = 0 := congrArg Prod.snd hendPos
  have hB₀ : gridIndex B 0 = l := congrArg Prod.fst hstartPos
  have hB₁ : gridIndex B 1 = 0 := congrArg Prod.snd hstartPos
  have hcharge (z : Vertex (k+m)) :
      vertexCharge J z = subcellWeight A (W .bottom) z - subcellWeight B (W .bottom) z := by
    simpa only [A,B,s,t,Fin.val_zero,Fin.val_last,ite_true] using hJ z
  obtain ⟨hP,hPt,hPs,hPz⟩ := bottom_subcell_probability A hA₁ _ (hW .bottom)
  obtain ⟨hQ,hQt,hQs,hQz⟩ := bottom_subcell_probability B hB₁ _ (hW .bottom)
  refine ⟨J,_,_,fun i ↦ ⟨hP i,hQ i⟩,hPt,hQt,?_,?_,?_,fun i ↦ hcharge _,?_,?_⟩
  · intro i hi
    have h := (hPs i hi).2
    rw [hA₀,Nat.zero_add,Nat.mul_one] at h
    exact h
  · intro i hi
    have h := (hQs i hi).1
    rwa [hB₀] at h
  · intro z hz
    rw [hcharge,hPz z hz,hQz z hz,sub_self]
  · refine hE.trans ?_
    simp only [l,Nat.cast_add,Nat.cast_mul,Nat.cast_one]
    linarith only
  · intro e he
    obtain ⟨i,j,hi,hj⟩ := hs e he
    exact ⟨a i,a j,bottomRoute_on_outer_sides _ i,bottomRoute_on_outer_sides _ j,hi,hj⟩

end AttainmentCarpet
