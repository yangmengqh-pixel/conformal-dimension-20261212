module

public import AttainmentCarpet.PartialAnnulusOffsets
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Route a chain along the retained part of the outer ring

The initial and terminal ports face the missing part of the ring.
Their probability laws are the only charges of the assembled current.
-/

public section

open Function Set
open scoped BigOperators

namespace AttainmentCarpet

@[expose] def retainedAnnulusBlock {k x y : ℕ}
    (hx₀ : 0 < x) (hx : x < 3 ^ k) (hy₀ : 0 < y) (hy : y < 3 ^ k)
    (i : Fin 68) (hi : IsRetained (quadrantGrid x y hx₀ hx hy₀ hy (annulusQuadrant i))) :
    Vertex (k + 2) :=
  subcellVertex ⟨quadrantGrid x y hx₀ hx hy₀ hy (annulusQuadrant i), hi⟩
    ⟨annulusDigit i, annulusDigit_retained i⟩

theorem retainedAnnulusBlock_index_zero {k x y : ℕ}
    (hx₀ : 0 < x) (hx : x < 3 ^ k) (hy₀ : 0 < y) (hy : y < 3 ^ k)
    (i : Fin 68) (hi : IsRetained (quadrantGrid x y hx₀ hx hy₀ hy (annulusQuadrant i))) :
    gridIndex (retainedAnnulusBlock hx₀ hx hy₀ hy i hi) 0 = 9 * (x - 1) + (annulusOffset i).1 := by
  rw [retainedAnnulusBlock, gridIndex_subcellVertex]
  change 9 * (x - 1 + (annulusOffset i).1 / 9) + (annulusOffset i).1 % 9 = _
  omega

theorem retainedAnnulusBlock_index_one {k x y : ℕ}
    (hx₀ : 0 < x) (hx : x < 3 ^ k) (hy₀ : 0 < y) (hy : y < 3 ^ k)
    (i : Fin 68) (hi : IsRetained (quadrantGrid x y hx₀ hx hy₀ hy (annulusQuadrant i))) :
    gridIndex (retainedAnnulusBlock hx₀ hx hy₀ hy i hi) 1 = 9 * (y - 1) + (annulusOffset i).2 := by
  rw [retainedAnnulusBlock, gridIndex_subcellVertex]
  change 9 * (y - 1 + (annulusOffset i).2 / 9) + (annulusOffset i).2 % 9 = _
  omega

theorem joinedPorts_retainedAnnulusBlock {k x y : ℕ}
    (hx₀ : 0 < x) (hx : x < 3 ^ k) (hy₀ : 0 < y) (hy : y < 3 ^ k)
    (i : Fin 68) (hi : IsRetained (quadrantGrid x y hx₀ hx hy₀ hy (annulusQuadrant i)))
    (hj : IsRetained (quadrantGrid x y hx₀ hx hy₀ hy (annulusQuadrant (annulusNext i)))) :
    JoinedPorts (retainedAnnulusBlock hx₀ hx hy₀ hy i hi) (annulusExit i)
      (retainedAnnulusBlock hx₀ hx hy₀ hy (annulusNext i) hj) (annulusEntry (annulusNext i)) := by
  let a := retainedAnnulusBlock hx₀ hx hy₀ hy i hi
  let b := retainedAnnulusBlock hx₀ hx hy₀ hy (annulusNext i) hj
  have ha₁ : a.val.1.val = 9 * (x - 1) + (annulusOffset i).1 :=
    retainedAnnulusBlock_index_zero hx₀ hx hy₀ hy i hi
  have ha₂ : a.val.2.val = 9 * (y - 1) + (annulusOffset i).2 :=
    retainedAnnulusBlock_index_one hx₀ hx hy₀ hy i hi
  have hb₁ : b.val.1.val = 9 * (x - 1) + (annulusOffset (annulusNext i)).1 :=
    retainedAnnulusBlock_index_zero hx₀ hx hy₀ hy (annulusNext i) hj
  have hb₂ : b.val.2.val = 9 * (y - 1) + (annulusOffset (annulusNext i)).2 :=
    retainedAnnulusBlock_index_one hx₀ hx hy₀ hy (annulusNext i) hj
  change JoinedPorts a (annulusExit i) b (annulusEntry (annulusNext i))
  rcases annulus_port_step i with ⟨hs, ht, h₁, h₂⟩ | ⟨hs, ht, h₁, h₂⟩ |
    ⟨hs, ht, h₁, h₂⟩ | ⟨hs, ht, h₁, h₂⟩
  · exact hs ▸ ht ▸ JoinedPorts.east (by omega) (Fin.ext (by omega))
  · exact hs ▸ ht ▸ JoinedPorts.north (by omega) (Fin.ext (by omega))
  · exact hs ▸ ht ▸ JoinedPorts.west (by omega) (Fin.ext (by omega))
  · exact hs ▸ ht ▸ JoinedPorts.south (by omega) (Fin.ext (by omega))

/-- Ring index with the start rotated so that the retained blocks come first. -/
@[expose] def partialAnnulusIndex (start : Fin 4) (two : Bool) (i : Fin (partialAnnulusLength two)) :
    Fin 68 := annulusShift start ⟨i.val, i.isLt.trans (partialAnnulusLength_bounds two).2⟩

theorem partialAnnulusIndex_injective (start : Fin 4) (two : Bool) :
    Injective (partialAnnulusIndex start two) := by
  intro i j h
  exact Fin.ext (congrArg (fun z : Fin 68 ↦ z.val) (annulusShift_injective start h))

theorem partialAnnulusIndex_succ (start : Fin 4) (two : Bool) (i : Fin (partialAnnulusLength two))
    (hi : i.val + 1 < partialAnnulusLength two) :
    partialAnnulusIndex start two ⟨i.val + 1, hi⟩ = annulusNext (partialAnnulusIndex start two i) := by
  unfold partialAnnulusIndex
  rw [← annulusShift_succ, annulusNext]
  apply congrArg (annulusShift start)
  have hL := (partialAnnulusLength_bounds two).2
  have h := finRotate_of_lt (by omega : i.val < 67)
  exact h.symm

@[expose] def partialAnnulusBlock {k x y : ℕ}
    (hx₀ : 0 < x) (hx : x < 3 ^ k) (hy₀ : 0 < y) (hy : y < 3 ^ k)
    (start : Fin 4) (two : Bool)
    (hchunk : ∀ i : Fin 68, i.val < partialAnnulusLength two →
      IsRetained (quadrantGrid x y hx₀ hx hy₀ hy (annulusQuadrant (annulusShift start i))))
    (i : Fin (partialAnnulusLength two)) : Vertex (k + 2) :=
  retainedAnnulusBlock hx₀ hx hy₀ hy (partialAnnulusIndex start two i) (hchunk _ i.isLt)

theorem injective_partialAnnulusBlock {k x y : ℕ}
    (hx₀ : 0 < x) (hx : x < 3 ^ k) (hy₀ : 0 < y) (hy : y < 3 ^ k)
    (start : Fin 4) (two : Bool)
    (hchunk : ∀ i : Fin 68, i.val < partialAnnulusLength two →
      IsRetained (quadrantGrid x y hx₀ hx hy₀ hy (annulusQuadrant (annulusShift start i)))) :
    Injective (partialAnnulusBlock hx₀ hx hy₀ hy start two hchunk) := by
  intro i j h
  apply partialAnnulusIndex_injective start two
  apply annulusOffset_injective
  have e₀ (i : Fin (partialAnnulusLength two)) :
      gridIndex (partialAnnulusBlock hx₀ hx hy₀ hy start two hchunk i) 0 =
        9 * (x - 1) + (annulusOffset (partialAnnulusIndex start two i)).1 :=
    retainedAnnulusBlock_index_zero hx₀ hx hy₀ hy _ _
  have e₁ (i : Fin (partialAnnulusLength two)) :
      gridIndex (partialAnnulusBlock hx₀ hx hy₀ hy start two hchunk i) 1 =
        9 * (y - 1) + (annulusOffset (partialAnnulusIndex start two i)).2 :=
    retainedAnnulusBlock_index_one hx₀ hx hy₀ hy _ _
  have h₀ := congrArg (fun u ↦ gridIndex u 0) h
  have h₁ := congrArg (fun u ↦ gridIndex u 1) h
  rw [e₀, e₀] at h₀
  rw [e₁, e₁] at h₁
  exact Prod.ext (Nat.add_left_cancel h₀) (Nat.add_left_cancel h₁)

theorem exists_partialAnnulus_chainCurrent {k m x y : ℕ} (hm : 0 < m)
    (hx₀ : 0 < x) (hx : x < 3 ^ k) (hy₀ : 0 < y) (hy : y < 3 ^ k)
    (start : Fin 4) (two : Bool)
    (hchunk : ∀ i : Fin 68, i.val < partialAnnulusLength two →
      IsRetained (quadrantGrid x y hx₀ hx hy₀ hy (annulusQuadrant (annulusShift start i))))
    {p : ℝ} (hp : 1 < p) :
    let len := partialAnnulusLength two
    let first : Fin len := ⟨0, zero_lt_one.trans (partialAnnulusLength_bounds two).1⟩
    let last : Fin len := ⟨len - 1, Nat.sub_lt (zero_lt_one.trans (partialAnnulusLength_bounds two).1) Nat.one_pos⟩
    let A := partialAnnulusBlock hx₀ hx hy₀ hy start two hchunk
    let q := p / (p - 1)
    let C := (2 : ℝ) ^ (q - 1) * oppositeColumnCapacity m p ^ (1 - q)
    ∃ (μ ν : Vertex m → ℝ) (J : Vertex ((k + 2) + m) × Vertex ((k + 2) + m) → ℝ),
      IsPortProbability (annulusEntry (partialAnnulusIndex start two first)).Contains μ ∧
      IsPortProbability (annulusExit (partialAnnulusIndex start two last)).Contains ν ∧
      (∀ z, vertexCharge J z = subcellWeight (A last) ν z - subcellWeight (A first) μ z) ∧
      (∑ e ∈ edges ((k + 2) + m), |J e| ^ q) ≤ (len : ℝ) * C + ((len - 1 : ℕ) : ℝ) ∧
      ∀ e, J e ≠ 0 → ∃ u v : Fin len, e.1 ∈ range (subcellVertex (m := m) (A u)) ∧
        e.2 ∈ range (subcellVertex (m := m) (A v)) := by
  let len := partialAnnulusLength two
  let l := len - 1
  have hlen : l + 1 = len := Nat.sub_add_cancel (partialAnnulusLength_bounds two).1.le
  let f : Fin (l + 1) ≃ Fin len := finCongr hlen
  let A := partialAnnulusBlock hx₀ hx hy₀ hy start two hchunk
  let a : Fin (l + 1) ↪ Vertex (k + 2) := f.toEmbedding.trans
    ⟨A, injective_partialAnnulusBlock hx₀ hx hy₀ hy start two hchunk⟩
  let r (i : Fin (l + 1)) := partialAnnulusIndex start two (f i)
  let s (i : Fin (l + 1)) := annulusEntry (r i)
  let t (i : Fin (l + 1)) := annulusExit (r i)
  have hjoin (i : Fin l) : JoinedPorts (a i.castSucc) (t i.castSucc) (a i.succ) (s i.succ) := by
    have hr : r i.succ = annulusNext (r i.castSucc) :=
      partialAnnulusIndex_succ start two (f i.castSucc) (f i.succ).isLt
    change JoinedPorts (A (f i.castSucc)) (annulusExit (r i.castSucc))
      (A (f i.succ)) (annulusEntry (r i.succ))
    have hr₀ : IsRetained (quadrantGrid x y hx₀ hx hy₀ hy (annulusQuadrant (r i.castSucc))) :=
      hchunk _ (f i.castSucc).isLt
    have hr₁ : IsRetained (quadrantGrid x y hx₀ hx hy₀ hy (annulusQuadrant (r i.succ))) :=
      hchunk _ (f i.succ).isLt
    change JoinedPorts (retainedAnnulusBlock hx₀ hx hy₀ hy (r i.castSucc) hr₀)
      (annulusExit (r i.castSucc))
      (retainedAnnulusBlock hx₀ hx hy₀ hy (r i.succ) hr₁) (annulusEntry (r i.succ))
    have hstep (u : Fin 68) (hu : u = annulusNext (r i.castSucc))
        (hret : IsRetained (quadrantGrid x y hx₀ hx hy₀ hy (annulusQuadrant u))) :
        JoinedPorts (retainedAnnulusBlock hx₀ hx hy₀ hy (r i.castSucc) hr₀)
          (annulusExit (r i.castSucc)) (retainedAnnulusBlock hx₀ hx hy₀ hy u hret) (annulusEntry u) := by
      subst u
      exact joinedPorts_retainedAnnulusBlock hx₀ hx hy₀ hy _ _ _
    exact hstep (r i.succ) hr hr₁
  obtain ⟨W, hW, hsym, hflows⟩ := exists_common_side_flows hm hp
  have hq : 1 ≤ p / (p - 1) := (le_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith)
  obtain ⟨J, hcharge, hcost, hs⟩ := exists_chainCurrent a s t
    (fun i ↦ annulusEntry_ne_exit (r i)) hjoin W hW (fun s z ↦ (hsym s z).1)
    (fun s z ↦ (hsym s z).2) hq hflows
  dsimp only
  refine ⟨W (s 0), W (t (Fin.last l)), J, hW _, hW _, hcharge, ?_, ?_⟩
  · have hl : (l + 1 : ℝ) = (len : ℝ) := by exact_mod_cast hlen
    rwa [hl] at hcost
  · intro e he
    obtain ⟨u, v, hu, hv⟩ := hs e he
    exact ⟨f u, f v, hu, hv⟩

end AttainmentCarpet
