module

public import AttainmentCarpet.FaceGraphPaths
import Mathlib.Data.Fintype.Pigeonhole

/-!
# A simple directed cycle in a finite nonzero circulation

Following outgoing edges repeats a vertex. Choose a shortest positive
closed segment to ensure that its internal vertices are distinct.
-/

public section

open Function Set

namespace AttainmentCarpet.FaceGraph

variable {E V : Type*} (D : FaceGraph E V)

/-- A closed directed walk, with no repeated vertices before closure. -/
structure SimpleCurrentCycle (J : E → ℝ) where
  length : ℕ
  length_pos : 0 < length
  vertex : ℕ → V
  close : vertex length = vertex 0
  distinct : Set.InjOn vertex (Iio length)
  step : ∀ i < length, D.Follows J (vertex i) (vertex (i + 1))

theorem exists_simpleCurrentCycle [Finite V] {J : E → ℝ}
    (hcharge : ∀ v, D.faceSum J v = 0)
    {a b : V} (hab : D.Follows J a b) : Nonempty (D.SimpleCurrentCycle J) := by
  classical
  let W := {v : V // ∃ a : V, D.Follows J a v}
  have hnext (v : W) : ∃ w : W, D.Follows J v.val w.val := by
    obtain ⟨a, ha⟩ := v.property
    obtain ⟨w, hw⟩ := D.exists_outgoing_of_incoming ha (hcharge v.val)
    exact ⟨⟨w, v.val, hw⟩, hw⟩
  choose next hnext using hnext
  let seq (i : ℕ) : V := ((next^[i]) (⟨b, a, hab⟩ : W)).val
  have hstep (i : ℕ) : D.Follows J (seq i) (seq (i + 1)) := by
    dsimp only [seq]
    rw [Function.iterate_succ_apply']
    exact hnext _
  let Closed (l : ℕ) := 0 < l ∧
    ∃ v : ℕ → V, v l = v 0 ∧ ∀ i < l, D.Follows J (v i) (v (i + 1))
  have hclosed {v : ℕ → V} {i j : ℕ} (hij : i < j) (he : v i = v j)
      (hv : ∀ k, i ≤ k → k < j → D.Follows J (v k) (v (k + 1))) :
      Closed (j - i) := by
    refine ⟨by omega, fun k ↦ v (i + k), ?_, fun k hk ↦ ?_⟩
    · change v (i + (j - i)) = v (i + 0)
      rw [Nat.add_zero, Nat.add_sub_of_le hij.le]
      exact he.symm
    · change D.Follows J (v (i + k)) (v (i + (k + 1)))
      rw [← Nat.add_assoc]
      exact hv (i + k) (by omega) (by omega)
  have hex : ∃ l, Closed l := by
    obtain ⟨i, j, hne, hval⟩ := Finite.exists_ne_map_eq_of_infinite seq
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact ⟨j - i, hclosed hij hval (fun k _ _ ↦ hstep k)⟩
    · exact ⟨i - j, hclosed hji hval.symm (fun k _ _ ↦ hstep k)⟩
  let l := Nat.find hex
  obtain ⟨hl, v, hclose, hv⟩ := Nat.find_spec hex
  have hshort {i j : ℕ} (hij : i < j) (hj : j < l) (he : v i = v j) : False := by
    have hc := hclosed hij he (fun k _ hk ↦ hv k (hk.trans hj))
    exact (Nat.not_lt_of_ge (Nat.find_min' hex hc)) (by omega : j - i < l)
  refine ⟨⟨l, hl, v, hclose, ?_, hv⟩⟩
  intro i hi j hj he
  by_contra hne
  rcases lt_or_gt_of_ne hne with hij | hji
  · exact hshort hij hj he
  · exact hshort hji hi he.symm

end AttainmentCarpet.FaceGraph
