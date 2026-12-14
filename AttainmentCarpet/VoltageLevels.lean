module

public import AttainmentCarpet.CarpetCurrent
public import AttainmentCarpet.SideGraphConnectivity
import Mathlib.Tactic.Linarith

/-!
# Voltage paths to the electrodes

A strict sublevel below 1 reaches the left column. A strict superlevel above
0 reaches the right column. These are the escape statements used in the proof
of Lemma 2.1 to control the signs around a face.
-/

public section

open SimpleGraph
open scoped BigOperators

namespace AttainmentCarpet

private theorem adj_primalFaceGraph {n : ℕ} (a b : Vertex n) :
    (FaceGraph.mk (edges n) Prod.snd Prod.fst).Adj a b ↔ (sideGraph n).Adj a b := by
  constructor
  · rintro ⟨e, he, h⟩
    rcases e with ⟨u, v⟩
    have hside := (Finset.mem_filter.mp he).2
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inr hside
    · exact Or.inl hside
  · intro h
    have h' : IsSideEdge a b ∨ IsSideEdge b a := h
    rcases h' with hab | hba
    · exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab⟩, Or.inr ⟨rfl, rfl⟩⟩
    · exact ⟨(b, a), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hba⟩, Or.inl ⟨rfl, rfl⟩⟩

private theorem exists_voltage_extreme_path {n : ℕ} (p : ℝ) (g : Vertex n → ℝ)
    (hgreen : ∀ ξ : Vertex n → ℝ,
      (∀ a, a.val.1.val = 0 → ξ a = 0) →
      (∀ a, a.val.1.val + 1 = 3 ^ n → ξ a = 0) →
      (∑ e ∈ edges n, signedPower p (g e.2 - g e.1) * (ξ e.2 - ξ e.1)) = 0)
    (a : Vertex n) :
    ∃ b : Vertex n, (b.val.1.val = 0 ∨ b.val.1.val + 1 = 3 ^ n) ∧ g b ≤ g a ∧
      Relation.ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ g v ≤ g a) a b := by
  let D : FaceGraph (Vertex n × Vertex n) (Vertex n) := ⟨edges n, Prod.snd, Prod.fst⟩
  let B : Set (Vertex n) := {v | v.val.1.val = 0 ∨ v.val.1.val + 1 = 3 ^ n}
  have hB : B.Nonempty := ⟨cornerVertex n, Or.inl rfl⟩
  have hconn (u v : Vertex n) : Relation.ReflTransGen D.Adj u v := by
    have h := (reachable_iff_reflTransGen u v).mp (sideGraph_connected n u v)
    exact Relation.ReflTransGen.mono (fun x y ↦ (adj_primalFaceGraph x y).mpr) u v h
  let A (e : Vertex n × Vertex n) := |D.increment g e| ^ (p - 2)
  have hpos (e : Vertex n × Vertex n) (_ : e ∈ D.edges)
      (hne : g (D.left e) ≠ g (D.right e)) : 0 < A e :=
    Real.rpow_pos_of_pos (abs_pos.mpr (sub_ne_zero.mpr hne)) _
  obtain ⟨b, hb, hw⟩ := D.exists_sublevelReachable_boundary B hB g A hconn hpos
    (fun ξ hξ ↦ hgreen ξ (fun a ha ↦ hξ a (Or.inl ha)) (fun a ha ↦ hξ a (Or.inr ha))) a
  have hpath : Relation.ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ g v ≤ g a) a b :=
    Relation.ReflTransGen.mono
      (fun u v step ↦ ⟨(adj_primalFaceGraph u v).mp step.1, step.2⟩) a b hw
  have hlast : g b ≤ g a := by
    cases hw with
    | refl => exact le_rfl
    | tail _ hstep => exact hstep.2
  exact ⟨b, hb, hlast, hpath⟩

/-- Every vertex with voltage below `t < 1` reaches the left column
through vertices whose voltages are at most the initial one. -/
theorem exists_left_sublevel_path {n : ℕ} {p : ℝ} (hp : 1 < p) {h : Vertex n → ℝ}
    (hh : HasElectrodeValues h)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    {a : Vertex n} {t : ℝ} (ha : h a < t) (ht : t < 1) :
    ∃ b : Vertex n, b.val.1.val = 0 ∧
      Relation.ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ h v ≤ h a) a b := by
  obtain ⟨b, hb, hlast, hw⟩ :=
    exists_voltage_extreme_path p h (fun _ ↦ first_variation_eq_zero hp hh hmin) a
  refine ⟨b, ?_, hw⟩
  exact hb.elim id fun hr ↦ False.elim ((hlast.trans_lt (ha.trans ht)).ne (hh.2 b hr))

/-- Every vertex with voltage above `t > 0` reaches the right column
through vertices whose voltages are at least the initial one. -/
theorem exists_right_superlevel_path {n : ℕ} {p : ℝ} (hp : 1 < p) {h : Vertex n → ℝ}
    (hh : HasElectrodeValues h)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    {a : Vertex n} {t : ℝ} (ht : 0 < t) (ha : t < h a) :
    ∃ b : Vertex n, b.val.1.val + 1 = 3 ^ n ∧
      Relation.ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ h a ≤ h v) a b := by
  have hgreen (ξ : Vertex n → ℝ)
      (h₀ : ∀ a, a.val.1.val = 0 → ξ a = 0) (h₁ : ∀ a, a.val.1.val + 1 = 3 ^ n → ξ a = 0) :
      (∑ e ∈ edges n, signedPower p (-h e.2 - -h e.1) * (ξ e.2 - ξ e.1)) = 0 := by
    have hneg (e : Vertex n × Vertex n) : -h e.2 - -h e.1 = -(h e.2 - h e.1) := by
      linarith
    simp only [hneg, signedPower_neg, neg_mul, Finset.sum_neg_distrib,
      first_variation_eq_zero hp hh hmin h₀ h₁, neg_zero]
  obtain ⟨b, hb, hlast, hw⟩ := exists_voltage_extreme_path p (fun v ↦ -h v) hgreen a
  refine ⟨b, ?_, Relation.ReflTransGen.mono (fun _ _ hs ↦ ⟨hs.1, neg_le_neg_iff.mp hs.2⟩) a b hw⟩
  rcases hb with hl | hr
  · have hb0 := hh.1 b hl
    linarith only [ht, ha, hlast, hb0]
  · exact hr

end AttainmentCarpet
