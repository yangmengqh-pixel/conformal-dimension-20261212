module

public import AttainmentCarpet.PartialAnnulusOffsets
public import AttainmentCarpet.LatticeLoopStream
public import AttainmentCarpet.CurrentPaths
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

/-!
# Lattice paths in a rectangle

All geometric vertices are integer cell indices. Paths through an absent
part of the carpet use the same lattice as the retained graph.
-/

public section

open Relation SimpleGraph

namespace AttainmentCarpet

theorem OffsetNeighbors.symm {a b : ℕ × ℕ} (h : OffsetNeighbors a b) :
    OffsetNeighbors b a := by
  rcases h with h | h | h | h
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr h))
  · exact Or.inl h
  · exact Or.inr (Or.inl h)

@[expose] def latticeGraph : SimpleGraph (ℕ × ℕ) where
  Adj := OffsetNeighbors
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun a h ↦ by
    rcases h with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> omega⟩

private theorem adjacentLine {P : ℕ → Prop} {f : ℕ → ℕ × ℕ}
    (hstep : ∀ i, OffsetNeighbors (f i) (f (i + 1)))
    {a b : ℕ} (hP : ∀ i, min a b ≤ i → i ≤ max a b → P i) :
    ReflTransGen (fun u v ↦ OffsetNeighbors u v ∧
      (∃ i, P i ∧ f i = u) ∧ (∃ j, P j ∧ f j = v)) (f a) (f b) := by
  let R (u v : ℕ × ℕ) := OffsetNeighbors u v ∧
    (∃ i, P i ∧ f i = u) ∧ (∃ j, P j ∧ f j = v)
  have hlo {u v : ℕ} (huv : u ≤ v) (hu : min a b ≤ u) (hv : v ≤ max a b) :
      ReflTransGen R (f u) (f v) := by
    induction v, huv using Nat.le_induction with
    | base => exact ReflTransGen.refl
    | succ k huk ih =>
      have hk : k ≤ max a b := by omega
      exact (ih hk).tail ⟨hstep k, ⟨k, hP k (hu.trans huk) hk, rfl⟩,
        ⟨k + 1, hP (k + 1) (by omega) hv, rfl⟩⟩
  rcases le_total a b with hab | hba
  · exact hlo hab (min_le_left _ _) (le_max_right _ _)
  · have h := (hlo hba (min_le_right _ _) (le_max_left _ _)).swap
    exact ReflTransGen.mono (fun _ _ h' ↦ ⟨h'.1.symm, h'.2.2, h'.2.1⟩) _ _ h

theorem rectangle_latticeConnected {x₀ x₁ y₀ y₁ : ℕ} {a b : ℕ × ℕ}
    (ha : x₀ ≤ a.1 ∧ a.1 ≤ x₁ ∧ y₀ ≤ a.2 ∧ a.2 ≤ y₁)
    (hb : x₀ ≤ b.1 ∧ b.1 ≤ x₁ ∧ y₀ ≤ b.2 ∧ b.2 ≤ y₁) :
    let P (z : ℕ × ℕ) := x₀ ≤ z.1 ∧ z.1 ≤ x₁ ∧ y₀ ≤ z.2 ∧ z.2 ≤ y₁
    ReflTransGen (fun u v ↦ OffsetNeighbors u v ∧ P u ∧ P v) a b := by
  let P (z : ℕ × ℕ) := x₀ ≤ z.1 ∧ z.1 ≤ x₁ ∧ y₀ ≤ z.2 ∧ z.2 ≤ y₁
  have hx := adjacentLine (P := fun i ↦ x₀ ≤ i ∧ i ≤ x₁)
    (f := fun i ↦ (i, a.2)) (fun _ ↦ Or.inl ⟨rfl, rfl⟩) (a := a.1) (b := b.1)
    (fun _ hlo hhi ↦ ⟨(le_min ha.1 hb.1).trans hlo, hhi.trans (max_le ha.2.1 hb.2.1)⟩)
  have hy := adjacentLine (P := fun j ↦ y₀ ≤ j ∧ j ≤ y₁)
    (f := fun j ↦ (b.1, j)) (fun _ ↦ Or.inr (Or.inl ⟨rfl, rfl⟩)) (a := a.2) (b := b.2)
    (fun _ hlo hhi ↦ ⟨(le_min ha.2.2.1 hb.2.2.1).trans hlo,
      hhi.trans (max_le ha.2.2.2 hb.2.2.2)⟩)
  have hx' : ReflTransGen (fun u v ↦ OffsetNeighbors u v ∧ P u ∧ P v) a (b.1, a.2) := by
    refine ReflTransGen.mono ?_ _ _ hx
    rintro _ _ ⟨h, ⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩
    exact ⟨h, ⟨hi.1, hi.2, ha.2.2⟩, ⟨hj.1, hj.2, ha.2.2⟩⟩
  have hy' : ReflTransGen (fun u v ↦ OffsetNeighbors u v ∧ P u ∧ P v) (b.1, a.2) b := by
    refine ReflTransGen.mono ?_ _ _ hy
    rintro _ _ ⟨h, ⟨i, hi, rfl⟩, ⟨j, hj, rfl⟩⟩
    exact ⟨h, ⟨hb.1, hb.2.1, hi⟩, ⟨hb.1, hb.2.1, hj⟩⟩
  exact hx'.trans hy'

theorem exists_indexed_lattice_path {R : (ℕ × ℕ) → (ℕ × ℕ) → Prop}
    (hR : ∀ u v, R u v → OffsetNeighbors u v) {a b : ℕ × ℕ}
    (hab : ReflTransGen R a b) :
    ∃ (l : ℕ) (f : ℕ → ℕ × ℕ), f 0 = a ∧ f l = b ∧ ∀ i < l, R (f i) (f (i + 1)) := by
  obtain ⟨w, hw⟩ := exists_walk_following_relation (G := latticeGraph) hR hab
  refine ⟨w.length, w.getVert, w.getVert_zero, w.getVert_length, fun i hi ↦ ?_⟩
  have hidx : i < w.darts.length := by simpa only [Walk.length_darts] using hi
  have he := hw w.darts[i] (List.getElem_mem hidx)
  rwa [Walk.darts_getElem_eq_getVert] at he

theorem exists_latticeLoop_of_indexed_path {width height l : ℕ} (f : ℕ → ℕ × ℕ)
    (hclose : f l = f 0)
    (hbounded : ∀ i ≤ l, (f i).1 < width ∧ (f i).2 < height)
    (hstep : ∀ i < l, OffsetNeighbors (f i) (f (i + 1))) :
    ∃ L : LatticeLoop width height, L.length = l ∧ L.vertex = f := by
  have hd (i : Fin l) := LatticeDart.exists_of_neighbors (hstep i i.isLt)
  choose d htail hhead using hd
  exact ⟨⟨l, f, hclose, hbounded, d, htail, hhead⟩, rfl, rfl⟩

end AttainmentCarpet
