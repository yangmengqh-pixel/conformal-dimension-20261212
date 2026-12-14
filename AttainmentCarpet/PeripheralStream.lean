module

public import AttainmentCarpet.HoleBoundarySamples
public import AttainmentCarpet.SubcellFaces
public import AttainmentCarpet.IncidentConvergence

/-!
# Peripheral stream values in the network limit

At each refinement both chosen samples have corners in the same model
face. The subcell map takes that face to a single original face.
-/

public section

open Filter Set

namespace AttainmentCarpet

theorem MissingBlock.limit_stream_eq_on_perimeter {n : ℕ} (B : MissingBlock n) (hB : B.Valid)
    {K : Set Carpet} (Φ : K → ℝ × ℝ) (k m : ℕ → ℕ)
    (A : ∀ l, Vertex (k l)) (g : ∀ l, Vertex (m l) → ℝ)
    (S : ℕ → ℕ → ℕ → ℝ) (c t : ℕ → ℝ) (p : ℝ)
    (hS : ∀ l, ∃ J : Vertex (k l+m l) × Vertex (k l+m l) → ℝ, IsGridStream J (S l))
    (hm : Tendsto m atTop atTop)
    (hconv : ∀ ε > (0 : ℝ), ∀ᶠ l in atTop, ∀ (x : K) (u : Vertex (m l)),
      x.val ∈ gridCellInCarpet u → ∀ {i a : ℕ}, i ≤ 1 → a ≤ 1 →
        dist (Φ x) (incidentValue (g l) (fun u v ↦
          (S l (3 ^ (m l) * gridIndex (A l) 0 + u)
            (3 ^ (m l) * gridIndex (A l) 1 + v) - c l) / t l ^ (p - 1)) u i a) < ε)
    {x y : K} (hx : x.val ∈ B.perimeter) (hy : y.val ∈ B.perimeter) :
    (Φ x).2 = (Φ y).2 := by
  by_contra hne
  let ε := |(Φ x).2 - (Φ y).2| / 2
  have he : 0 < ε := half_pos (abs_pos.mpr (sub_ne_zero.mpr hne))
  have hlarge : ∀ᶠ l in atTop, n ≤ m l := hm.eventually (eventually_ge_atTop n)
  obtain ⟨l,hl,hconv⟩ := (hlarge.and (hconv ε he)).exists
  let D := B.refineTo hl
  have hD := B.refineTo_valid hB hl
  have hDP := B.refineTo_perimeter hl
  obtain ⟨u,_,hu,i,j,hi,hj,huz⟩ := D.exists_ring_cell_and_corner_of_perimeter hD (hDP.symm ▸ hx)
  obtain ⟨v,_,hv,i',j',hi',hj',hvz⟩ := D.exists_ring_cell_and_corner_of_perimeter hD (hDP.symm ▸ hy)
  obtain ⟨J,hJ⟩ := hS l
  have hface := congrArg (hJ.faceValues ∘ subcellFace (A l)) (gridFace_eq_of_common_block hD huz hvz)
  change S l (3^(m l)*gridIndex (A l) 0 + (gridIndex u 0+i))
      (3^(m l)*gridIndex (A l) 1 + (gridIndex u 1+j)) =
    S l (3^(m l)*gridIndex (A l) 0 + (gridIndex v 0+i'))
      (3^(m l)*gridIndex (A l) 1 + (gridIndex v 1+j')) at hface
  have hxε := hconv x u hu hi hj
  have hyε := hconv y v hv hi' hj'
  rw [Prod.dist_eq, max_lt_iff] at hxε hyε
  have hxe := hxε.2
  have hye := hyε.2
  simp only [incidentValue,Real.dist_eq] at hxe hye
  rw [hface] at hxe
  let r := (S l (3^(m l)*gridIndex (A l) 0 + (gridIndex v 0+i'))
      (3^(m l)*gridIndex (A l) 1 + (gridIndex v 1+j')) - c l) / t l ^ (p-1)
  change |(Φ x).2 - r| < ε at hxe
  change |(Φ y).2 - r| < ε at hye
  exact (lt_irrefl (2*ε))
    (calc
      2*ε = |(Φ x).2 - (Φ y).2| := by dsimp only [ε]; ring
      _ = |((Φ x).2 - r) - ((Φ y).2 - r)| := by rw [sub_sub_sub_cancel_right]
      _ ≤ |(Φ x).2 - r| + |(Φ y).2 - r| := abs_sub _ _
      _ < 2*ε := by linarith only [hxe,hye])

end AttainmentCarpet
