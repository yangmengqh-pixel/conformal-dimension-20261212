module

public import AttainmentCarpet.AnnulusOffsets

/-!
# A closed enclosing flow when all four quadrants are retained

The fixed ring of blocks is embedded by prepending the address of the
appropriate quadrant. Its bottom seam contributes the unit flux at a
central ray and the top seam is above the ray endpoint.
-/

public section

open Function Set
open scoped BigOperators

namespace AttainmentCarpet

/-- Place one block of the fixed ring in its retained quadrant. -/
@[expose] def annulusBlock {k : ℕ} (Q : Fin 2 × Fin 2 → Vertex k) (i : Fin 68) : Vertex (k + 2) :=
  subcellVertex (Q (annulusQuadrant i)) ⟨annulusDigit i, annulusDigit_retained i⟩

theorem annulusBlock_index_zero {k x : ℕ} (Q : Fin 2 × Fin 2 → Vertex k)
    (hQ : ∀ q, gridIndex (Q q) 0 = x + q.1.val) (i : Fin 68) :
    gridIndex (annulusBlock Q i) 0 = 9 * x + (annulusOffset i).1 := by
  rw [annulusBlock, gridIndex_subcellVertex, hQ]
  change 9 * (x + (annulusOffset i).1 / 9) + (annulusOffset i).1 % 9 = _
  omega

theorem annulusBlock_index_one {k y : ℕ} (Q : Fin 2 × Fin 2 → Vertex k)
    (hQ : ∀ q, gridIndex (Q q) 1 = y + q.2.val) (i : Fin 68) :
    gridIndex (annulusBlock Q i) 1 = 9 * y + (annulusOffset i).2 := by
  rw [annulusBlock, gridIndex_subcellVertex, hQ]
  change 9 * (y + (annulusOffset i).2 / 9) + (annulusOffset i).2 % 9 = _
  omega

theorem injective_annulusBlock {k x y : ℕ} (Q : Fin 2 × Fin 2 → Vertex k)
    (hx : ∀ q, gridIndex (Q q) 0 = x + q.1.val)
    (hy : ∀ q, gridIndex (Q q) 1 = y + q.2.val) : Injective (annulusBlock Q) := by
  intro i j h
  apply annulusOffset_injective
  apply Prod.ext
  · have h' := congrArg (fun a ↦ gridIndex a 0) h
    rw [annulusBlock_index_zero Q hx, annulusBlock_index_zero Q hx] at h'
    exact Nat.add_left_cancel h'
  · have h' := congrArg (fun a ↦ gridIndex a 1) h
    rw [annulusBlock_index_one Q hy, annulusBlock_index_one Q hy] at h'
    exact Nat.add_left_cancel h'

theorem joinedPorts_annulusBlock {k x y : ℕ} (Q : Fin 2 × Fin 2 → Vertex k)
    (hx : ∀ q, gridIndex (Q q) 0 = x + q.1.val)
    (hy : ∀ q, gridIndex (Q q) 1 = y + q.2.val) (i : Fin 68) :
    JoinedPorts (annulusBlock Q i) (annulusExit i)
      (annulusBlock Q (annulusNext i)) (annulusEntry (annulusNext i)) := by
  let a := annulusBlock Q i
  let b := annulusBlock Q (annulusNext i)
  have ha₁ : a.val.1.val = 9 * x + (annulusOffset i).1 := annulusBlock_index_zero Q hx i
  have ha₂ : a.val.2.val = 9 * y + (annulusOffset i).2 := annulusBlock_index_one Q hy i
  have hb₁ : b.val.1.val = 9 * x + (annulusOffset (annulusNext i)).1 :=
    annulusBlock_index_zero Q hx (annulusNext i)
  have hb₂ : b.val.2.val = 9 * y + (annulusOffset (annulusNext i)).2 :=
    annulusBlock_index_one Q hy (annulusNext i)
  change JoinedPorts a (annulusExit i) b (annulusEntry (annulusNext i))
  rcases annulus_port_step i with ⟨hs, ht, h₁, h₂⟩ | ⟨hs, ht, h₁, h₂⟩ |
    ⟨hs, ht, h₁, h₂⟩ | ⟨hs, ht, h₁, h₂⟩
  · exact hs ▸ ht ▸ JoinedPorts.east (by omega) (Fin.ext (by omega))
  · exact hs ▸ ht ▸ JoinedPorts.north (by omega) (Fin.ext (by omega))
  · exact hs ▸ ht ▸ JoinedPorts.west (by omega) (Fin.ext (by omega))
  · exact hs ▸ ht ▸ JoinedPorts.south (by omega) (Fin.ext (by omega))

theorem exists_closedAnnulusGrid_current {k m x y : ℕ} (hm : 0 < m)
    (Q : Fin 2 × Fin 2 → Vertex k)
    (hx : ∀ q, gridIndex (Q q) 0 = x + q.1.val)
    (hy : ∀ q, gridIndex (Q q) 1 = y + q.2.val)
    {j : ℕ} (hj₀ : 3 ^ m * (9 * y + 1) ≤ j) (hj₁ : j ≤ 3 ^ m * (9 * y + 17))
    {p : ℝ} (hp : 1 < p) :
    let q := p / (p - 1)
    let C := (2 : ℝ) ^ (q - 1) * oppositeColumnCapacity m p ^ (1 - q)
    ∃ J : Vertex ((k + 2) + m) × Vertex ((k + 2) + m) → ℝ,
      (∀ z, vertexCharge J z = 0) ∧ (∑ e ∈ edges ((k + 2) + m), |J e| ^ q) ≤ 68 * (C + 1) ∧
      lowerRayFlux J (3 ^ m * (9 * x + 9)) j = 1 ∧
      ∀ e, J e ≠ 0 → ∃ u v : Fin 68, e.1 ∈ range (subcellVertex (m := m) (annulusBlock Q u)) ∧
        e.2 ∈ range (subcellVertex (m := m) (annulusBlock Q v)) := by
  dsimp only
  let a : Fin 68 ↪ Vertex (k + 2) := ⟨annulusBlock Q, injective_annulusBlock Q hx hy⟩
  let hit : Fin 68 := 8
  have hx' (u : Fin 68) : gridIndex (a u) 0 = 9 * x + (annulusOffset u).1 := annulusBlock_index_zero Q hx u
  have hy' (u : Fin 68) : gridIndex (a u) 1 = 9 * y + (annulusOffset u).2 := annulusBlock_index_one Q hy u
  have hstart : gridIndex (a (annulusNext hit)) 0 = gridIndex (a hit) 0 + 1 := by
    rw [hx', hx']
    change 9 * x + 9 = 9 * x + 8 + 1
    omega
  have hcol : gridIndex (a (annulusNext hit)) 0 = 9 * x + 9 := hx' (annulusNext hit)
  have hrow : 3 ^ m * (gridIndex (a hit) 1 + 1) ≤ j := by
    rw [hy']
    exact hj₀
  have havoid (u : Fin 68) (hu : u ≠ hit) :
      ¬ CoarseRayCrossing m (a u) (a (annulusNext u)) (9 * x + 9) j ∧
        ¬ CoarseRayCrossing m (a (annulusNext u)) (a u) (9 * x + 9) j := by
    constructor
    · rintro ⟨h₁, h₂, _, h₃⟩
      rw [hx'] at h₁ h₂
      have h := (annulus_other_crossing_at_top u hu (Or.inl ⟨by omega, by omega⟩)).1
      rw [hy', h] at h₃
      exact h₃.not_ge hj₁
    · rintro ⟨h₁, h₂, _, h₃⟩
      rw [hx'] at h₁ h₂
      have h := (annulus_other_crossing_at_top u hu (Or.inr ⟨by omega, by omega⟩)).2
      rw [hy', h] at h₃
      exact h₃.not_ge hj₁
  obtain ⟨W, hW, hsym, hflows⟩ := exists_common_side_flows hm hp
  have hq : 1 ≤ p / (p - 1) := (le_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith)
  obtain ⟨J, hcharge, hcost, hflux, hsupport⟩ :=
    exists_cycleCurrent_with_unit_ray_flux a annulusNext annulusNext_ne annulusNext_twice_ne
      annulusEntry annulusExit annulusEntry_ne_exit (joinedPorts_annulusBlock Q hx hy)
      W hW (fun s z ↦ (hsym s z).1) (fun s z ↦ (hsym s z).2) hq hflows
      hit hstart hcol hrow havoid
  refine ⟨J, hcharge, ?_, hflux, hsupport⟩
  simpa only [Fintype.card_fin, Nat.cast_ofNat] using hcost

end AttainmentCarpet
