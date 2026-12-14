module

public import AttainmentCarpet.LatticeLoopStream
public import AttainmentCarpet.CycleVoltageBound
import Mathlib.Tactic.Linarith

/-!
# A closed lattice walk meets high and low voltage paths

The walk may run through a deleted square. A path in the retained
network avoiding all its vertices preserves the auxiliary stream.
-/

public section

open Relation Set

namespace AttainmentCarpet

theorem LatticeLoop.exists_vertex_hit_of_unequal_stream {n : ℕ} (L : LatticeLoop (3 ^ n) (3 ^ n))
    {S : ℕ → ℕ → ℝ}
    (hx : ∀ i < 3 ^ n, ∀ j ≤ 3 ^ n, S (i + 1) j - S i j = -L.vertical i j)
    (hy : ∀ i ≤ 3 ^ n, ∀ j < 3 ^ n, S i (j + 1) - S i j = L.horizontal i j)
    {P : Vertex n → Prop} {a b : Vertex n} (ha : P a) (hb : P b)
    (hab : ReflTransGen (fun u v ↦ (sideGraph n).Adj u v ∧ P u ∧ P v) a b)
    {i j u v : ℕ} (hi : i ≤ 1) (hj : j ≤ 1) (hu : u ≤ 1) (hv : v ≤ 1)
    (hne : S (a.val.1.val + i) (a.val.2.val + j) ≠ S (b.val.1.val + u) (b.val.2.val + v)) :
    ∃ c : Vertex n, P c ∧ ∃ t ≤ L.length, L.vertex t = gridPosition c := by
  by_contra h
  have hoff (c : Vertex n) (hc : P c) : L.OffLoop (gridPosition c) := by
    intro t ht he
    exact h ⟨c, hc, t, ht, he⟩
  let F (c : Vertex n) := S c.val.1.val c.val.2.val
  have hcorner (c : Vertex n) (hc : P c) (k l : ℕ) (hk : k ≤ 1) (hl : l ≤ 1) :
      S (c.val.1.val + k) (c.val.2.val + l) = F c :=
    L.corner_eq_of_offLoop hx hy c.val.1.isLt c.val.2.isLt (hoff c hc) hk hl
  have hstep {a b : Vertex n} (ha : P a) (he : IsSideEdge a b) : F a = F b := by
    rcases he with ⟨hx', hy'⟩ | ⟨hy', hx'⟩
    · have h := hcorner a ha 1 0 (by decide) (by decide)
      simp only [← hx', Nat.add_zero] at h
      simpa only [F, hy'] using h.symm
    · have h := hcorner a ha 0 1 (by decide) (by decide)
      simp only [← hy', Nat.add_zero] at h
      simpa only [F, hx'] using h.symm
  have hbase : F a = F b := by
    clear hb hne
    induction hab with
    | refl => rfl
    | tail _ hstep' ih =>
      rcases hstep'.1 with hdir | hdir
      · exact ih.trans (hstep hstep'.2.1 hdir)
      · exact ih.trans (hstep hstep'.2.2 hdir).symm
  apply hne
  rw [hcorner a ha i j hi hj, hcorner b hb u v hu hv, hbase]

theorem LatticeLoop.hits_voltage_levels_of_nonzero_stream {n : ℕ} (L : LatticeLoop (3 ^ n) (3 ^ n))
    {p : ℝ} (hp : 1 < p) {h : Vertex n → ℝ}
    (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc (0 : ℝ) 1)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    {S : ℕ → ℕ → ℝ}
    (hx : ∀ i < 3 ^ n, ∀ j ≤ 3 ^ n, S (i + 1) j - S i j = -L.vertical i j)
    (hy : ∀ i ≤ 3 ^ n, ∀ j < 3 ^ n, S i (j + 1) - S i j = L.horizontal i j)
    (hleft : ∀ j ≤ 3 ^ n, S 0 j = 0) (hright : ∀ j ≤ 3 ^ n, S (3 ^ n) j = 0)
    {a b : Vertex n} (hab : h a < h b)
    (ha : S a.val.1.val a.val.2.val ≠ 0) (hb : S b.val.1.val b.val.2.val ≠ 0) :
    ∃ c d : Vertex n, h c ≤ h a ∧ h b ≤ h d ∧
      (∃ i ≤ L.length, L.vertex i = gridPosition c) ∧
      (∃ j ≤ L.length, L.vertex j = gridPosition d) := by
  let t := (h a + h b) / 2
  have hat : h a < t := by dsimp only [t]; linarith
  have htb : t < h b := by dsimp only [t]; linarith
  obtain ⟨l, hl, hal⟩ := exists_left_sublevel_path hp hh hmin hat (htb.trans_le (hrange b).2)
  obtain ⟨r, hr, hbr⟩ := exists_right_superlevel_path hp hh hmin ((hrange a).1.trans_lt hat) htb
  have hL : S (l.val.1.val + 0) (l.val.2.val + 0) = 0 := by
    rw [Nat.add_zero, Nat.add_zero, hl]
    exact hleft _ l.val.2.isLt.le
  have hR : S (r.val.1.val + 1) (r.val.2.val + 0) = 0 := by
    rw [Nat.add_zero, hr]
    exact hright _ r.val.2.isLt.le
  obtain ⟨hl', hal'⟩ := restrict_side_path_to_predicate (P := fun x ↦ h x ≤ h a) le_rfl hal
  obtain ⟨hr', hbr'⟩ := restrict_side_path_to_predicate (P := fun x ↦ h b ≤ h x) le_rfl hbr
  obtain ⟨c, hc, hcv⟩ := L.exists_vertex_hit_of_unequal_stream hx hy
    (P := fun x ↦ h x ≤ h a) (a := a) (b := l)
    le_rfl hl' hal' (i := 0) (j := 0) (u := 0) (v := 0)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hL, Nat.add_zero, Nat.add_zero]; exact ha)
  obtain ⟨d, hd, hdv⟩ := L.exists_vertex_hit_of_unequal_stream hx hy
    (P := fun x ↦ h b ≤ h x) (a := b) (b := r)
    le_rfl hr' hbr' (i := 0) (j := 0) (u := 1) (v := 0)
    (by decide) (by decide) (by decide) (by decide)
    (by rw [hR, Nat.add_zero, Nat.add_zero]; exact hb)
  exact ⟨c, d, hc, hd, hcv, hdv⟩

end AttainmentCarpet
