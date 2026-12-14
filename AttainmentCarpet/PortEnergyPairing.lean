module

public import AttainmentCarpet.BlockRouting
public import AttainmentCarpet.EnergyPairing

/-!
# A port-average difference is bounded by the local voltage energy

The current pairs with the voltage increments through its terminal
charges. Only edges on which the current can be nonzero enter the
voltage energy in Hölder's inequality.
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet

theorem sum_subcellWeight_mul {k m : ℕ} (a : Vertex k) (w : Vertex m → ℝ) (g : Vertex (k+m) → ℝ) :
    (∑ v, subcellWeight a w v*g v) = ∑ u, w u*g (subcellVertex a u) := by
  classical
  unfold subcellWeight
  simp_rw [Finset.sum_mul,ite_mul,zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem abs_port_pairing_le {k m : ℕ} (a b : Vertex k) (u v : Vertex m → ℝ)
    {p : ℝ} (hp : 1 < p) (g : Vertex (k+m) → ℝ) (J : Vertex (k+m) × Vertex (k+m) → ℝ)
    (hcharge : ∀ z, vertexCharge J z = subcellWeight b v z-subcellWeight a u z)
    (P : Finset (Vertex (k+m) × Vertex (k+m))) (hP : P ⊆ edges (k+m))
    (hJ : ∀ e ∈ edges (k+m), e ∉ P → J e = 0) :
    let q := p/(p-1)
    |(∑ z, v z*g (subcellVertex b z))-(∑ z, u z*g (subcellVertex a z))| ≤
      (∑ e ∈ P, |g e.2-g e.1|^p)^(1/p) * (∑ e ∈ edges (k+m), |J e|^q)^(1/q) := by
  let D : FaceGraph (Vertex (k+m) × Vertex (k+m)) (Vertex (k+m)) :=
    ⟨edges (k+m),Prod.snd,Prod.fst⟩
  let q := p/(p-1)
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have he : (∑ e ∈ edges (k+m), J e*(g e.2-g e.1)) =
      (∑ z, v z*g (subcellVertex b z))-(∑ z, u z*g (subcellVertex a z)) := by
    change (∑ e ∈ D.edges, J e*D.increment g e) = _
    rw [D.sum_increment_mul_eq_sum_faceSum]
    change (∑ z, vertexCharge J z*g z) = _
    simp_rw [hcharge,sub_mul,Finset.sum_sub_distrib,sum_subcellWeight_mul]
  rw [← he,← Finset.sum_subset hP (fun e he hnot ↦ by rw [hJ e he hnot,zero_mul])]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ = ∑ e ∈ P, |g e.2-g e.1| * |J e| := by
      apply Finset.sum_congr rfl
      intro e _
      rw [abs_mul,mul_comm]
    _ ≤ (∑ e ∈ P, |g e.2-g e.1|^p)^(1/p)*(∑ e ∈ P, |J e|^q)^(1/q) :=
      Real.inner_le_Lp_mul_Lq_of_nonneg (s := P) hpq (fun _ _ ↦ abs_nonneg _) (fun _ _ ↦ abs_nonneg _)
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
        Real.rpow_nonneg (abs_nonneg _) _) _)
      exact Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        (Finset.sum_le_sum_of_subset_of_nonneg hP (fun _ _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
        (div_nonneg zero_le_one hpq.symm.pos.le)

end AttainmentCarpet
