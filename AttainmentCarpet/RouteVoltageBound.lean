module

public import AttainmentCarpet.PortEnergyPairing

/-!
# Uniform voltage differences along a coarse side route

Port probabilities are shared across seams. A fixed side route bounds
the difference of the two terminal averages in terms of the fine
energy on its coarse cells.
-/

public section

open Set Relation
open scoped BigOperators

namespace AttainmentCarpet

private theorem joinedPorts_of_adj {k : ℕ} {a b : Vertex k} (h : (sideGraph k).Adj a b) :
    ∃ s t, JoinedPorts a s b t := by
  rcases h with (⟨hx,hy⟩ | ⟨hy,hx⟩) | (⟨hx,hy⟩ | ⟨hy,hx⟩)
  · exact ⟨_,_,JoinedPorts.east hx hy⟩
  · exact ⟨_,_,JoinedPorts.north hy hx⟩
  · exact ⟨_,_,JoinedPorts.west hx hy⟩
  · exact ⟨_,_,JoinedPorts.south hy hx⟩

theorem exists_route_voltage_bound {k : ℕ} (K : Set (Vertex k)) {a b : Vertex k}
    (hpath : ReflTransGen (fun u v ↦ u ∈ K ∧ v ∈ K ∧ (sideGraph k).Adj u v) a b)
    {p κ : ℝ} (hp : 1 < p) (hκ : 0 < κ)
    (hcap : ∀ m > 0, κ ≤ oppositeColumnCapacity m p) :
    ∃ B ≥ (0:ℝ), ∀ (m : ℕ), 0 < m →
      ∃ (w : Vertex m → ℝ), IsPortProbability SquareSide.bottom.Contains w ∧
        ∀ (g : Vertex (k+m) → ℝ) (P : Finset (Vertex (k+m) × Vertex (k+m))),
          P ⊆ edges (k+m) →
          (∀ e ∈ edges (k+m), ∀ c ∈ K,
            e.1 ∈ range (subcellVertex (m := m) c) → e ∈ P) →
          |(∑ z, w z*g (subcellVertex b z))-(∑ z, w z*g (subcellVertex a z))| ≤
            B*(∑ e ∈ P, |g e.2-g e.1|^p)^(1/p) := by
  let q := p/(p-1)
  have hq : 1 ≤ q := (le_div_iff₀ (sub_pos.mpr hp)).mpr (by linarith only [hp])
  have hq₀ := zero_lt_one.trans_le hq
  let C := (2:ℝ)^(q-1)*κ^(1-q)
  let D := 2*C^(1/q)+1
  have hC : 0 ≤ C := mul_nonneg (Real.rpow_nonneg zero_le_two _) (Real.rpow_nonneg hκ.le _)
  have hD : 0 ≤ D := add_nonneg (mul_nonneg zero_le_two (Real.rpow_nonneg hC _)) zero_le_one
  have hcount {b : Vertex k} (hpath : ReflTransGen (fun u v ↦ u ∈ K ∧ v ∈ K ∧ (sideGraph k).Adj u v) a b) :
      ∃ n : ℕ, ∀ (m : ℕ) {W : SquareSide → Vertex m → ℝ},
        (∀ s, IsPortProbability s.Contains (W s)) →
        (∀ s z, W s.mirror (horizontalMirror z) = W s z) →
        (∀ s z, W s.diagonal (diagonalReflection z) = W s z) →
        (∀ s t, s ≠ t → HasSideFlow W q C s t) →
        ∀ (g : Vertex (k+m) → ℝ) (P : Finset (Vertex (k+m) × Vertex (k+m))),
          P ⊆ edges (k+m) →
          (∀ e ∈ edges (k+m), ∀ c ∈ K, e.1 ∈ range (subcellVertex (m := m) c) → e ∈ P) →
          |(∑ z, W .bottom z*g (subcellVertex b z))-(∑ z, W .bottom z*g (subcellVertex a z))| ≤
            (n:ℝ)*D*(∑ e ∈ P, |g e.2-g e.1|^p)^(1/p) := by
    induction hpath with
    | refl =>
      refine ⟨0,fun _ _ _ _ _ _ _ _ _ _ ↦ ?_⟩
      simp
    | @tail u v _ huv ih =>
      obtain ⟨n,hn⟩ := ih
      refine ⟨n+1,fun m W hW hM hR hflow g P hP hsupport ↦ ?_⟩
      let E := (∑ e ∈ P, |g e.2-g e.1|^p)^(1/p)
      have hE : 0 ≤ E := Real.rpow_nonneg
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _
      let avg (z : Vertex k) (s : SquareSide) := ∑ x, W s x*g (subcellVertex z x)
      have hpair {u v : Vertex k} (hu : u ∈ K) (hv : v ∈ K) (s t : SquareSide) (A : ℝ)
          (J : Vertex (k+m) × Vertex (k+m) → ℝ)
          (hJ : ∀ z, vertexCharge J z = subcellWeight v (W t) z-subcellWeight u (W s) z)
          (hcost : (∑ e ∈ edges (k+m), |J e|^q) ≤ A) (hs : SupportedBetween u v J) :
          |avg v t-avg u s| ≤ E*A^(1/q) := by
        have hJs (e : Vertex (k+m) × Vertex (k+m)) (he : e ∈ edges (k+m)) (hnot : e ∉ P) : J e = 0 := by
          by_contra hn
          exact hnot ((hs e hn).elim (fun h ↦ hsupport e he u hu h.1) (fun h ↦ hsupport e he v hv h.1))
        exact (abs_port_pairing_le u v (W s) (W t) hp g J hJ P hP hJs).trans
          (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hcost
            (div_nonneg zero_le_one hq₀.le)) hE)
      have hmove (z : Vertex k) (hz : z ∈ K) (s t : SquareSide) :
          |avg z t-avg z s| ≤ E*C^(1/q) := by
        by_cases he : s = t
        · subst t
          rw [sub_self,abs_zero]
          exact mul_nonneg hE (Real.rpow_nonneg hC _)
        obtain ⟨J,hJ,hcost,hJsu⟩ := (hflow s t he).exists_subcellCurrent z hq₀
        exact hpair hz hz s t C J hJ hcost hJsu
      obtain ⟨s,t,hst⟩ := joinedPorts_of_adj huv.2.2
      obtain ⟨J,hJ,hcost,hs⟩ := hst.exists_current W hW hM hR hq
      have hs' := hpair huv.1 huv.2.1 s t 1 J hJ hcost hs
      rw [Real.one_rpow,mul_one] at hs'
      have hstep : |avg v .bottom-avg u .bottom| ≤ D*E := by
        rw [show avg v .bottom-avg u .bottom =
          (avg v .bottom-avg v t)+(avg v t-avg u s)+(avg u s-avg u .bottom) by ring]
        calc
          _ ≤ |avg v .bottom-avg v t|+|avg v t-avg u s|+|avg u s-avg u .bottom| :=
            (abs_add_le _ _).trans (add_le_add_left (abs_add_le _ _) _)
          _ ≤ _ := by
            dsimp only [D]
            linarith only [hmove v huv.2.1 t .bottom,hs',hmove u huv.1 .bottom s,
              show (2*C^(1/q)+1)*E = E*C^(1/q)+E+E*C^(1/q) by ring]
      have hav := hn m hW hM hR hflow g P hP hsupport
      change |avg u .bottom-avg a .bottom| ≤ (n:ℝ)*D*E at hav
      change |avg v .bottom-avg a .bottom| ≤ ((n+1:ℕ):ℝ)*D*E
      rw [show avg v .bottom-avg a .bottom =
        (avg v .bottom-avg u .bottom)+(avg u .bottom-avg a .bottom) by ring,
        Nat.cast_add,Nat.cast_one]
      exact (abs_add_le _ _).trans ((add_le_add hstep hav).trans_eq (by ring))
  obtain ⟨n,hn⟩ := hcount hpath
  refine ⟨(n:ℝ)*D,mul_nonneg (Nat.cast_nonneg _) hD,?_⟩
  intro m hm
  obtain ⟨W,hW,hsym,hflow⟩ := exists_common_side_flows hm hp
  refine ⟨W .bottom,hW .bottom,?_⟩
  intro g P hP hP'
  apply hn m hW (fun s z ↦ (hsym s z).1) (fun s z ↦ (hsym s z).2) _ g P hP hP'
  intro s t hst
  obtain ⟨J,hJ,hcost⟩ := hflow s t hst
  refine ⟨J,hJ,hcost.trans ?_⟩
  have hPow := Real.rpow_le_rpow_of_nonpos hκ (hcap m hm) (show 1-q ≤ 0 from sub_nonpos.mpr hq)
  exact mul_le_mul_of_nonneg_left hPow (Real.rpow_nonneg zero_le_two _)

end AttainmentCarpet
