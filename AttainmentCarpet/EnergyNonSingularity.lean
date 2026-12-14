module

public import AttainmentCarpet.EdgeEnergyMeasure
import Mathlib.MeasureTheory.Measure.MutuallySingular
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# A weak energy limit cannot be singular

The localized test energy and the closed-set bound on the equilibrium
energy make both terms in the split Hölder estimate small if the
limiting energy is singular.
-/

public section

open Filter Set MeasureTheory
open scoped BigOperators ENNReal NNReal Topology

namespace AttainmentCarpet

/-- A sequence of finite measures on a compact metric space with eventually
bounded total mass has a weakly convergent subsequence. -/
theorem exists_subseq_weakLimit_of_mass_bound {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (μ : ℕ → FiniteMeasure X) (C : ℝ≥0) (hμ : ∀ᶠ j in atTop, (μ j).mass ≤ C) :
    ∃ (ν : FiniteMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧ Tendsto (μ ∘ φ) atTop (𝓝 ν) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp hμ
  let u (j : ℕ) : ℝ≥0 × ProbabilityMeasure X := ((μ (N + j)).mass, (μ (N + j)).normalize)
  have hC : IsCompact (Icc (0 : ℝ≥0) C ×ˢ (univ : Set (ProbabilityMeasure X))) :=
    isCompact_Icc.prod isCompact_univ
  have hu (j : ℕ) : u j ∈ Icc (0 : ℝ≥0) C ×ˢ (univ : Set (ProbabilityMeasure X)) :=
    ⟨⟨zero_le, hN _ (Nat.le_add_right _ _)⟩, mem_univ _⟩
  obtain ⟨z, _, φ, hφ, hz⟩ := hC.isSeqCompact hu
  let F (z : ℝ≥0 × ProbabilityMeasure X) : FiniteMeasure X := z.1 • z.2.toFiniteMeasure
  have hF : Continuous F :=
    continuous_fst.smul (ProbabilityMeasure.toFiniteMeasure_continuous.comp continuous_snd)
  refine ⟨F z, fun j ↦ N + φ j, fun i j h ↦ Nat.add_lt_add_left (hφ h) N, ?_⟩
  have lim := (hF.tendsto z).comp hz
  have heq : F ∘ (u ∘ φ) = μ ∘ (fun j ↦ N + φ j) := by
    funext j
    exact (μ (N + φ j)).self_eq_mass_smul_normalize.symm
  rwa [heq] at lim

/-- A weak limit of minimizing energy measures has a nonzero part
absolutely continuous with respect to the reference measure, in the
sense that it cannot be mutually singular with that measure. -/
theorem edgeEnergy_limit_not_singular {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.OuterRegular] (ν : FiniteMeasure X)
    [(ν : Measure X).InnerRegularCompactLTTop]
    {p a H F K : ℝ} (hp : 1 < p) (ha : 0 < a) (hH : 0 < H) (hF : 0 < F) (hK : 0 < K)
    {n : ℕ → ℕ} (h f : ∀ j, Vertex (n j) → ℝ)
    (x : ∀ j, ↥(edges (n j)) → X)
    (hh : ∀ᶠ j in atTop, HasElectrodeValues (h j))
    (hf : ∀ᶠ j in atTop, HasElectrodeValues (f j))
    (hmin : ∀ᶠ j in atTop, ∀ g : Vertex (n j) → ℝ, HasElectrodeValues g →
      voltageEnergy p (h j) ≤ voltageEnergy p g)
    (henergy : ∀ᶠ j in atTop, a ≤ voltageEnergy p (h j) ∧ voltageEnergy p (h j) ≤ H)
    (htest : ∀ᶠ j in atTop, voltageEnergy p (f j) ≤ F)
    (hlocal : ∀ δ : ℝ, 0 < δ → ∀ V W : Set X, (∀ y ∈ V, Metric.ball y δ ⊆ W) →
      ∀ᶠ j in atTop, ENNReal.ofReal (edgeEnergyOn p (f j) (edgesAtPoints (x j) V)) ≤
        ENNReal.ofReal K * μ W)
    (hweak : Tendsto (fun j ↦ edgeEnergyFiniteMeasure p (h j) (x j)) atTop (𝓝 ν)) :
    ¬ μ ⟂ₘ (ν : Measure X) := by
  intro hsing
  obtain ⟨N, hN, hμN, hνN⟩ := hsing
  let q := p / (p - 1)
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hq₀ : 0 < q := div_pos hp₀ (sub_pos.mpr hp)
  let A := a / (4 * H ^ (1 / q))
  let B := a / (4 * F ^ (1 / p))
  have hA : 0 < A := div_pos ha (mul_pos (by norm_num) (Real.rpow_pos_of_pos hH _))
  have hB : 0 < B := div_pos ha (mul_pos (by norm_num) (Real.rpow_pos_of_pos hF _))
  let ε := min (A ^ p / K) (B ^ q)
  have hε : 0 < ε := lt_min (div_pos (Real.rpow_pos_of_pos hA _) hK) (Real.rpow_pos_of_pos hB _)
  have hε₁ : K * ε ≤ A ^ p := (le_div_iff₀' hK).mp (min_le_left _ _)
  have hε₂ : ε ≤ B ^ q := min_le_right _ _
  have hεE : (0 : ℝ≥0∞) < ENNReal.ofReal ε := ENNReal.ofReal_pos.mpr hε
  obtain ⟨M, hMN, hM, hCut⟩ := hN.exists_isCompact_sdiff_lt
    (measure_lt_top (ν : Measure X) N).ne hεE.ne'
  have hμM : μ M = 0 := measure_mono_null hMN hμN
  obtain ⟨W, hMW, hWo, hμW⟩ := M.exists_isOpen_lt_of_lt (μ := μ) (ENNReal.ofReal ε)
    (by rwa [hμM])
  obtain ⟨d, hd, hdW⟩ := hM.exists_thickening_subset_open hWo hMW
  let δ := d / 2
  let V := Metric.thickening δ M
  have hδ : 0 < δ := half_pos hd
  have hVo : IsOpen V := Metric.isOpen_thickening
  have hMV : M ⊆ V := Metric.self_subset_thickening hδ M
  have hbuf (y : X) (hy : y ∈ V) : Metric.ball y δ ⊆ W := by
    intro z hz
    apply hdW
    obtain ⟨m, hm, hym⟩ := Metric.mem_thickening_iff.mp hy
    apply Metric.mem_thickening_iff.mpr
    refine ⟨m, hm, (dist_triangle z y m).trans_lt ?_⟩
    have hzy : dist z y < δ := hz
    dsimp [δ] at hzy hym
    linarith
  have hνV : (ν : Measure X) Vᶜ < ENNReal.ofReal ε := by
    have hsub : Vᶜ ⊆ (N \ M) ∪ Nᶜ := by
      intro y hy
      by_cases hyN : y ∈ N
      · exact Or.inl ⟨hyN, fun hyM ↦ hy (hMV hyM)⟩
      · exact Or.inr hyN
    refine ((measure_mono hsub).trans (measure_union_le _ _)).trans_lt ?_
    rwa [hνN, add_zero]
  have hevent : ∀ᶠ j in atTop,
      (edgeEnergyFiniteMeasure p (h j) (x j) : Measure X) Vᶜ < ENNReal.ofReal ε :=
    eventually_lt_of_limsup_lt
      ((FiniteMeasure.limsup_measure_closed_le_of_tendsto hweak hVo.isClosed_compl).trans_lt hνV)
  have hlocal' := hlocal δ hδ V W hbuf
  obtain ⟨j, hjh, hjf, hjmin, ⟨hjlo, hjhi⟩, hjtest, hjoutside, hjlocal⟩ :=
    (hh.and (hf.and (hmin.and (henergy.and (htest.and (hevent.and hlocal')))))).exists
  let t := edgesAtPoints (x j) V
  let s := edges (n j) \ t
  have ht : t ⊆ edges (n j) := edgesAtPoints_subset _ _
  have hs : s ⊆ edges (n j) := Finset.sdiff_subset
  have hOut : edgeEnergyOn p (h j) s ≤ ε := by
    have h := hjoutside.le
    rw [edgeEnergyFiniteMeasure_apply _ _ _ hVo.measurableSet.compl,
      ← edges_sdiff_edgesAtPoints] at h
    exact (ENNReal.ofReal_le_ofReal_iff hε.le).mp h
  have hIn : edgeEnergyOn p (f j) t ≤ K * ε := by
    have h := hjlocal.trans (mul_le_mul' (le_refl (ENNReal.ofReal K)) hμW.le)
    rw [← ENNReal.ofReal_mul hK.le] at h
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hK.le hε.le)).mp h
  have hnon (g : Vertex (n j) → ℝ) (u : Finset (Vertex (n j) × Vertex (n j))) :
      0 ≤ edgeEnergyOn p g u := Finset.sum_nonneg fun e _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hUpper (g : Vertex (n j) → ℝ) {u : Finset (Vertex (n j) × Vertex (n j))}
      (hu : u ⊆ edges (n j)) : edgeEnergyOn p g u ≤ voltageEnergy p g :=
    Finset.sum_le_sum_of_subset_of_nonneg hu (fun e _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hA' : edgeEnergyOn p (f j) t ^ (1 / p) ≤ A := by
    have hpow := Real.rpow_le_rpow (hnon _ _) (hIn.trans hε₁) (one_div_nonneg.mpr hp₀.le)
    simpa only [one_div, Real.rpow_rpow_inv hA.le hp₀.ne'] using hpow
  have hB' : edgeEnergyOn p (h j) s ^ (1 / q) ≤ B := by
    have hpow := Real.rpow_le_rpow (hnon _ _) (hOut.trans hε₂) (one_div_nonneg.mpr hq₀.le)
    simpa only [one_div, Real.rpow_rpow_inv hB.le hq₀.ne'] using hpow
  have hHt : edgeEnergyOn p (h j) t ^ (1 / q) ≤ H ^ (1 / q) :=
    Real.rpow_le_rpow (hnon _ _) ((hUpper _ ht).trans hjhi) (one_div_nonneg.mpr hq₀.le)
  have hFs : edgeEnergyOn p (f j) s ^ (1 / p) ≤ F ^ (1 / p) :=
    Real.rpow_le_rpow (hnon _ _) ((hUpper _ hs).trans hjtest) (one_div_nonneg.mpr hp₀.le)
  have hpair := voltageEnergy_le_split_pairing_bound hp hjh hjf hjmin t ht
  have hbound : a ≤ A * H ^ (1 / q) + F ^ (1 / p) * B := hjlo.trans <| hpair.trans <|
    add_le_add (mul_le_mul hA' hHt (Real.rpow_nonneg (hnon _ _) _) hA.le)
      (mul_le_mul hFs hB' (Real.rpow_nonneg (hnon _ _) _) (Real.rpow_nonneg hF.le _))
  have hAA : A * H ^ (1 / q) = a / 4 := by
    dsimp [A]
    field_simp [Real.rpow_pos_of_pos hH _ |>.ne']
  have hBB : F ^ (1 / p) * B = a / 4 := by
    dsimp [B]
    field_simp [Real.rpow_pos_of_pos hF _ |>.ne']
  linarith only [hbound, hAA, hBB, ha]

/-- Bounded sequences of minimizing edge energies have a non-singular
subsequential weak limit when the localized Lipschitz tests are controlled. -/
theorem exists_weak_energyLimit_not_singular {X : Type*} [MetricSpace X] [CompactSpace X]
    [Nonempty X] [MeasurableSpace X] [BorelSpace X]
    (μ : Measure X) [μ.OuterRegular]
    {p a H F K : ℝ} (hp : 1 < p) (ha : 0 < a) (hH : 0 < H) (hF : 0 < F) (hK : 0 < K)
    {n : ℕ → ℕ} (h f : ∀ j, Vertex (n j) → ℝ)
    (x : ∀ j, ↥(edges (n j)) → X)
    (hh : ∀ᶠ j in atTop, HasElectrodeValues (h j))
    (hf : ∀ᶠ j in atTop, HasElectrodeValues (f j))
    (hmin : ∀ᶠ j in atTop, ∀ g : Vertex (n j) → ℝ, HasElectrodeValues g →
      voltageEnergy p (h j) ≤ voltageEnergy p g)
    (henergy : ∀ᶠ j in atTop, a ≤ voltageEnergy p (h j) ∧ voltageEnergy p (h j) ≤ H)
    (htest : ∀ᶠ j in atTop, voltageEnergy p (f j) ≤ F)
    (hlocal : ∀ δ : ℝ, 0 < δ → ∀ V W : Set X, (∀ y ∈ V, Metric.ball y δ ⊆ W) →
      ∀ᶠ j in atTop, ENNReal.ofReal (edgeEnergyOn p (f j) (edgesAtPoints (x j) V)) ≤
        ENNReal.ofReal K * μ W) :
    ∃ (ν : FiniteMeasure X) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun j ↦ edgeEnergyFiniteMeasure p (h (φ j)) (x (φ j))) atTop (𝓝 ν) ∧
      ¬ μ ⟂ₘ (ν : Measure X) := by
  let νj (j : ℕ) := edgeEnergyFiniteMeasure p (h j) (x j)
  have hmass : ∀ᶠ j in atTop, (νj j).mass ≤ NNReal.mk H hH.le := by
    filter_upwards [henergy] with j hj
    apply ENNReal.coe_le_coe.mp
    rw [FiniteMeasure.ennreal_mass, edgeEnergyFiniteMeasure_apply _ _ _ MeasurableSet.univ,
      edgesAtPoints_univ]
    simpa only [edgeEnergyOn, voltageEnergy, ENNReal.ofReal_eq_coe_nnreal hH.le] using
      ENNReal.ofReal_le_ofReal hj.2
  obtain ⟨ν, φ, hφ, hweak⟩ := exists_subseq_weakLimit_of_mass_bound νj _ hmass
  refine ⟨ν, φ, hφ, hweak, ?_⟩
  have hφ' := hφ.tendsto_atTop
  apply edgeEnergy_limit_not_singular μ ν hp ha hH hF hK
    (fun j ↦ h (φ j)) (fun j ↦ f (φ j)) (fun j ↦ x (φ j))
    (hφ'.eventually hh) (hφ'.eventually hf) (hφ'.eventually hmin)
    (hφ'.eventually henergy) (hφ'.eventually htest) _ hweak
  intro δ hδ V W hbuf
  exact hφ'.eventually (hlocal δ hδ V W hbuf)

end AttainmentCarpet
