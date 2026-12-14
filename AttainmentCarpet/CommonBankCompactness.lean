module

public import AttainmentCarpet.PhysicalBankProfiles

/-!
# Compactness in a common bank scale

Each side first uses its own unit diameter, so the normalized compactness
theorem applies to its measure and metric. Positive limits of the scale
ratios then put the two charts in the same normalization.
-/

public section

noncomputable section

open Set Filter Function MeasureTheory
open scoped ENNReal NNReal Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]
local instance commonBankMeasurableSpace : MeasurableSpace Carpet := borelIn[dCarpet]
local instance commonBankBorelSpace : BorelSpace Carpet := euclideanCarpet_borelSpace

@[expose] noncomputable def bankScale (p r : ℝ) (z : ℝ × ℝ) : ℝ × ℝ := (r*z.1,r^(p-1)*z.2)

theorem bankScale_continuous (p r : ℝ) : Continuous (bankScale p r) :=
  (continuous_const.mul continuous_fst).prodMk (continuous_const.mul continuous_snd)

theorem bankScale_injective (p : ℝ) {r : ℝ} (hr : 0 < r) : Injective (bankScale p r) := by
  intro x y h
  exact Prod.ext (mul_left_cancel₀ hr.ne' (congrArg Prod.fst h))
    (mul_left_cancel₀ (Real.rpow_pos_of_pos hr _).ne' (congrArg Prod.snd h))

theorem bankScale_tendstoUniformly {f : ℕ → Carpet → ℝ × ℝ} {F : Carpet → ℝ × ℝ}
    (h : TendstoUniformly f F atTop) (hF : Continuous F) (p : ℝ)
    {r : ℕ → ℝ} {r₀ : ℝ} (hr : 0 < r₀) (hR : Tendsto r atTop (𝓝 r₀)) :
    TendstoUniformly (fun n x ↦ bankScale p (r n) (f n x)) (bankScale p r₀ ∘ F) atTop := by
  let : CompactSpace Carpet := isCompact_iff_compactSpace.mp isCompact_carpet
  have hs : Tendsto (fun n ↦ (r n)^(p-1)) atTop (𝓝 (r₀^(p-1))) :=
    (Real.continuousAt_rpow_const r₀ (p-1) (Or.inl hr.ne')).tendsto.comp hR
  have h₀ : TendstoUniformly (fun n x ↦ (r n,(r n)^(p-1),f n x)) (fun x ↦ (r₀,r₀^(p-1),F x)) atTop :=
    Metric.tendstoUniformly_iff.mpr (fun ε hε ↦ by
      filter_upwards [Metric.tendsto_nhds.mp hR ε hε,Metric.tendsto_nhds.mp hs ε hε,
        Metric.tendstoUniformly_iff.mp h ε hε] with n hn hn' hfn x
      rw [Prod.dist_eq,Prod.dist_eq,max_lt_iff,max_lt_iff]
      exact ⟨by rwa [dist_comm],by rwa [dist_comm],hfn x⟩)
  let g (z : ℝ × ℝ × (ℝ × ℝ)) := (z.1*z.2.2.1,z.2.1*z.2.2.2)
  have hg : Continuous g := (continuous_fst.mul (continuous_fst.comp (continuous_snd.comp continuous_snd))).prodMk
    ((continuous_fst.comp continuous_snd).mul (continuous_snd.comp (continuous_snd.comp continuous_snd)))
  let hlim (x : Carpet) := (r₀,r₀^(p-1),F x)
  have hh : Continuous hlim := continuous_const.prodMk (continuous_const.prodMk hF)
  obtain ⟨B,hbounded⟩ := (isCompact_range hh).isBounded.subset_ball (0:ℝ × ℝ × (ℝ × ℝ))
  have hB' : ∀ x, dist (hlim x) 0 < B := fun x ↦ hbounded (mem_range_self x)
  have hball : ∀ᶠ n in atTop, ∀ x, (r n,(r n)^(p-1),f n x) ∈ Metric.closedBall (0:ℝ × ℝ × (ℝ × ℝ)) (B+1) := by
    filter_upwards [Metric.tendstoUniformly_iff.mp h₀ 1 zero_lt_one] with n hn x
    rw [Metric.mem_closedBall]
    exact (dist_triangle _ (hlim x) _).trans (by have h := hn x; rw [dist_comm] at h; linarith only [h,hB' x])
  have hg' := (isCompact_closedBall (0:ℝ × ℝ × (ℝ × ℝ)) (B+1)).uniformContinuousOn_of_continuous
    hg.continuousOn
  exact hg'.comp_tendstoUniformly_eventually hball (fun x ↦ Metric.mem_closedBall.mpr (by linarith only [hB' x])) h₀

theorem bank_tendstoUniformly_subseq {f : ℕ → Carpet → ℝ × ℝ} {F : Carpet → ℝ × ℝ}
    (h : TendstoUniformly f F atTop) {σ : ℕ → ℕ} (hσ : Tendsto σ atTop atTop) :
    TendstoUniformly (f ∘ σ) F atTop := by
  apply Metric.tendstoUniformly_iff.mpr
  intro ε hε
  exact hσ.eventually (Metric.tendstoUniformly_iff.mp h ε hε)

theorem exists_paired_normalizedCarpetProfile_limits {p L M K : ℝ} {o : Fin 2 → Carpet}
    {c C A : Fin 2 → ℝ}
    (hp : 1 < p) (hL : 0 ≤ L) (hM : 0 ≤ M) (hK : 0 ≤ K) (hA : ∀ i, 0 ≤ A i)
    (W : ∀ i, ℕ → NormalizedCarpetProfile p (c i) (C i) L M K (o i))
    (hmass : ∀ i j, ((W i j).mass : Measure Carpet) univ ≤ ENNReal.ofReal (A i))
    (hTop : ∀ i j, topIn[(W i j).metric] = topIn[dCarpet])
    (η : ℝ≥0 ≃ₜ ℝ≥0) (hη : StrictMono η)
    (hQS : ∀ i j x y z (t : ℝ≥0), x ≠ z → dist x y ≤ t*dist x z →
      distIn[(W i j).metric] x y ≤ η t*distIn[(W i j).metric] x z)
    (r : Fin 2 → ℕ → ℝ) {a b : ℝ} (ha : 0 < a) (hr : ∀ᶠ n in atTop, ∀ i, r i n ∈ Icc a b) :
    ∃ (V : ∀ i, NormalizedCarpetProfile p (c i*(1/4:ℝ)^p) (max (C i) (A i)*(2:ℝ)^p) L M K (o i))
      (s : Fin 2 → ℝ) (σ : ℕ → ℕ), StrictMono σ ∧
      (∀ i, 0 < s i ∧ IsQuasisymmetricIdentity dCarpet (V i).metric ∧ Continuous (V i).profile) ∧
      (∀ i, TendstoUniformly (fun n x ↦ bankScale p (r i (σ n)) ((W i (σ n)).profile x))
        (bankScale p (s i) ∘ (V i).profile) atTop) := by
  obtain ⟨V₀,σ₀,hσ₀,hV₀,hc₀,_,_,hp₀,_⟩ := exists_normalizedCarpetProfile_limit hp hL hM hK (hA 0)
    (W 0) (hmass 0) (hTop 0) η hη (hQS 0)
  obtain ⟨V₁,σ₁,hσ₁,hV₁,hc₁,_,_,hp₁,_⟩ := exists_normalizedCarpetProfile_limit hp hL hM hK (hA 1)
    (fun n ↦ W 1 (σ₀ n)) (fun n ↦ hmass 1 (σ₀ n)) (fun n ↦ hTop 1 (σ₀ n)) η hη
    (fun n ↦ hQS 1 (σ₀ n))
  let τ := σ₀ ∘ σ₁
  have hτ : StrictMono τ := hσ₀.comp hσ₁
  let u n := (r 0 (τ n),r 1 (τ n))
  have hu : ∃ᶠ n in atTop, u n ∈ Icc a b ×ˢ Icc a b :=
    ((hτ.tendsto_atTop.eventually hr).mono (fun n hn ↦ show u n ∈ Icc a b ×ˢ Icc a b from ⟨hn 0,hn 1⟩)).frequently
  obtain ⟨s,hs,ψ,hψ,hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq' hu
  let V : ∀ i, NormalizedCarpetProfile p (c i*(1/4:ℝ)^p) (max (C i) (A i)*(2:ℝ)^p) L M K (o i) :=
    Fin.cases V₀ (Fin.cases V₁ (fun x ↦ False.elim (Nat.not_lt_zero _ x.isLt)))
  let s' : Fin 2 → ℝ := Fin.cases s.1 (fun _ ↦ s.2)
  refine ⟨V,s',τ ∘ ψ,hτ.comp hψ,?_,?_⟩
  · intro i
    fin_cases i
    · exact ⟨ha.trans_le hs.1.1,hV₀,hc₀⟩
    · exact ⟨ha.trans_le hs.2.1,hV₁,hc₁⟩
  · intro i
    fin_cases i
    · exact bankScale_tendstoUniformly (bank_tendstoUniformly_subseq hp₀ (hσ₁.tendsto_atTop.comp hψ.tendsto_atTop))
        hc₀ p (ha.trans_le hs.1.1) (continuous_fst.continuousAt.tendsto.comp hlim)
    · exact bankScale_tendstoUniformly (bank_tendstoUniformly_subseq hp₁ hψ.tendsto_atTop) hc₁ p (ha.trans_le hs.2.1)
        (continuous_snd.continuousAt.tendsto.comp hlim)

theorem bankScale_normalizedProfileOnCell {n : ℕ} (u : Vertex n) (p a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (F : Carpet → ℝ × ℝ) (o x : Carpet) :
    bankScale p (a/b) (normalizedProfileOnCell u p a F o x) = normalizedProfileOnCell u p b F o x := by
  apply Prod.ext
  · dsimp [bankScale,normalizedProfileOnCell]
    field_simp [ha.ne',hb.ne']
  · dsimp [bankScale,normalizedProfileOnCell]
    rw [Real.div_rpow ha.le hb.le]
    field_simp [(Real.rpow_pos_of_pos ha (p-1)).ne',(Real.rpow_pos_of_pos hb (p-1)).ne']

end AttainmentCarpet

end
