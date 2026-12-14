module

public import AttainmentCarpet.PhysicalBankBounds
public import AttainmentCarpet.PhysicalBankComparison
public import AttainmentCarpet.EquilibriumRestrictions

/-!
# Common limits of the actual equilibrium bank restrictions

Compactness provides the two scaled charts. A simultaneous selection
from the original equilibrium rows provides conjugate arrays at exactly
the same depth, with the bottom wedges against the same peripheral hole.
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
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]
local instance bankLimitMeasurableSpace : MeasurableSpace Carpet := borelIn[dCarpet]
local instance bankLimitBorelSpace : BorelSpace Carpet := euclideanCarpet_borelSpace

theorem bankTransform_light {F : Carpet → ℝ × ℝ} {σ : ℝ} (hσ : σ ≠ 0) (i : Fin 2)
    (hlight : ∀ E, IsCompact E → IsPreconnected E → (∃ t : ℝ, ∀ x ∈ E, (F x).1 = t) → E.Subsingleton)
    (E : Set Carpet) (hE : IsCompact E) (hEC : IsPreconnected E)
    (hflat : ∃ t : ℝ, ∀ x ∈ E, (bankTransform i σ F x).1 = t) : E.Subsingleton := by
  obtain ⟨t,ht⟩ := hflat
  let J := bankMirror i
  have hJ : Continuous J := bankMirror_continuous i
  have hJ' : Injective J := by
    fin_cases i
    · exact injective_id
    · exact horizontalMirrorCarpet_involutive.injective
  have hf : ∃ t : ℝ, ∀ x ∈ J '' E, (F x).1 = t := by
    let a := if i = 0 then σ else -σ
    have ha : a ≠ 0 := by
      by_cases hi : i = 0
      · simpa only [a,ite_eq_left hi] using hσ
      · simpa only [a,ite_eq_right hi,neg_ne_zero] using hσ
    refine ⟨t/a,?_⟩
    rintro _ ⟨x,hx,rfl⟩
    have hh : a*(F (J x)).1 = t := by
      have h := ht x hx
      by_cases hi : i = 0
      · simpa only [a,bankTransform,ite_eq_left hi] using h
      · simpa only [a,bankTransform,ite_eq_right hi,neg_mul,mul_neg] using h
    exact (eq_div_iff ha).mpr ((mul_comm _ _).trans hh)
  have he := hlight (J '' E) (hE.image hJ) (hEC.image _ hJ.continuousOn) hf
  exact fun x hx y hy ↦ hJ' (he (mem_image_of_mem J hx) (mem_image_of_mem J hy))

theorem exists_equilibrium_comparable_bank_limits
    {θ θ₀ : MetricSpace Carpet} {ν : FiniteMeasure Carpet} {p κ M₀ L D K : ℝ}
    {Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ}
    (W : EquilibriumInteriorArrays θ θ₀ ν p Φ) (hp : 1 < p) (hp₂ : p < 2)
    (hκ : 0 < κ) (hcap : ∀ m > 0, κ ≤ oppositeColumnCapacity m p)
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (hθ₀ : IsQuasisymmetricIdentity dCarpet θ₀)
    (hM₀ : 0 ≤ M₀) (hreg : ∀ x r, 0 < r → r ≤ 1 → (ν : Measure Carpet) (ballIn[θ₀] x r) ≤ ENNReal.ofReal (M₀*r^p))
    {k n : ℕ} {B : MissingBlock k} (hB : B.Valid) {hn : k ≤ n}
    (a : Fin 2 → Vertex n) (ha : ∀ i, B.TopBankCell hn (a i))
    (haC : ∀ i, gridCellInCarpet (a i) ⊆ gridCellInCarpet interiorModelCell)
    {s σ ι : ℝ} (hσ : σ = 1 ∨ σ = -1) (hι : σ*ι = 1 ∨ σ*ι = -1)
    (hBottom : ∀ x ∈ B.perimeter, (equilibriumOnCarpet Φ x).2 = s)
    (hL : 0 ≤ L) (hD : 0 ≤ D) (hK : 0 ≤ K)
    {c C A : Fin 2 → ℝ} (hc : ∀ i, 0 < c i) (hA : ∀ i, 0 ≤ A i)
    (P : ∀ i, BottomAddress → NormalizedCarpetProfile p (c i) (C i) L D K (bankMirror i bankOrigin))
    (hPmass : ∀ i w, ((P i w).mass : Measure Carpet) univ ≤ ENNReal.ofReal (A i))
    (hd : ∀ i w, 0 < diamIn[θ₀] (gridCellInCarpet (bankPhysicalDescendant a i w)))
    (hPmetric : ∀ i w, (P i w).metric = normalizedGridMetric θ₀ (bankPhysicalDescendant a i w) (hd i w))
    (hPprofile : ∀ i w, (P i w).profile = normalizedProfileOnCell (bankPhysicalDescendant a i w) p
      (diamIn[θ₀] (gridCellInCarpet (bankPhysicalDescendant a i w))) (equilibriumOnCarpet Φ) (bankMirror i bankOrigin))
    (hPmono : ∀ i w, ι = 1 ∧ StrictMono (Prod.fst ∘ (P i w).profile ∘ modelBottom) ∨
      ι = -1 ∧ StrictAnti (Prod.fst ∘ (P i w).profile ∘ modelBottom)) :
    let F := bankPhysicalProfile a (equilibriumOnCarpet Φ) s σ
    let d i w := diamIn[θ₀] (gridCellInCarpet (bankPhysicalDescendant a i w))
    (∀ η > (0:ℝ), ∃ lo > (0:ℝ), ∀ i w x, η ≤ x.val 1 →
      lo ≤ (bankRestriction p (F i) w (d i w) x).2) →
    ∀ (w : ℕ → BottomAddress) (j : Fin 2),
    (∃ R > (0:ℝ), ∀ᶠ n in atTop, ∀ i i' : Fin 2, d i (w n) ≤ R*d i' (w n)) →
    ∃ (L : Fin 2 → Carpet → ℝ × ℝ) (ψ : ℕ → ℕ), StrictMono ψ ∧
      (∀ i, TendstoUniformly (fun n ↦ bankRestriction p (F i) (w (ψ n)) (d j (w (ψ n)))) (L i) atTop) ∧
      (∀ i, ModelComparisonChart (L i)) ∧ BankComparisonLaws p L := by
  intro F d hHeight w j hratio
  obtain ⟨R,hR,hr⟩ := hratio
  obtain ⟨η,hη,hqs⟩ := hθ₀.exists_dist_le_mul
  let r i n := d i (w n)/d j (w n)
  have hr' : ∀ᶠ n in atTop, ∀ i, r i n ∈ Icc R⁻¹ R := by
    filter_upwards [hr] with m hm i
    have hdi := hd i (w m)
    have hdj := hd j (w m)
    refine ⟨?_,(div_le_iff₀ hdj).mpr (hm i j)⟩
    change R⁻¹ ≤ d i (w m)/d j (w m)
    rw [← one_div,div_le_div_iff₀ hR hdj,one_mul]
    exact (hm j i).trans_eq (mul_comm _ _)
  have hTop (i : Fin 2) (m : ℕ) : topIn[(P i (w m)).metric] = topIn[dCarpet] := by
    rw [hPmetric]
    exact normalizedGridMetric_topology_eq hθ₀ _ _
  have hQS (i : Fin 2) (m : ℕ) (x y z : Carpet) (t : ℝ≥0) (hx : x ≠ z) (hxy : dist x y ≤ t*dist x z) :
      distIn[(P i (w m)).metric] x y ≤ η t*distIn[(P i (w m)).metric] x z := by
    rw [hPmetric]
    exact normalizedGridMetric_dist_le_mul _ _ hqs x y z t hx hxy
  obtain ⟨Q,t,ψ,hψ,hQ,hlim⟩ := exists_paired_normalizedCarpetProfile_limits hp hL hD hK hA
    (fun i m ↦ P i (w m)) (fun i m ↦ hPmass i (w m)) hTop η hη hQS r (inv_pos.mpr hR) hr'
  let U i := bankScale p (t i) ∘ (Q i).profile
  let V i := bankTransform i σ (U i)
  let a' i m := bankPhysicalDescendant a i (w (ψ m))
  let t' (_ : Fin 2) m := d j (w (ψ m))
  let v' i m := (equilibriumOnCarpet Φ (gridMapOnCarpet (a' i m) (bankMirror i bankOrigin))).1
  let s' (_ : Fin 2) (_ : ℕ) := s
  let Y i m := normalizedProfileOnCell (a' i m) p (t' i m) (equilibriumOnCarpet Φ) (bankMirror i bankOrigin)
  have hY₀ (i : Fin 2) (m : ℕ) : (fun x ↦ bankScale p (r i (ψ m)) ((P i (w (ψ m))).profile x)) = Y i m := by
    funext x
    rw [hPprofile]
    exact bankScale_normalizedProfileOnCell _ p _ _ (hd i _) (hd j _) _ _ _
  have hY (i : Fin 2) : TendstoUniformly (Y i) (U i) atTop := by
    have hh := hlim i
    have he : (fun m x ↦ bankScale p (r i (ψ m)) ((P i (w (ψ m))).profile x)) = Y i := funext (hY₀ i)
    rw [he] at hh
    exact hh
  have hV (i : Fin 2) : TendstoUniformly
      (fun m ↦ bankRestriction p (F i) (w (ψ m)) (d j (w (ψ m)))) (V i) atTop := by
    simpa only [F,bankRestriction_physical a ha _ s σ hBottom] using bankTransform_tendstoUniformly (hY i) i σ
  have hzero (i : Fin 2) (x : Carpet) (hx : x.val 1 = 0) : (V i x).2 = 0 := by
    have ht := continuous_snd.continuousAt.tendsto.comp ((hV i).tendsto_at x)
    have he (m : ℕ) : (bankRestriction p (F i) (w (ψ m)) (d j (w (ψ m))) x).2 = 0 := by
      have hh := congrArg Prod.snd ((w (ψ m)).embed_coordinates x)
      change (w (ψ m)).length*x.val 1 = (gridMapOnCarpet (w (ψ m)).vertex x).val 1 at hh
      rw [hx,mul_zero] at hh
      change (F i (gridMapOnCarpet (w (ψ m)).vertex x)).2/_ = 0
      rw [bankPhysicalProfile_bottom a ha _ s σ hBottom i _ hh.symm,zero_div]
    exact tendsto_nhds_unique (by simpa only [Function.comp_def,he] using ht) tendsto_const_nhds
  have hpos (i : Fin 2) (x : Carpet) (hx : 0 < x.val 1) : 0 < (V i x).2 := by
    obtain ⟨lo,hlo,hheight⟩ := hHeight (x.val 1) hx
    have hRpow := Real.rpow_pos_of_pos hR (p-1)
    refine (div_pos hlo hRpow).trans_le (ge_of_tendsto
      (continuous_snd.continuousAt.tendsto.comp ((hV i).tendsto_at x)) ?_)
    filter_upwards [hψ.tendsto_atTop.eventually hr] with m hm
    let u := w (ψ m)
    have hdi := Real.rpow_pos_of_pos (hd i u) (p-1)
    have hdj := Real.rpow_pos_of_pos (hd j u) (p-1)
    have hh := (le_div_iff₀ hdi).mp (hheight i u x le_rfl)
    have hh' : (d j u)^(p-1) ≤ R^(p-1)*(d i u)^(p-1) := by
      rw [← Real.mul_rpow hR.le (hd i u).le]
      exact Real.rpow_le_rpow (hd j u).le (hm j i) (sub_pos.mpr hp).le
    apply (le_div_iff₀ hdj).mpr
    exact (mul_le_mul_of_nonneg_left hh' (div_pos hlo hRpow).le).trans (by
      rw [← mul_assoc,div_mul_cancel₀ _ hRpow.ne']
      exact hh)
  have hU (i : Fin 2) : Continuous (U i) := (bankScale_continuous p _).comp (hQ i).2.2
  have hfib (i : Fin 2) (z : ℝ × ℝ) : {x : Carpet | U i x = z}.Finite := by
    have hraw := (Q i).finite_fibre (hQ i).2.1 hp
      (mul_pos (hc i) (Real.rpow_pos_of_pos (by norm_num : (0:ℝ) < 1/4) _)) hL hD
    by_cases h : ∃ x : Carpet, U i x = z
    · obtain ⟨x,hx⟩ := h
      exact (hraw ((Q i).profile x)).subset (fun y hy ↦ bankScale_injective p (hQ i).1
        ((show U i y = z from hy).trans hx.symm))
    · have h' : {x : Carpet | U i x = z} = ∅ := by rwa [eq_empty_iff_forall_notMem,← not_exists]
      rw [h']
      exact finite_empty
  have hlight (i : Fin 2) (E : Set Carpet) (hE : IsCompact E) (hEC : IsPreconnected E)
      (hflat : ∃ t : ℝ, ∀ x ∈ E, (U i x).1 = t) : E.Subsingleton := by
    obtain ⟨b,hb⟩ := hflat
    apply (Q i).light_voltage (hQ i).2.1 E hE hEC
    refine ⟨b/t i,fun x hx ↦ (eq_div_iff (hQ i).1.ne').mpr ?_⟩
    exact (mul_comm _ _).trans (hb x hx)
  have hmono (i : Fin 2) : StrictMono (Prod.fst ∘ V i ∘ modelBottom) ∨ StrictAnti (Prod.fst ∘ V i ∘ modelBottom) := by
    apply strict_bottom_mono_of_light hι _ (bankTransform_light (by rcases hσ with rfl | rfl <;> norm_num) i (hlight i))
    intro x y hxy
    have hlim' := bankTransform_tendstoUniformly (hY i) i σ
    have ht (x : UnitInterval) := (continuous_fst.continuousAt.tendsto.comp (hlim'.tendsto_at (modelBottom x))).const_mul (σ*ι)
    apply le_of_tendsto_of_tendsto (ht x) (ht y)
    apply Eventually.of_forall
    intro m
    have hrm : 0 < r i (ψ m) := div_pos (hd i _) (hd j _)
    have hp' : ι = 1 ∧ StrictMono (Prod.fst ∘ Y i m ∘ modelBottom) ∨
        ι = -1 ∧ StrictAnti (Prod.fst ∘ Y i m ∘ modelBottom) := by
      rw [← hY₀]
      rcases hPmono i (w (ψ m)) with ⟨hh,h⟩ | ⟨hh,h⟩
      · exact Or.inl ⟨hh,fun x y hxy ↦ mul_lt_mul_of_pos_left (h hxy) hrm⟩
      · exact Or.inr ⟨hh,fun x y hxy ↦ mul_lt_mul_of_pos_left (h hxy) hrm⟩
    exact (bankTransform_signed_bottom_mono hp' hσ i).monotone hxy
  obtain ⟨m₀,hm₀⟩ := eventually_atTop.mp (hψ.tendsto_atTop.eventually hr)
  let φ (m : ℕ) := m+m₀
  have hφ : StrictMono φ := fun x y h ↦ Nat.add_lt_add_right h _
  have ht0 (i : Fin 2) (m : ℕ) : 0 < t' i (φ m) := hd j _
  have hscale (i : Fin 2) (m : ℕ) : diamIn[θ₀] (gridCellInCarpet (a' i (φ m))) ≤ R*t' i (φ m) :=
    hm₀ (φ m) (Nat.le_add_left _ _) i j
  have hCentre (i : Fin 2) (m : ℕ) :
      (equilibriumOnCarpet Φ (gridMapOnCarpet (a' i m) (bankMirror i bankOrigin))).2 = s :=
    hBottom _ ((bankPhysicalDescendant_bank a ha i (w (ψ m))).image_bottom_subset_perimeter _
      (bankMirror_height i bankOrigin))
  have hY' (i : Fin 2) : TendstoUniformly
      (fun m x ↦ (((equilibriumOnCarpet Φ (gridMapOnCarpet (a' i (φ m)) x)).1-v' i (φ m))/t' i (φ m),
        ((equilibriumOnCarpet Φ (gridMapOnCarpet (a' i (φ m)) x)).2-s' i (φ m))/(t' i (φ m))^(p-1)))
      (U i) atTop := by
    have hh := bank_tendstoUniformly_subseq (hY i) hφ.tendsto_atTop
    change TendstoUniformly (fun m x ↦ normalizedProfileOnCell (a' i (φ m)) p (t' i (φ m))
      (equilibriumOnCarpet Φ) (bankMirror i bankOrigin) x) (U i) atTop at hh
    simpa only [normalizedProfileOnCell,hCentre,v',s'] using hh
  obtain ⟨m,T,E,hm,hE,hT,hTE,hTB⟩ := W.exists_equilibrium_simultaneous_restrictions hp hθ hθ₀ hM₀ hreg B hB
    (fun m ↦ n+(w (ψ (φ m))).depth) (fun i m ↦ a' i (φ m))
    (fun i m ↦ (bankPhysicalDescendant_subset a i (w (ψ (φ m)))).trans (haC i))
    (fun _ ↦ hn.trans (Nat.le_add_right _ _)) (fun i m ↦ bankPhysicalDescendant_bank a ha i (w (ψ (φ m))))
    (fun i m ↦ v' i (φ m)) (fun i m ↦ s' i (φ m)) (fun i m ↦ t' i (φ m)) ht0 R hR hscale U hY'
  have hm' : Tendsto m atTop atTop := tendsto_atTop_mono (fun k ↦ (Nat.le_succ k).trans (hm k)) tendsto_id
  have hlaws := bank_comparison_of_sources hp hp₂ hκ hcap hm' (fun k ↦ (Nat.succ_pos k).trans_le (hm k)) T U hT
    hU hfib hlight hE hσ hTE hTB hpos hzero hmono
  exact ⟨V,ψ,hψ,hV,hlaws.1,hlaws.2⟩

end AttainmentCarpet

end
