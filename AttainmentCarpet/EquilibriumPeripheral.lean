module

public import AttainmentCarpet.EquilibriumInteriorProfile
public import AttainmentCarpet.PeripheralArcs
public import AttainmentCarpet.PeripheralStream

/-!
# Peripheral fibres of the actual equilibrium profile

All peripheral conclusions use the same normalized arrays, measure
and voltage that enter the area and continuum-oscillation bounds.
-/

public section

open Filter MeasureTheory Set

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]
local notation "inner" => gridCellInCarpet (interiorGrandchild interiorModelCell)

private theorem inner_subset_model : inner ⊆ gridCellInCarpet interiorModelCell :=
  (interiorGrandchild_subset_gridCellInterior _).trans (gridCellInterior_subset _)

theorem euclideanCarpet_borelSpace : @BorelSpace Carpet topIn[dCarpet] (borelIn[dCarpet]) :=
  @BorelSpace.mk Carpet topIn[dCarpet] (borelIn[dCarpet]) rfl

/-- Restrict the equilibrium profile to its fixed inner descendant. -/
def innerEquilibriumMap (Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ) (x : inner) : ℝ × ℝ :=
  Φ ⟨x.val,inner_subset_model x.property⟩

theorem innerEquilibriumMap_eq (Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ) (x : inner)
    (hx : x.val ∈ gridCellInCarpet interiorModelCell) : innerEquilibriumMap Φ x = Φ ⟨x.val,hx⟩ := by
  unfold innerEquilibriumMap
  rfl

theorem EquilibriumInteriorArrays.peripheral_profile
    {θ θ₀ : MetricSpace Carpet} {ν : @FiniteMeasure Carpet (borelIn[dCarpet])}
    {p T : ℝ} {Φ : gridCellInCarpet interiorModelCell → ℝ × ℝ}
    (W : @EquilibriumInteriorArrays θ θ₀ (borelIn[dCarpet]) euclideanCarpet_borelSpace ν p Φ) (hp : 1 < p)
    (hθ : IsQuasisymmetricIdentity dCarpet θ) (hθ₀ : IsQuasisymmetricIdentity dCarpet θ₀)
    (hΦ : Continuous Φ)
    (hlight : ∀ (E : Set Carpet), E ⊆ inner → IsCompact E → IsPreconnected E →
      diamIn[θ₀] E ≤ T * Metric.diam ((Prod.fst ∘ Φ) '' {x | x.val ∈ E}))
    {n : ℕ} (B : MissingBlock n) (hB : B.Valid) (hBK : B.perimeter ⊆ inner) :
    let C : Set inner := {x | x.val ∈ B.perimeter}
    let U := Prod.fst ∘ innerEquilibriumMap Φ
    ∃ (l r s : ℝ), l < r ∧ (innerEquilibriumMap Φ) '' C = Icc l r ×ˢ {s} ∧
      {x ∈ C | U x = l}.Subsingleton ∧ {x ∈ C | U x = r}.Subsingleton ∧
      ∀ x ∈ C, ∀ y ∈ C, ∀ z ∈ C, U x = U y → U x = U z → x = y ∨ x = z ∨ y = z := by
  let : MeasurableSpace Carpet := borelIn[dCarpet]
  let : BorelSpace Carpet := euclideanCarpet_borelSpace
  let F := innerEquilibriumMap Φ
  let U := Prod.fst ∘ F
  let C : Set inner := {x | x.val ∈ B.perimeter}
  have hF : Continuous F := hΦ.comp (continuous_subtypeVal.subtype_mk _)
  let t (j : ℕ) := diamIn[θ] (gridCellInCarpet (W.A j))
  let g (j : ℕ) (u : Vertex (W.m j)) := (W.H j (subcellVertex (W.A j) u) - W.voltageCenter j) / t j
  have hm : Tendsto W.m atTop atTop := tendsto_atTop_mono (fun j ↦ (W.depth j).2) tendsto_id
  obtain ⟨_,_,_,ht⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  have hheight (j : ℕ) : W.S j 0 0 ≤ W.S j 0 (3 ^ (W.k j+W.m j)) := by
    rw [(W.wholeState j).2.2.2.2.1,(W.wholeState j).2.2.2.2.2.1]
    exact voltageEnergy_nonneg p (W.H j)
  have hconv (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ (x : inner) (u : Vertex (W.m j)),
      x.val ∈ gridCellInCarpet u → ∀ {i a : ℕ}, i ≤ 1 → a ≤ 1 → dist (F x) (incidentValue (g j)
        (fun i a ↦ (W.S j (3 ^ (W.m j) * gridIndex (W.A j) 0 + i)
          (3 ^ (W.m j) * gridIndex (W.A j) 1 + a) - W.streamCenter j) / t j ^ (p-1)) u i a) < ε := by
    filter_upwards [W.incidentConvergence ε hε] with j hj
    intro x u hu i a hi ha
    exact hj ⟨x.val,inner_subset_model x.property⟩ u hu hi ha
  have hV (ε : ℝ) (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ (x : inner) (u : Vertex (W.m j)),
      x.val ∈ gridCellInCarpet u → |g j u-U x| < ε := by
    filter_upwards [hconv ε hε] with j hj
    intro x u hu
    have h := hj x u hu (i := 0) (a := 0) (by decide) (by decide)
    rw [Prod.dist_eq,max_lt_iff] at h
    change |g j u-(F x).1| < ε
    rw [abs_sub_comm]
    simpa only [Real.dist_eq,incidentValue] using h.1
  have hFour := B.noAlternatingFour_of_restricted_voltage_limit hB hBK U (perimeterVoltage B hB hBK U)
    (perimeterVoltage_at B hB hBK U) hp W.k W.m W.A W.H W.S W.voltageCenter t
    (fun j ↦ (ht _ (W.A j)).1) hm
    (fun j ↦ ⟨W.positiveDepth j,(W.wholeState j).1,(W.wholeState j).2.1,
      (W.wholeState j).2.2.2.1,hheight j⟩) hV
  have hconst (x y : inner) (hx : x ∈ C) (hy : y ∈ C) : (F x).2 = (F y).2 :=
    B.limit_stream_eq_on_perimeter hB F W.k W.m W.A g W.S W.streamCenter t p
      (fun j ↦ ⟨_,(W.wholeState j).2.2.2.1⟩) hm hconv hx hy
  have hlight' (E : Set inner) (hE : IsCompact E) (hpre : IsPreconnected E)
      (hflat : ∃ q : ℝ, ∀ x ∈ E, U x = q) : E.Subsingleton := by
    let E' : Set Carpet := Subtype.val '' E
    have hsub : E' ⊆ inner := by rintro x ⟨y,_,rfl⟩; exact y.property
    have hEc : IsCompact E' := hE.image continuous_subtypeVal
    have hEp : IsPreconnected E' := hpre.image _ continuous_subtypeVal.continuousOn
    have hEc' : @IsCompact Carpet topIn[θ₀] E' := by rw [hθ₀.topology_eq]; exact hEc
    obtain ⟨q,hq⟩ := hflat
    have hvalues : (Prod.fst ∘ Φ) '' {x | x.val ∈ E'} ⊆ ({q} : Set ℝ) := by
      rintro u ⟨x,⟨y,hy,he⟩,rfl⟩
      have he' : (⟨y.val,inner_subset_model y.property⟩ : gridCellInCarpet interiorModelCell) = x := Subtype.ext he
      exact he' ▸ (show (Prod.fst ∘ Φ) ⟨y.val,inner_subset_model y.property⟩ ∈ ({q} : Set ℝ) from hq y hy)
    have h := hlight _ hsub hEc hEp
    rw [Metric.diam_subsingleton (subsingleton_of_subset_singleton hvalues),mul_zero] at h
    intro x hx y hy
    have hd := @Metric.dist_le_diam_of_mem Carpet E' x.val y.val pMetric[θ₀]
      (@IsCompact.isBounded Carpet pMetric[θ₀] E' hEc')
      (mem_image_of_mem _ hx) (mem_image_of_mem _ hy)
    apply Subtype.ext
    exact (@dist_eq_zero Carpet θ₀ _ _).mp (le_antisymm (hd.trans h) (@dist_nonneg Carpet pMetric[θ₀] _ _))
  obtain ⟨l,r,hlr,hImage,hLo,hHi,hFib⟩ := B.peripheral_voltage_fibres hB hBK U
    (continuous_fst.comp hF) hlight' hFour
  have hC : C.Nonempty := by
    obtain ⟨x,hx,_⟩ := show l ∈ U '' C by rw [hImage]; exact ⟨le_rfl,hlr.le⟩
    exact ⟨x,hx⟩
  obtain ⟨x,hx⟩ := hC
  refine ⟨l,r,(F x).2,hlr,?_,hLo,hHi,hFib⟩
  ext z
  constructor
  · rintro ⟨y,hy,rfl⟩
    exact ⟨hImage ▸ mem_image_of_mem U hy,hconst y x hy hx⟩
  · rintro ⟨hz,hs⟩
    obtain ⟨y,hy,hyu⟩ := show z.1 ∈ U '' C from hImage.symm ▸ hz
    exact ⟨y,hy,Prod.ext hyu ((hconst y x hy hx).trans hs.symm)⟩

end AttainmentCarpet
