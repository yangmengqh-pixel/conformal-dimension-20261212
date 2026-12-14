module

public import AttainmentCarpet.CommonBankCompactness
public import AttainmentCarpet.BankProfileIncrements

/-!
# Height and bottom increments of the physical bank descendants
-/

public section

open Set Filter Function
open scoped NNReal Topology

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "diamIn[" θ "]" => @Metric.diam Carpet pMetric[θ]
local notation "infDistIn[" θ "]" => @Metric.infDist Carpet pMetric[θ]

theorem bankPhysicalProfile_positive {k n : ℕ} {B : MissingBlock k} {hn : k ≤ n}
    (a : Fin 2 → Vertex n) (ha : ∀ i, B.TopBankCell hn (a i)) (F : Carpet → ℝ × ℝ)
    (s σ : ℝ) (hSign : ∀ i, ∀ x ∈ gridCellInCarpet (a i) \ B.perimeter, 0 < σ*((F x).2-s))
    (i : Fin 2) (x : Carpet) (hx : 0 < x.val 1) :
    0 < (bankPhysicalProfile a F s σ i x).2 := by
  refine hSign i _ ⟨range_gridMapOnCarpet (a i) ▸ mem_range_self _,fun h ↦ hx.ne' ?_⟩
  exact (bankMirror_height i x).symm.trans (((ha i).preimage_perimeter _).mp h)

theorem bankPhysical_normalized_height {θ : MetricSpace Carpet} (hθ : IsQuasisymmetricIdentity dCarpet θ)
    {k n : ℕ} {B : MissingBlock k} {hn : k ≤ n} (hB : B.Valid)
    (a : Fin 2 → Vertex n) (ha : ∀ i, B.TopBankCell hn (a i)) (F : Carpet → ℝ × ℝ)
    {p s σ C D : ℝ} (hp : 1 < p) (hC : 0 < C) (hD : 0 < D) (hσ : σ = 1 ∨ σ = -1)
    (hBottom : ∀ x ∈ B.perimeter, (F x).2 = s)
    (hSign : ∀ i, ∀ x ∈ gridCellInCarpet (a i) \ B.perimeter, 0 < σ*((F x).2-s))
    (hNear : ∀ i, ∀ x ∈ gridCellInCarpet (a i), infDistIn[θ] x B.perimeter ≤ C*|(F x).2-s|^(p-1)⁻¹)
    (hHold : ∀ i, ∀ x ∈ gridCellInCarpet (a i), ∀ y ∈ gridCellInCarpet (a i),
      |(F x).2-(F y).2| ≤ D*distIn[θ] x y^(p-1)) :
    let d i w := diamIn[θ] (gridCellInCarpet (bankPhysicalDescendant a i w))
    ∀ η > (0:ℝ), ∃ lo hi : ℝ, 0 < lo ∧ 0 < hi ∧ ∀ i w x,
      η ≤ x.val 1 → lo ≤ (bankRestriction p (bankPhysicalProfile a F s σ i) w (d i w) x).2 ∧
        (bankRestriction p (bankPhysicalProfile a F s σ i) w (d i w) x).2 ≤ hi := by
  intro d η hη
  obtain ⟨c,hc,hnear⟩ := exists_normalized_infDist_lower_of_height hθ hη
  obtain ⟨_,_,_,hdiam⟩ := exists_quasisymmetric_gridCell_interior_ball hθ
  let lo := (c/C)^(p-1)
  have hlo : 0 < lo := Real.rpow_pos_of_pos (div_pos hc hC) _
  refine ⟨lo,D,hlo,hD,fun i w x hx ↦ ?_⟩
  let u := bankPhysicalDescendant a i w
  let y := gridMapOnCarpet u (bankMirror i x)
  let z := gridMapOnCarpet u (bankMirror i bankOrigin)
  have hu := bankPhysicalDescendant_bank a ha i w
  have hy : y ∈ gridCellInCarpet u := range_gridMapOnCarpet u ▸ mem_range_self _
  have hz : z ∈ gridCellInCarpet u := range_gridMapOnCarpet u ▸ mem_range_self _
  have hsub := bankPhysicalDescendant_subset a i w
  have hz₀ : (F z).2 = s := hBottom _ (hu.image_bottom_subset_perimeter _ (bankMirror_height i bankOrigin))
  have hd : 0 < d i w := (hdiam _ u).1
  have hdp := Real.rpow_pos_of_pos hd (p-1)
  have hyη : (gridIndex u 1 : ℝ)+η ≤ (3:ℝ)^(n+w.depth)*y.val 1 := by
    change _ ≤ (3:ℝ)^(n+w.depth)*gridMap u (bankMirror i x).val 1
    rw [gridMap_apply,mul_div_cancel₀ _ (show (3:ℝ)^(n+w.depth) ≠ 0 by positivity),bankMirror_height,add_comm]
    exact add_le_add_left hx _
  have hyP : y ∉ B.perimeter := fun h ↦ ((hη.trans_le hx).ne')
    ((bankMirror_height i x).symm.trans ((hu.preimage_perimeter _).mp h))
  have hyσ := hSign i y ⟨hsub hy,hyP⟩
  have hAbs : |(F y).2-s| = σ*((F y).2-s) := by
    rcases hσ with rfl | rfl
    · simpa only [one_mul] using abs_of_nonneg (show 0 ≤ (F y).2-s by linarith only [hyσ])
    · rw [neg_one_mul] at hyσ ⊢
      exact abs_of_nonpos (neg_pos.mp hyσ).le
  have hP : B.perimeter.Nonempty := ⟨B.perimeterPoint hB ⟨0,le_rfl,by norm_num⟩,B.perimeterPoint_mem hB _⟩
  have hh := (hnear _ u B.perimeter hP (fun q hq ↦ hu.upper_height_of_mem_perimeter hq) y hy hyη).trans
    (hNear i y (hsub hy))
  have hlow : lo*(d i w)^(p-1) ≤ |(F y).2-s| := by
    rw [show lo*(d i w)^(p-1) = ((c/C)*(d i w))^(p-1) from
      (Real.mul_rpow (div_pos hc hC).le hd.le).symm]
    apply (Real.le_rpow_inv_iff_of_pos (mul_pos (div_pos hc hC) hd).le (abs_nonneg _) (sub_pos.mpr hp)).mp
    rw [show (c/C)*d i w = (c*d i w)/C by ring,div_le_iff₀ hC]
    simpa only [mul_comm C] using hh
  have hcell : @IsCompact Carpet topIn[θ] (gridCellInCarpet u) := by
    rw [hθ.topology_eq]
    exact isCompact_gridCellInCarpet u
  have hdist : distIn[θ] y z ≤ d i w := @Metric.dist_le_diam_of_mem Carpet _ _ _ pMetric[θ]
    (@IsCompact.isBounded Carpet pMetric[θ] _ hcell) hy hz
  have hhi := hHold i y (hsub hy) z (hsub hz)
  rw [hz₀] at hhi
  have hh' : |(F y).2-s| ≤ D*(d i w)^(p-1) := hhi.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (@dist_nonneg Carpet pMetric[θ] _ _) hdist (sub_pos.mpr hp).le) hD.le)
  rw [bankRestriction_physical a ha F s σ hBottom i w]
  change lo ≤ σ*(((F y).2-(F z).2)/(d i w)^(p-1)) ∧ σ*(((F y).2-(F z).2)/(d i w)^(p-1)) ≤ D
  rw [hz₀,← mul_div_assoc,← hAbs]
  exact ⟨(le_div_iff₀ hdp).mpr hlow,(div_le_iff₀ hdp).mpr hh'⟩

@[expose] noncomputable def intervalMirror (t : UnitInterval) : UnitInterval :=
  ⟨1-t.val,sub_nonneg.mpr t.property.2,sub_le_self _ t.property.1⟩

theorem intervalMirror_strictAnti : StrictAnti intervalMirror :=
  fun x y ht ↦ show 1-y.val < 1-x.val from sub_lt_sub_left (show x.val < y.val from ht) 1

theorem horizontalMirrorCarpet_modelBottom (t : UnitInterval) :
    horizontalMirrorCarpet (modelBottom t) = modelBottom (intervalMirror t) := by
  apply carpetCoordinates_injective
  rfl

theorem physical_bottom_parameter {k : ℕ} (u : Vertex k) (t : UnitInterval)
    (hu : gridIndex u 1 = 0) :
    ∃ r : UnitInterval, r.val = (t.val+gridIndex u 0)/3^k ∧ gridMapOnCarpet u (modelBottom t) = modelBottom r := by
  let z := gridMapOnCarpet u (modelBottom t)
  let r : UnitInterval := ⟨z.val 0,carpet_mem_unit z 0⟩
  refine ⟨r,?_,?_⟩
  · exact gridMap_apply u (modelBottom t).val 0
  · apply carpetCoordinates_injective
    have hy : z.val 1 = 0 := by
      change gridMap u (modelBottom t).val 1 = _
      rw [gridMap_apply,hu]
      rw [show (modelBottom t).val 1 = 0 from rfl,Nat.cast_zero,add_zero,zero_div]
    exact Prod.ext rfl hy

theorem physical_descendant_bottom_mono {n : ℕ} (a : Fin 2 → Vertex n) (F : Carpet → ℝ × ℝ)
    (i : Fin 2) (w : BottomAddress) {p d : ℝ} (hd : 0 < d) (o : Carpet) {ι : ℝ}
    (hι : ι = 1 ∧ StrictMono (Prod.fst ∘ F ∘ gridMapOnCarpet (a i) ∘ modelBottom) ∨
      ι = -1 ∧ StrictAnti (Prod.fst ∘ F ∘ gridMapOnCarpet (a i) ∘ modelBottom)) :
    ι = 1 ∧ StrictMono (Prod.fst ∘ normalizedProfileOnCell (bankPhysicalDescendant a i w) p d F o ∘ modelBottom) ∨
      ι = -1 ∧ StrictAnti (Prod.fst ∘ normalizedProfileOnCell (bankPhysicalDescendant a i w) p d F o ∘ modelBottom) := by
  let u := bankMirrorVertex i w.vertex
  let g (t : UnitInterval) := (F (gridMapOnCarpet (a i) (modelBottom t))).1
  have hu : gridIndex u 1 = 0 := (bankMirrorVertex_height i _).trans w.vertex_index.2
  have hh (t t' : UnitInterval) (htt' : t < t') :
      ∃ s s' : UnitInterval, s < s' ∧ gridMapOnCarpet u (modelBottom t) = modelBottom s ∧
        gridMapOnCarpet u (modelBottom t') = modelBottom s' := by
    obtain ⟨s,hs,hs'⟩ := physical_bottom_parameter u t hu
    obtain ⟨s',hs'',ht'⟩ := physical_bottom_parameter u t' hu
    refine ⟨s,s',?_,hs',ht'⟩
    change s.val < s'.val
    rw [hs,hs'']
    exact div_lt_div_of_pos_right (add_lt_add_left (show t.val < t'.val from htt') _) (by positivity)
  rcases hι with ⟨hι,h⟩ | ⟨hι,h⟩
  · refine Or.inl ⟨hι,fun t t' htt' ↦ ?_⟩
    obtain ⟨s,s',hss',hs,hs'⟩ := hh t t' htt'
    simp only [Function.comp_apply,normalizedProfileOnCell,bankPhysicalDescendant,gridMapOnCarpet_subcellVertex]
    change ((F (gridMapOnCarpet (a i) (gridMapOnCarpet u (modelBottom t)))).1-_)/d <
      ((F (gridMapOnCarpet (a i) (gridMapOnCarpet u (modelBottom t')))).1-_)/d
    rw [hs,hs']
    exact div_lt_div_of_pos_right (sub_lt_sub_right (h hss') _) hd
  · refine Or.inr ⟨hι,fun t t' htt' ↦ ?_⟩
    obtain ⟨s,s',hss',hs,hs'⟩ := hh t t' htt'
    simp only [Function.comp_apply,normalizedProfileOnCell,bankPhysicalDescendant,gridMapOnCarpet_subcellVertex]
    change ((F (gridMapOnCarpet (a i) (gridMapOnCarpet u (modelBottom t')))).1-_)/d <
      ((F (gridMapOnCarpet (a i) (gridMapOnCarpet u (modelBottom t)))).1-_)/d
    rw [hs,hs']
    exact div_lt_div_of_pos_right (sub_lt_sub_right (h hss') _) hd

theorem bankTransform_signed_bottom_mono {F : Carpet → ℝ × ℝ} {ι σ : ℝ}
    (hι : ι = 1 ∧ StrictMono (Prod.fst ∘ F ∘ modelBottom) ∨
      ι = -1 ∧ StrictAnti (Prod.fst ∘ F ∘ modelBottom)) (hσ : σ = 1 ∨ σ = -1) (i : Fin 2) :
    StrictMono (fun t : UnitInterval ↦ (σ*ι)*(bankTransform i σ F (modelBottom t)).1) := by
  have hh : StrictMono (fun t : UnitInterval ↦ ι*(F (modelBottom t)).1) := by
    rcases hι with ⟨rfl,h⟩ | ⟨rfl,h⟩
    · intro x y hxy
      simpa only [Function.comp_apply,one_mul] using h hxy
    · exact fun x y hxy ↦ by simpa only [Function.comp_apply,neg_one_mul] using neg_lt_neg (h hxy)
  have hs : σ*σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have he (v : ℝ) : σ*ι*(σ*v) = ι*v := by
    rw [show σ*ι*(σ*v) = (σ*σ)*(ι*v) by ring,hs,one_mul]
  by_cases hi : i = 0
  · simpa only [bankTransform,bankMirror,ite_eq_left hi,he] using hh
  · simp only [bankTransform,bankMirror,ite_eq_right hi,he,horizontalMirrorCarpet_modelBottom,mul_neg]
    exact fun x y hxy ↦ neg_lt_neg (hh (intervalMirror_strictAnti hxy))

theorem bankTransform_signed_endpoint_increment {F : Carpet → ℝ × ℝ} {ι σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) (i : Fin 2) :
    (σ*ι)*((bankTransform i σ F (bottomPoint 1)).1-(bankTransform i σ F (bottomPoint 0)).1) =
      ι*((F (bottomPoint 1)).1-(F (bottomPoint 0)).1) := by
  have hs : σ*σ = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have he (x y : ℝ) : σ*ι*(σ*x-σ*y) = ι*(x-y) := by
    rw [show σ*ι*(σ*x-σ*y) = (σ*σ)*(ι*(x-y)) by ring,hs,one_mul]
  have h0 : horizontalMirrorCarpet (bottomPoint 0) = bottomPoint 1 := by
    apply carpetCoordinates_injective
    rw [bottomPoint_zero,carpetCoordinates,bottomPoint_coords ⟨zero_le_one,le_rfl⟩]
    apply Prod.ext
    · change 1-(0:ℝ) = 1
      rw [sub_zero]
    · rfl
  have h1 := congrArg horizontalMirrorCarpet h0
  rw [horizontalMirrorCarpet_involutive _] at h1
  by_cases hi : i = 0
  · simp only [bankTransform,bankMirror,ite_eq_left hi,he]
  · simp only [bankTransform,bankMirror,ite_eq_right hi,h0,← h1,he,neg_sub_neg]

theorem strict_bottom_mono_of_light {F : Carpet → ℝ × ℝ} {ι : ℝ} (hι : ι = 1 ∨ ι = -1)
    (hmono : Monotone (fun t : UnitInterval ↦ ι*(F (modelBottom t)).1))
    (hlight : ∀ E, IsCompact E → IsPreconnected E → (∃ t : ℝ, ∀ x ∈ E, (F x).1 = t) → E.Subsingleton) :
    StrictMono (Prod.fst ∘ F ∘ modelBottom) ∨ StrictAnti (Prod.fst ∘ F ∘ modelBottom) := by
  have hstrict : StrictMono (fun t : UnitInterval ↦ ι*(F (modelBottom t)).1) := by
    intro x y hxy
    refine (hmono hxy.le).lt_of_ne (fun he ↦ ?_)
    let E := modelBottom '' {t : UnitInterval | t.val ∈ Icc x.val y.val}
    let : CompactSpace UnitInterval := isCompact_iff_compactSpace.mp isCompact_Icc
    have hE : IsCompact E := (isClosed_Icc.preimage continuous_subtypeVal).isCompact.image modelBottom_continuous
    have hEC : IsPreconnected E := modelBottom_image_interval_isPreconnected x.property.1 y.property.2
    have hflat : ∃ t : ℝ, ∀ z ∈ E, (F z).1 = t := by
      refine ⟨(F (modelBottom x)).1,?_⟩
      rintro _ ⟨t,ht,rfl⟩
      have h := le_antisymm ((hmono (show t ≤ y from ht.2)).trans_eq he.symm)
        (hmono (show x ≤ t from ht.1))
      exact mul_left_cancel₀ (by rcases hι with rfl | rfl <;> norm_num) h
    have hE₁ : modelBottom x ∈ E := ⟨x,⟨le_rfl,hxy.le⟩,rfl⟩
    have hE₂ : modelBottom y ∈ E := ⟨y,⟨hxy.le,le_rfl⟩,rfl⟩
    exact hxy.ne (modelBottom_injective (hlight E hE hEC hflat hE₁ hE₂))
  rcases hι with rfl | rfl
  · exact Or.inl (fun x y hxy ↦ by
      have h := hstrict hxy
      simpa only [Function.comp_apply,one_mul] using h)
  · exact Or.inr (fun x y hxy ↦ by
      have h := hstrict hxy
      simp only [neg_one_mul,neg_lt_neg_iff] at h
      exact h)

end AttainmentCarpet
