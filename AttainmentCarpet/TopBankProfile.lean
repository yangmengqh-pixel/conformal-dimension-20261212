module

public import AttainmentCarpet.TopBankArc
public import AttainmentCarpet.BankStreamSign
public import AttainmentCarpet.BankNormalizedHeight

/-!
# Selecting two adjacent cells in the quantitative bank region

A top arc avoids the endpoints of the slit. Both cells stay in a
small chart neighborhood of the arc, and their bottoms carry voltage
traces monotone in the same physical direction.
-/

public section

open Set Filter Function MeasureTheory
open scoped ENNReal

namespace AttainmentCarpet

local notation "dCarpet" => Subtype.metricSpace (p := fun x : Plane ↦ x ∈ carpet)
local notation "pMetric[" θ "]" => @MetricSpace.toPseudoMetricSpace Carpet θ
local notation "topIn[" θ "]" =>
  @UniformSpace.toTopologicalSpace Carpet (@PseudoMetricSpace.toUniformSpace Carpet pMetric[θ])
local notation "distIn[" θ "]" => @dist Carpet (@PseudoMetricSpace.toDist Carpet pMetric[θ])
local notation "infDistIn[" θ "]" => @Metric.infDist Carpet pMetric[θ]
local notation "ballIn[" θ "]" => @Metric.ball Carpet pMetric[θ]
local notation "borelIn[" θ "]" => @borel Carpet topIn[θ]

theorem exists_top_bank_profile_cells {θ : MetricSpace Carpet}
    (hθ : IsQuasisymmetricIdentity dCarpet θ) {p c L D : ℝ}
    (hp : 1 < p) (hc : 0 < c) (hL : 0 ≤ L) (hD : 0 ≤ D)
    {k : ℕ} (A : Vertex k) (U : Set Carpet) (hU : IsOpen U) (hAU : gridCellInCarpet A ⊆ U)
    (F : Carpet → ℝ × ℝ) (hF : ContinuousOn F U)
    (hHolder : ∀ x ∈ U, ∀ y ∈ U, |(F y).1-(F x).1| ≤ L*distIn[θ] y x ∧
      |(F y).2-(F x).2| ≤ D*distIn[θ] y x^(p-1))
    (hΩ : IsOpen (F '' gridCellInterior A))
    (hfib : ∀ x ∈ gridCellInterior A, ∀ y ∈ gridCellInCarpet A, F y = F x →
      y ∈ gridCellInterior A ∧ SamePeripheralClass x y)
    {l r s : ℝ} (hlr : l < r)
    (hImage : F '' (MissingBlock.center A.val).perimeter = Icc l r ×ˢ {s})
    (hMin : {x ∈ (MissingBlock.center A.val).perimeter | (F x).1 = l}.Subsingleton)
    (hMax : {x ∈ (MissingBlock.center A.val).perimeter | (F x).1 = r}.Subsingleton)
    (hThree : ∀ x ∈ (MissingBlock.center A.val).perimeter, ∀ y ∈ (MissingBlock.center A.val).perimeter,
      ∀ z ∈ (MissingBlock.center A.val).perimeter, (F x).1 = (F y).1 → (F x).1 = (F z).1 →
      x = y ∨ x = z ∨ y = z) :
    letI : MeasurableSpace Carpet := borelIn[dCarpet]
    ∀ (μ : Measure Carpet),
    (∀ x r, 0 < r → r ≤ 1 → ENNReal.ofReal (c*r^p) ≤ μ (ballIn[θ] x r)) →
    (∀ (E : Set Carpet), IsCompact E → E ⊆ U → ∀ u v l h : ℝ,
      (∀ x ∈ E, F x ∈ Icc u v ×ˢ Icc l h) → μ E ≤ volume (Icc u v ×ˢ Icc l h)) →
    ∃ (n : ℕ) (hn : k+1 ≤ n) (u v : Vertex n) (C σ : ℝ),
      0 < C ∧ (σ = 1 ∨ σ = -1) ∧
      (MissingBlock.center A.val).TopBankCell hn u ∧ (MissingBlock.center A.val).TopBankCell hn v ∧
      gridIndex v 0 = gridIndex u 0+1 ∧ gridIndex v 1 = gridIndex u 1 ∧
      gridCellInCarpet u ∪ gridCellInCarpet v ⊆ gridCellInterior A ∧
      (∀ x ∈ gridCellInCarpet u ∪ gridCellInCarpet v,
        infDistIn[θ] x (MissingBlock.center A.val).perimeter ≤ C*|(F x).2-s|^(p-1)⁻¹) ∧
      (∀ x ∈ (gridCellInCarpet u ∪ gridCellInCarpet v) \ (MissingBlock.center A.val).perimeter, 0 < σ*((F x).2-s)) ∧
      let f (a : Vertex n) (t : UnitInterval) := (F (gridMapOnCarpet a (modelBottom t))).1
      (StrictMono (f u) ∧ StrictMono (f v)) ∨ (StrictAnti (f u) ∧ StrictAnti (f v)) := by
  let : MeasurableSpace Carpet := borelIn[dCarpet]
  intro μ hreg harea
  let B := MissingBlock.center A.val
  have hB : B.Valid := A.property
  have hBW : B.bounds.width = 1 := rfl
  let P := B.perimeter
  let O := gridCellInterior A
  have hPO : P ⊆ O := MissingBlock.center_perimeter_subset_parent_interior A
  have hPU := hPO.trans ((gridCellInterior_subset A).trans hAU)
  have hVal (x : Carpet) (hx : x ∈ P) : F x ∈ Icc l r ×ˢ ({s} : Set ℝ) := hImage ▸ mem_image_of_mem F hx
  have hSper (x : Carpet) (hx : x ∈ P) : (F x).2 = s := (hVal x hx).2
  have hUimg : (Prod.fst ∘ F) '' P = Icc l r := by
    change (fun x ↦ (F x).1) '' P = Icc l r
    rw [← image_image (g := Prod.fst) (f := F),show F '' P = Icc l r ×ˢ {s} from hImage]
    ext t
    constructor
    · rintro ⟨z,hz,rfl⟩
      exact hz.1
    · intro ht
      exact ⟨(t,s),⟨ht,rfl⟩,rfl⟩
  obtain ⟨a,b,ha,hab,hb,hArc,hMono⟩ := exists_top_bank_phase_interval A (Prod.fst ∘ F) (hF.fst.mono hPU)
    hlr hUimg hMin hMax hThree
  let w := (a+b)/2
  have hw : w ∈ Ioo a b := ⟨by dsimp [w]; linarith only [hab],by dsimp [w]; linarith only [hab]⟩
  let t : UnitInterval := ⟨3-w,⟨by linarith only [hw.2,hb],by linarith only [hw.1,ha]⟩⟩
  have ht : t.val < 1 := by change 3-w < 1; linarith only [ha,hw.1]
  let x₀ := gridMapOnCarpet (topMiddleChild A) (modelBottom t)
  have hwF : x₀ = B.perimeterPoint A.property ⟨w,⟨by linarith only [ha,hw.1],by linarith only [hb,hw.2]⟩⟩ := by
    change gridMapOnCarpet (topMiddleChild A) (modelBottom t) = B.perimeterPoint hB _
    rw [topMiddleChild_modelBottom_eq_perimeterPoint]
    congr 1
    apply Subtype.ext
    change 3-(3-w) = w
    ring
  have hxP : x₀ ∈ P := hwF.symm ▸ B.perimeterPoint_mem A.property _
  have hxF := hArc ⟨w,⟨by linarith only [ha,hw.1],by linarith only [hb,hw.2]⟩⟩ (Ioo_subset_Icc_self hw)
  change (F (B.perimeterPoint A.property _)).1 ∈ Ioo l r at hxF
  rw [← hwF] at hxF
  let l' := (l+(F x₀).1)/2
  let r' := ((F x₀).1+r)/2
  have hl' : l < l' ∧ l' < (F x₀).1 := ⟨by dsimp [l']; linarith only [hxF.1],by dsimp [l']; linarith only [hxF.1]⟩
  have hr' : (F x₀).1 < r' ∧ r' < r := ⟨by dsimp [r']; linarith only [hxF.2],by dsimp [r']; linarith only [hxF.2]⟩
  obtain ⟨C,hC,δ,hδ,hbank⟩ := exists_peripheral_bank_distance_bounds hθ hp hc hL hD A U hU hAU F hF
    hHolder hΩ hfib (hl'.2.trans hr'.1).le hSper
    ((prod_mono (Icc_subset_Icc hl'.1.le hr'.2.le) Subset.rfl).trans hImage.ge) μ hreg harea
  let phase (x : Carpet) := 3-((3:ℝ)^(k+1)*x.val 0-(B.bounds.x:ℝ))
  have hphase : Continuous phase := continuous_const.sub ((continuous_const.mul
    ((PiLp.continuous_apply 2 _ 0).comp continuous_subtypeVal)).sub continuous_const)
  let V := (O ∩ F ⁻¹' (Ioo l' r' ×ˢ Ioo (s-δ) (s+δ))) ∩ phase ⁻¹' Ioo a b
  have hO : IsOpen O := isOpen_gridCellInterior _
  have hV : IsOpen V := ((hF.mono ((gridCellInterior_subset _).trans hAU)).isOpen_inter_preimage hO
    (isOpen_Ioo.prod isOpen_Ioo)).inter (isOpen_Ioo.preimage hphase)
  have phase_on_top (x : Carpet) (q : Icc (0:ℝ) 4) (hq : q.val ∈ Icc (2:ℝ) 3)
      (hx : x = B.perimeterPoint A.property q) : phase x = q.val := by
    have hh := (B.perimeterPoint_top_coords A.property q hq).1
    rw [hBW,Nat.cast_one] at hh
    dsimp only [phase]
    rw [hx,hh,mul_div_cancel₀ _ (show (3:ℝ)^(k+1) ≠ 0 by positivity)]
    ring
  have hxP' : phase x₀ = w := phase_on_top x₀ _
    ⟨by linarith only [ha,hw.1],by linarith only [hb,hw.2]⟩ hwF
  have hxV : x₀ ∈ V := ⟨⟨hPO hxP,⟨⟨hl'.2,hr'.1⟩,by
    rw [hSper x₀ hxP]; exact ⟨sub_lt_self _ hδ,lt_add_of_pos_right _ hδ⟩⟩⟩,by
      change phase x₀ ∈ Ioo a b
      rwa [hxP']⟩
  obtain ⟨n,hn,u,v,hu,hv,huv₀,huv₁,huV,hvV⟩ := exists_adjacent_top_bank_cells A t ht hV hxV
  have hUV : gridCellInCarpet u ∪ gridCellInCarpet v ⊆ V := union_subset huV hvV
  have hNear (x : Carpet) (hx : x ∈ gridCellInCarpet u ∪ gridCellInCarpet v) :
      infDistIn[θ] x P ≤ C*|(F x).2-s|^(p-1)⁻¹ := by
    have hxV' := hUV hx
    have hf' : F x ∈ Ioo l' r' ×ˢ Ioo (s-δ) (s+δ) := hxV'.1.2
    exact (hbank x (gridCellInterior_subset A hxV'.1.1) (Ioo_subset_Icc_self hf'.1)
      (abs_le.mpr ⟨by linarith only [hf'.2.1],by linarith only [hf'.2.2]⟩)).1
  have hne (x : Carpet) (hx : x ∈ (gridCellInCarpet u ∪ gridCellInCarpet v) \ P) : (F x).2 ≠ s := by
    intro he
    have hzChart : F x ∈ Icc l r ×ˢ {s} := ⟨
      ⟨hl'.1.le.trans (hUV hx.1).1.2.1.1.le, (hUV hx.1).1.2.1.2.le.trans hr'.2.le⟩,he⟩
    obtain ⟨z,hz,hzF⟩ := hImage.symm ▸ hzChart
    rcases (hfib z (hPO hz) x (gridCellInterior_subset A (hUV hx.1).1.1) hzF.symm).2 with h | ⟨d,w,hzW,hxW⟩
    · exact hx.2 (h ▸ hz)
    · have hPW := MissingBlock.perimeter_eq_of_common_point hB (show (MissingBlock.center w.val).Valid from w.property) hz hzW
      exact hx.2 (show x ∈ B.perimeter by rw [hPW]; exact hxW)
  obtain ⟨σ,hσ,hSign⟩ := exists_sign_on_adjacent_top_bank_cells hu hv huv₀ huv₁
    (Prod.snd ∘ F) s (hF.snd.mono (fun x hx ↦ hAU (gridCellInterior_subset A (hUV hx).1.1))) hne
  refine ⟨n,hn,u,v,C,σ,hC,hσ,hu,hv,huv₀,huv₁,fun x hx ↦ (hUV hx).1.1,hNear,hSign,?_⟩
  have fmono (q : Vertex n) (hq : B.TopBankCell hn q) (hqV : gridCellInCarpet q ⊆ V)
      (i : UnitInterval) :
      let y := gridMapOnCarpet q (modelBottom i)
      ∃ t : Icc (0:ℝ) 4, t.val = phase y ∧ t.val ∈ Ioo a b ∧ y = B.perimeterPoint A.property t := by
    intro y
    have hy : y ∈ gridCellInCarpet q := range_gridMapOnCarpet q ▸ mem_range_self _
    have ht : phase y ∈ Ioo a b := (hqV hy).2
    have hyP : y ∈ P := hq.image_bottom_subset_perimeter (modelBottom i) rfl
    let t : Icc (0:ℝ) 4 := ⟨phase y,⟨by linarith only [ha,ht.1],by linarith only [hb,ht.2]⟩⟩
    refine ⟨t,rfl,ht,Subtype.ext ?_⟩
    have hc' := B.perimeterPoint_top_coords A.property t ⟨ha.le.trans ht.1.le,ht.2.le.trans hb.le⟩
    apply PiLp.ext
    intro j
    have hp₃ : (0:ℝ) < 3^(k+1) := by positivity
    fin_cases j
    · change y.val 0 = (B.perimeterPoint A.property t).val 0
      rw [hc'.1]
      apply (eq_div_iff hp₃.ne').mpr
      rw [hBW,Nat.cast_one]
      change y.val 0*(3:ℝ)^(k+1) = (B.bounds.x:ℝ)+1*(3-phase y)
      dsimp [phase]
      ring
    · change y.val 1 = (B.perimeterPoint A.property t).val 1
      rw [hc'.2]
      apply (eq_div_iff hp₃.ne').mpr
      have hyb : (3:ℝ)^n*y.val 1 = (gridIndex q 1 : ℝ) := by
        change (3:ℝ)^n*gridMap q (modelBottom i).val 1 = _
        rw [gridMap_apply,mul_div_cancel₀ _ (show (3:ℝ)^n ≠ 0 by positivity)]
        exact zero_add _
      have h'y := hq.2.2
      have hN := Nat.add_sub_of_le hn
      have h'y' : (gridIndex q 1 : ℝ) = (3:ℝ)^(n-(k+1))*((B.bounds.y:ℝ)+B.bounds.width) := by
        rw [B.refineTo_bounds hn] at h'y
        rw [mul_add]
        exact_mod_cast h'y
      have hpow : (3:ℝ)^n = (3:ℝ)^(k+1)*(3:ℝ)^(n-(k+1)) := by
        nth_rw 1 [← hN]
        rw [pow_add]
      rw [hpow,h'y',mul_comm ((3:ℝ)^(k+1)),mul_assoc] at hyb
      exact (mul_comm _ _).trans (mul_left_cancel₀ (show (3:ℝ)^(n-(k+1)) ≠ 0 by positivity) hyb)
  have phaseAntitone (q : Vertex n) : StrictAnti (fun i : UnitInterval ↦
      phase (gridMapOnCarpet q (modelBottom i))) := by
    intro i j hij
    change (i.val : ℝ) < j.val at hij
    have h₃ : (0:ℝ) < 3^n := by positivity
    have h := div_lt_div_of_pos_right (add_lt_add_left hij (gridIndex q 0 : ℝ)) h₃
    change phase (gridMapOnCarpet q (modelBottom j)) < phase (gridMapOnCarpet q (modelBottom i))
    change 3-((3:ℝ)^(k+1)*gridMap q (modelBottom j).val 0-(B.bounds.x:ℝ)) <
      3-((3:ℝ)^(k+1)*gridMap q (modelBottom i).val 0-(B.bounds.x:ℝ))
    rw [gridMap_apply,gridMap_apply]
    have hh := mul_lt_mul_of_pos_left h (show (0:ℝ) < 3^(k+1) by positivity)
    change ((3:ℝ)^(k+1))*((i.val+gridIndex q 0)/3^n) <
      ((3:ℝ)^(k+1))*((j.val+gridIndex q 0)/3^n) at hh
    change 3-((3:ℝ)^(k+1)*((j.val+gridIndex q 0)/3^n)-(B.bounds.x:ℝ)) <
      3-((3:ℝ)^(k+1)*((i.val+gridIndex q 0)/3^n)-(B.bounds.x:ℝ))
    linarith only [hh]
  have hPair (q : Vertex n) (hq : B.TopBankCell hn q) (hqV : gridCellInCarpet q ⊆ V)
      (i j : UnitInterval) (hij : i < j) :
      ∃ s t : Icc (0:ℝ) 4, s.val ∈ Ioo a b ∧ t.val ∈ Ioo a b ∧ t < s ∧
        gridMapOnCarpet q (modelBottom i) = B.perimeterPoint A.property s ∧
        gridMapOnCarpet q (modelBottom j) = B.perimeterPoint A.property t := by
    obtain ⟨s,hsφ,hs,hsY⟩ := fmono q hq hqV i
    obtain ⟨t,htφ,ht,htY⟩ := fmono q hq hqV j
    exact ⟨s,t,hs,ht,show t.val < s.val by rw [htφ,hsφ]; exact phaseAntitone q hij,hsY,htY⟩
  rcases hMono with h | h
  · right
    have hq (q : Vertex n) (hq : B.TopBankCell hn q) (hqV : gridCellInCarpet q ⊆ V) :
        StrictAnti (fun t : UnitInterval ↦ (F (gridMapOnCarpet q (modelBottom t))).1) := by
      intro i j hij
      obtain ⟨s,t,hs,ht,hts,hsY,htY⟩ := hPair q hq hqV i j hij
      dsimp only
      rw [hsY,htY]
      exact h ht hs hts
    exact ⟨hq u hu huV,hq v hv hvV⟩
  · left
    have hq (q : Vertex n) (hq : B.TopBankCell hn q) (hqV : gridCellInCarpet q ⊆ V) :
        StrictMono (fun t : UnitInterval ↦ (F (gridMapOnCarpet q (modelBottom t))).1) := by
      intro i j hij
      obtain ⟨s,t,hs,ht,hts,hsY,htY⟩ := hPair q hq hqV i j hij
      dsimp only
      rw [hsY,htY]
      exact h ht hs hts
    exact ⟨hq u hu huV,hq v hv hvV⟩

end AttainmentCarpet
