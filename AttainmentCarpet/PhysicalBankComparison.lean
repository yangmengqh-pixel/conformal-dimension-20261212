module

public import AttainmentCarpet.PhysicalBankProfiles
public import AttainmentCarpet.ReflectedModelSource
public import AttainmentCarpet.RestrictedModelEnergy

/-!
# Comparison for actual reflected and signed restrictions

The common fine depth is retained through reflection and sign reversal.
The bottom wedge labels are constant in either orientation.
-/

public section

open Set Filter Function
open scoped BigOperators

namespace AttainmentCarpet

theorem voltageEnergy_neg {n : ℕ} (p : ℝ) (u : Vertex n → ℝ) :
    voltageEnergy p (fun a ↦ -u a) = voltageEnergy p u := by
  apply Finset.sum_congr rfl
  intro e he
  rw [neg_sub_neg,abs_sub_comm]

namespace ModelTilingSource

variable {p : ℝ} {m : ℕ → ℕ} (W : ModelTilingSource p m)

theorem reflect_horizontally_energy (j : ℕ) :
    voltageEnergy p (W.reflect_horizontally.voltageLabel j) = voltageEnergy p (W.voltageLabel j) := by
  rw [show W.reflect_horizontally.voltageLabel j = fun u ↦ -W.voltageLabel j (horizontalMirror u) from
    funext (W.reflect_horizontally_voltageLabel j),voltageEnergy_neg,voltageEnergy_horizontalMirror]

theorem reflect_horizontally_bottom_constant (j : ℕ) {b : ℝ}
    (h : ∀ z : GridCorner (m j), z.val.2 = 0 → W.streamLabel j (Quot.mk _ z) = b)
    (z : GridCorner (m j)) (hz : z.val.2 = 0) :
    W.reflect_horizontally.streamLabel j (Quot.mk _ z) = b := by
  rw [reflect_horizontally_streamLabel]
  exact h (horizontalMirrorCorner z) hz

end ModelTilingSource

theorem bankTransform_one (i : Fin 2) (F : Carpet → ℝ × ℝ) (x : Carpet) :
    bankTransform i 1 F x = if i = 0 then F x else (-(F (horizontalMirrorCarpet x)).1,(F (horizontalMirrorCarpet x)).2) := by
  by_cases hi : i = 0 <;> simp [bankTransform,bankMirror,hi]

theorem bankTransform_neg_one (i : Fin 2) (F : Carpet → ℝ × ℝ) (x : Carpet) :
    bankTransform i (-1) F x = -bankTransform i 1 F x := by
  by_cases hi : i = 0
  · simp [bankTransform,hi]
    rfl
  · simp [bankTransform,hi]

theorem bank_comparison_of_sources {p κ : ℝ} (hp : 1 < p) (hp₂ : p < 2)
    (hκ : 0 < κ) (hcap : ∀ m > 0, κ ≤ oppositeColumnCapacity m p)
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hm₀ : ∀ j, 0 < m j)
    (W : Fin 2 → ModelTilingSource p m) (F : Fin 2 → Carpet → ℝ × ℝ)
    (hW : ∀ i, (W i).IncidentLimit (F i))
    (hF : ∀ i, Continuous (F i))
    (hfib : ∀ i z, {x : Carpet | F i x = z}.Finite)
    (hlight : ∀ i E, IsCompact E → IsPreconnected E → (∃ t : ℝ, ∀ x ∈ E, (F i x).1 = t) → E.Subsingleton)
    {C σ : ℝ} (hC : 0 ≤ C) (hσ : σ = 1 ∨ σ = -1)
    (hE : ∀ i j, voltageEnergy p ((W i).voltageLabel j) ≤ C)
    (hbot : ∀ i j, ∃ d : ℝ, ∀ z : GridCorner (m j), z.val.2 = 0 → (W i).streamLabel j (Quot.mk _ z) = d)
    (hpos : ∀ i x, 0 < x.val 1 → 0 < (bankTransform i σ (F i) x).2)
    (hzero : ∀ i x, x.val 1 = 0 → (bankTransform i σ (F i) x).2 = 0)
    (hmono : ∀ i, StrictMono (Prod.fst ∘ bankTransform i σ (F i) ∘ modelBottom) ∨
      StrictAnti (Prod.fst ∘ bankTransform i σ (F i) ∘ modelBottom)) :
    (∀ i, ModelComparisonChart (bankTransform i σ (F i))) ∧
      BankComparisonLaws p (fun i ↦ bankTransform i σ (F i)) := by
  let G i := bankTransform i 1 (F i)
  let V i := if i = 0 then W i else (W i).reflect_horizontally
  have C₀ (i : Fin 2) : ModelComparisonChart (F i) := ⟨hF i,hfib i,hlight i,fun d u ↦
    (W i).stream_constant_on_perimeter (hW i) hm (MissingBlock.center u.val) u.property⟩
  have hV (i : Fin 2) : (V i).IncidentLimit (G i) := by
    have hg : G i = (fun x ↦ if i = 0 then F i x else
        (-(F i (horizontalMirrorCarpet x)).1,(F i (horizontalMirrorCarpet x)).2)) := funext (bankTransform_one i (F i))
    rw [hg]
    by_cases hi : i = 0
    · simpa only [V,ite_eq_left hi] using hW i
    · simpa only [V,ite_eq_right hi] using (W i).reflect_horizontally_incidentLimit (hW i)
  have C₁ (i : Fin 2) : ModelComparisonChart (G i) := by
    have hg := funext (bankTransform_one i (F i))
    change ModelComparisonChart (bankTransform i 1 (F i))
    rw [hg]
    by_cases hi : i = 0
    · simpa only [ite_eq_left hi] using C₀ i
    · simpa only [ite_eq_right hi] using (C₀ i).reflected_of_source hm (W i) (hW i)
  have hVG (i : Fin 2) (j : ℕ) :
      (∑ e ∈ edges (m j), |(dualFaceGraph (m j)).increment ((V i).streamLabel j) e|^(p/(p-1))) ≤ C := by
    rw [(V i).stream_energy_eq_voltageEnergy hp j]
    by_cases hi : i = 0
    · simpa only [V,ite_eq_left hi] using hE i j
    · simpa only [V,ite_eq_right hi,ModelTilingSource.reflect_horizontally_energy] using hE i j
  have hb (i : Fin 2) (j : ℕ) : ∃ d : ℝ, ∀ z : GridCorner (m j), z.val.2 = 0 →
      (V i).streamLabel j (Quot.mk _ z) = d := by
    obtain ⟨d,hd⟩ := hbot i j
    refine ⟨d,fun z hz ↦ ?_⟩
    by_cases hi : i = 0
    · simp only [V,ite_eq_left hi,hd z hz]
    · simpa only [V,ite_eq_right hi] using (W i).reflect_horizontally_bottom_constant j hd z hz
  let T i := (V i).toTiling hp hm hm₀ (G i) (hV i)
  let D i j := (V i).compare (V j) hp hm hm₀ (G i) (G j) (hV i) (hV j)
      ⟨C,hC,Eventually.of_forall (fun n ↦ ⟨hVG i n,hVG j n⟩)⟩
  have hd (i j : Fin 2) (k : ℕ) : ∃ a b : ℝ, ∀ e ∈ (edges ((T i).m k)).filter
      (fun e ↦ e.2.val.2.val = 0),
      (T i).modelStreamLabel k (rightFace e) = a ∧ (D i j).stream k (rightFace e) = b := by
    obtain ⟨a,ha⟩ := hb i k
    obtain ⟨b,hb'⟩ := hb j k
    refine ⟨a,b,fun e he ↦ ?_⟩
    have hy := (Finset.mem_filter.mp he).2
    refine ⟨ha _ hy,?_⟩
    have heq : (D i j).stream k (rightFace e) = (V j).streamLabel k (rightFace e) :=
      ModelTilingSource.compare_stream ..
    exact heq.trans (hb' (rightCorner e) hy)
  have hslit (i : Fin 2) (t u v : ℝ) (huv : u < v)
      (hs : ∀ s ∈ Ioo u v, (t,s) ∈ G i '' gridCellInterior (cornerVertex 0)) :
      ∃ (d : ℕ) (w : Vertex d) (l r s : ℝ), G i '' (MissingBlock.center w.val).perimeter = Icc l r ×ˢ {s} ∧
        t ∈ Ioo l r ∧ s ∈ Ioo u v := by
    apply (C₁ i).vertical_segment_meets_slit (T i) _ huv hs
    intro d w
    obtain ⟨l,r,s,hlt,hImg,hMin,hMax,_⟩ := (V i).peripheral_profile (hV i) hp hm hm₀ (C₁ i).continuous
      (C₁ i).light_voltage (MissingBlock.center w.val) w.property
    exact ⟨l,r,s,hlt,hImg,hMin,hMax⟩
  rcases hσ with rfl | rfl
  · exact ⟨C₁,BankComparisonLaws.of_arrays hp hp₂ hκ hcap C₁ hslit hpos hzero hmono
      (fun i j _ ↦ ⟨T i,D i j,hd i j⟩)⟩
  · have he (i : Fin 2) : bankTransform i (-1) (F i) = (fun x ↦ -G i x) := funext (bankTransform_neg_one i (F i))
    simp only [he] at hpos hzero hmono ⊢
    let C₂ := fun i ↦ (C₁ i).negate
    refine ⟨C₂,BankComparisonLaws.of_arrays hp hp₂ hκ hcap C₂
      (fun i ↦ ModelComparisonChart.slit_negated (hslit i)) hpos hzero hmono ?_⟩
    intro i j _
    refine ⟨(T i).negate,(D i j).negate,fun k ↦ ?_⟩
    obtain ⟨a,b,h⟩ := hd i j k
    exact ⟨-a,-b,fun e he ↦ ⟨congrArg Neg.neg (h e he).1,congrArg Neg.neg (h e he).2⟩⟩

end AttainmentCarpet
