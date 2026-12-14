module

public import AttainmentCarpet.PeripheralParametrization
public import AttainmentCarpet.RestrictedRingVoltage
public import AttainmentCarpet.ContinuousCycle

/-!
# No alternating four voltages on a limiting hole perimeter

The ring samples preserve order. Four strictly alternating limit
values would force three crossings of one original voltage level.
-/

public section

open Set Filter

namespace AttainmentCarpet

private theorem level_le_iff_of_normalized_approx {y f u c t : ℝ} (ht : 0 < t)
    (h : |(y-c)/t-f| < |f-u|) : y ≤ t*u+c ↔ f < u := by
  have he : y ≤ t*u+c ↔ (y-c)/t ≤ u := by
    rw [div_le_iff₀ ht,mul_comm u t]
    exact (sub_le_iff_le_add).symm
  rw [he]
  rcases lt_or_ge f u with hlt | hge
  · rw [abs_of_neg (sub_neg.mpr hlt)] at h
    have h' := (abs_lt.mp h).2
    exact iff_of_true (by linarith only [h']) hlt
  · rw [abs_of_nonneg (sub_nonneg.mpr hge)] at h
    have h' := (abs_lt.mp h).1
    exact iff_of_false (by linarith only [h']) (not_lt_of_ge hge)

theorem MissingBlock.noAlternatingFour_of_restricted_voltage_limit {n : ℕ} (B : MissingBlock n)
    (hB : B.Valid) {K : Set Carpet} (hBK : B.perimeter ⊆ K) (U : K → ℝ)
    (f : ℝ → ℝ) (hf : ∀ r : Icc (0 : ℝ) 4, f r = U ⟨B.perimeterPoint hB r,hBK (B.perimeterPoint_mem hB r)⟩)
    {p : ℝ} (hp : 1 < p) (k m : ℕ → ℕ) (A : ∀ j, Vertex (k j))
    (H : ∀ j, Vertex (k j + m j) → ℝ) (S : ℕ → ℕ → ℕ → ℝ) (c t : ℕ → ℝ)
    (ht : ∀ j, 0 < t j) (hm : Tendsto m atTop atTop)
    (hwhole : ∀ j, 0 < k j+m j ∧ HasElectrodeValues (H j) ∧ (∀ b, H j b ∈ Icc 0 1) ∧
      IsGridStream (fun e ↦ signedPower p (H j e.2 - H j e.1)) (S j) ∧ S j 0 0 ≤ S j 0 (3^(k j+m j)))
    (hconv : ∀ ε > (0 : ℝ), ∀ᶠ j in atTop, ∀ (x : K) (u : Vertex (m j)), x.val ∈ gridCellInCarpet u →
      |(H j (subcellVertex (A j) u) - c j) / t j - U x| < ε) :
    NoAlternatingFour f (Icc 0 4) := by
  classical
  unfold NoAlternatingFour
  intro r₀ r₁ r₂ r₃ hr₀ hr₁ hr₂ hr₃ h₀₁ h₁₂ h₂₃ u hAlt
  obtain ⟨h₀,h₁,h₂,h₃⟩ : f r₀ ≠ u ∧ f r₁ ≠ u ∧ f r₂ ≠ u ∧ f r₃ ≠ u := by
    rcases hAlt with h | h
    · exact ⟨h.1.ne,h.2.1.ne',h.2.2.1.ne,h.2.2.2.ne'⟩
    · exact ⟨h.1.ne',h.2.1.ne,h.2.2.1.ne',h.2.2.2.ne⟩
  let ε := min |f r₀-u| (min |f r₁-u| (min |f r₂-u| |f r₃-u|))
  have hε : 0 < ε := lt_min (abs_pos.mpr (sub_ne_zero.mpr h₀))
    (lt_min (abs_pos.mpr (sub_ne_zero.mpr h₁)) (lt_min (abs_pos.mpr (sub_ne_zero.mpr h₂))
      (abs_pos.mpr (sub_ne_zero.mpr h₃))))
  obtain ⟨j,hj,hnear⟩ := ((hm.eventually (eventually_ge_atTop n)).and (hconv ε hε)).exists
  let D := B.refineTo hj
  have hD := B.refineTo_valid hB hj
  let start : Fin D.ringLength := ⟨0,D.ringLength_pos⟩
  let F := D.ringVoltage hD (H j ∘ subcellVertex (A j)) start
  let I := D.perimeterRingIndex
  let level := t j*u+c j
  have hrange (r : ℝ) : F (I r) ∈ Icc 0 1 := (hwhole j).2.2.1 _
  have hsample (r : ℝ) (hr : r ∈ Icc 0 4) (hgap : ε ≤ |f r-u|) :
      F (I r) ≤ level ↔ f r < u := by
    let e := D.ringVertex hD (I r) (D.perimeterRingIndex_lt hr).le
    let x := B.perimeterPoint hB ⟨r,hr⟩
    have hxe : x ∈ gridCellInCarpet e := by
      change x.val ∈ gridCell e
      rw [B.perimeterPoint_val,← B.refineTo_perimeterLoop hj]
      exact D.perimeterLoop_mem_ringCell hD hr
    have he : F (I r) = H j (subcellVertex (A j) e) := by
      unfold F MissingBlock.ringVoltage
      dsimp only [start,Function.comp_apply]
      congr 2
      apply gridPosition_injective
      exact congrArg D.ringPosition (by rw [Nat.zero_add,Nat.mod_eq_of_lt (D.perimeterRingIndex_lt hr)])
    have hU : f r = U ⟨x,hBK (B.perimeterPoint_mem hB ⟨r,hr⟩)⟩ := hf ⟨r,hr⟩
    have hass := (hnear ⟨x,hBK (B.perimeterPoint_mem hB ⟨r,hr⟩)⟩ e hxe).trans_le hgap
    rw [← hU,← he] at hass
    exact level_le_iff_of_normalized_approx (ht j) hass
  have hε₀ : ε ≤ |f r₀-u| := min_le_left _ _
  have hε₁ : ε ≤ |f r₁-u| := (min_le_right _ _).trans (min_le_left _ _)
  have hε₂ : ε ≤ |f r₂-u| := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hε₃ : ε ≤ |f r₃-u| := (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  have ha := hsample r₀ hr₀ hε₀
  have hb := hsample r₁ hr₁ hε₁
  have hc := hsample r₂ hr₂ hε₂
  have hd := hsample r₃ hr₃ hε₃
  have hlevel : level ∈ Ico (0 : ℝ) 1 := by
    rcases hAlt with hx | hx
    · exact ⟨(hrange r₀).1.trans (ha.mpr hx.1),
        (lt_of_not_ge (fun h ↦ hx.2.1.not_gt (hb.mp h))).trans_le (hrange r₁).2⟩
    · exact ⟨(hrange r₁).1.trans (hb.mpr hx.2.1),
        (lt_of_not_ge (fun h ↦ hx.1.not_gt (ha.mp h))).trans_le (hrange r₀).2⟩
  have ⟨hn,hh,_,hS,hheight⟩ := hwhole j
  have hcard := D.card_subcellRingCrossings_le_two hn hp (A j) hh hS hheight hD start hlevel
  have hmono := D.monotoneOn_perimeterRingIndex
  apply not_three_sequenceCrossings (hmono hr₀ hr₁ h₀₁) (hmono hr₁ hr₂ h₁₂) (hmono hr₂ hr₃ h₂₃)
    (D.perimeterRingIndex_lt hr₃).le hcard
  · rw [ha,hb]
    rcases hAlt with hx | hx
    · exact fun h ↦ hx.2.1.not_gt (h.mp hx.1)
    · exact fun h ↦ hx.1.not_gt (h.mpr hx.2.1)
  · rw [hb,hc]
    rcases hAlt with hx | hx
    · exact fun h ↦ hx.2.1.not_gt (h.mpr hx.2.2.1)
    · exact fun h ↦ hx.2.2.1.not_gt (h.mp hx.2.1)
  · rw [hc,hd]
    rcases hAlt with hx | hx
    · exact fun h ↦ hx.2.2.2.not_gt (h.mp hx.2.2.1)
    · exact fun h ↦ hx.2.2.1.not_gt (h.mpr hx.2.2.2)

end AttainmentCarpet
