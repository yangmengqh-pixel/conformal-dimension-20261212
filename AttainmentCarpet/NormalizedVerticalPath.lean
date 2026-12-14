module

public import AttainmentCarpet.RescaledTiling
public import AttainmentCarpet.VerticalPathOrder

/-!
# A vertical slice in normalized coordinates

The same whole-network edges and face incidences survive separate positive
affine rescalings of the two axes.
-/

public section

open Set

namespace AttainmentCarpet

theorem TileCoordinates.exists_normalized_vertical_path_order {n : ℕ} (P : TileCoordinates)
    (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc 0 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 < S 0 (3^n))
    (hleft : MonotoneOn (S 0) (Iic (3^n))) (hright : MonotoneOn (S (3^n)) (Iic (3^n)))
    {t : ℝ} (ht : t ∈ Ioo ((0-P.voltageCenter)/P.voltageScale) ((1-P.voltageCenter)/P.voltageScale))
    (hreg : ∀ a, t ≠ (h a-P.voltageCenter)/P.voltageScale) :
    let s (f : GridFace n) := (hS.faceValues f-P.streamCenter)/P.streamScale
    let u (a : Vertex n) := (h a-P.voltageCenter)/P.voltageScale
    ∃ (N : ℕ) (f : ℕ → GridFace n) (e : Fin N ↪ ↥(edges n)),
      s (f 0) = (S 0 0-P.streamCenter)/P.streamScale ∧
      s (f N) = (S 0 (3^n)-P.streamCenter)/P.streamScale ∧
      ∀ i : Fin N,
        s (f i.val) < s (f (i.val+1)) ∧
        ({leftFace (e i).val,rightFace (e i).val} : Set (GridFace n)) = {f i.val,f (i.val+1)} ∧
        t ∈ Ioo (min (u (e i).val.1) (u (e i).val.2)) (max (u (e i).val.1) (u (e i).val.2)) ∧
        ∀ v : ℝ, P.original (t,v) ∈ edgeTile h hS.faceValues (e i).val ↔
          v ∈ Icc (s (f i.val)) (s (f (i.val+1))) := by
  dsimp only
  let t₀ := P.voltageScale*t+P.voltageCenter
  have hr₀ (a : Vertex n) : t₀ ≠ h a := by
    intro he
    apply hreg a
    apply (eq_div_iff P.voltageScale_pos.ne').mpr
    dsimp only [t₀] at he
    linarith only [he]
  obtain ⟨hl,hu⟩ := ht
  rw [div_lt_iff₀ P.voltageScale_pos] at hl
  rw [lt_div_iff₀ P.voltageScale_pos] at hu
  have ht₀ : t₀ ∈ Ico (0:ℝ) 1 := by
    change 0 ≤ P.voltageScale*t+P.voltageCenter ∧ P.voltageScale*t+P.voltageCenter < 1
    constructor <;> linarith only [hl,hu]
  obtain ⟨N,f,e,hf₀,hfN,hpath⟩ := exists_vertical_path_order hn hp hh hrange hS hheight hleft hright ht₀ hr₀
  refine ⟨N,f,e,by rw [hf₀],by rw [hfN],?_⟩
  intro i
  obtain ⟨hinc,hpair,hcross,htile⟩ := hpath i
  let g (v : ℝ) := (v-P.voltageCenter)/P.voltageScale
  have hmono : Monotone g := fun a b hab ↦ div_le_div_of_nonneg_right
    (sub_le_sub_right hab _) P.voltageScale_pos.le
  refine ⟨div_lt_div_of_pos_right (sub_lt_sub_right hinc _) P.streamScale_pos,hpair,?_,?_⟩
  · change min (g _) (g _) < t ∧ t < max (g _) (g _)
    rw [← hmono.map_min,← hmono.map_max]
    dsimp only [g]
    rw [div_lt_iff₀ P.voltageScale_pos,lt_div_iff₀ P.voltageScale_pos]
    have h₀ := hcross.1
    have h₁ := hcross.2
    dsimp only [t₀] at h₀ h₁
    constructor <;> linarith only [h₀,h₁]
  · intro v
    change (t₀,P.streamScale*v+P.streamCenter) ∈ _ ↔ _
    rw [htile]
    simp only [mem_Icc,div_le_iff₀ P.streamScale_pos,le_div_iff₀ P.streamScale_pos]
    constructor <;> intro h <;> exact ⟨by linarith only [h.1],by linarith only [h.2]⟩

end AttainmentCarpet
