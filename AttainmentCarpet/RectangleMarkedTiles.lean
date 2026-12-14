module

public import AttainmentCarpet.PointTiles

/-!
# Connected marked tiles on a closed rectangle

Two classes of marked edges would give a separation of the target set.
The point-tile result prevents their closed unions from meeting inside
that set, including on the sides of a degenerate rectangle.
-/

public section

open Set Relation

namespace AttainmentCarpet

theorem marked_tiles_connected_on_preconnected_set {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc 0 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 < S 0 (3 ^ n))
    (hleft : MonotoneOn (S 0) (Iic (3 ^ n))) (hright : MonotoneOn (S (3 ^ n)) (Iic (3 ^ n)))
    {Q : Set (ℝ × ℝ)} (hQ : Q ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (S 0 0) (S 0 (3 ^ n)))
    (hConn : IsPreconnected Q) {e g : Vertex n × Vertex n}
    (he : TileMarked h hS.faceValues Q e) (hg : TileMarked h hS.faceValues Q g) :
    let P := TileMarked h hS.faceValues Q
    ReflTransGen (fun a b ↦ P a ∧ P b ∧ TileEdgeLink a b) e g := by
  classical
  let T := edgeTile h hS.faceValues
  let P := TileMarked h hS.faceValues Q
  let R (a b : Vertex n × Vertex n) := P a ∧ P b ∧ TileEdgeLink a b
  let Reach (f : Vertex n × Vertex n) := ReflTransGen R e f
  change Reach g
  by_contra hNo
  let a := (edges n).filter Reach
  let b := (edges n).filter (fun f ↦ ¬ Reach f)
  let A := ⋃ f ∈ a, T f
  let B := ⋃ f ∈ b, T f
  have hA : IsClosed A :=
    isClosed_biUnion_finset (fun f _ ↦ (isCompact_edgeTile h hS.faceValues f).isClosed)
  have hB : IsClosed B :=
    isClosed_biUnion_finset (fun f _ ↦ (isCompact_edgeTile h hS.faceValues f).isClosed)
  have hsplit : Q ⊆ A ∪ B := by
    intro z hz
    have hz' := hQ hz
    rw [← edgeTiles_cover hn hp hh hrange hS hheight hleft hright] at hz'
    obtain ⟨f,hf,hzf⟩ := mem_iUnion₂.mp hz'
    by_cases hR : Reach f
    · exact Or.inl (mem_iUnion₂.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,hR⟩,hzf⟩)
    · exact Or.inr (mem_iUnion₂.mpr ⟨f,Finset.mem_filter.mpr ⟨hf,hR⟩,hzf⟩)
  have hDis (z : ℝ × ℝ) (hz : z ∈ Q) (ha : z ∈ A) (hb : z ∈ B) : False := by
    obtain ⟨f,hf,hzf⟩ := mem_iUnion₂.mp ha
    obtain ⟨i,hi,hzi⟩ := mem_iUnion₂.mp hb
    obtain ⟨hf₁,hfR⟩ := Finset.mem_filter.mp hf
    obtain ⟨hi₁,hiR⟩ := Finset.mem_filter.mp hi
    have hPoint := tiles_at_point_connected hn hp hh hrange hS hheight hleft hright hf₁ hi₁ hzf hzi
    have hP (v : Vertex n × Vertex n) (hv : TileMarked h hS.faceValues {z} v) : P v := by
      obtain ⟨hv₁,⟨x,hx,hxP⟩⟩ := hv
      have heq : x = z := hxP
      subst x
      exact ⟨hv₁,z,hx,hz⟩
    exact hiR (hfR.trans (ReflTransGen.mono (fun _ _ h ↦ ⟨hP _ h.1,hP _ h.2.1,h.2.2⟩) f i hPoint))
  obtain ⟨z,hze,hz⟩ := he.2
  obtain ⟨w,hwg,hw⟩ := hg.2
  have hzA : z ∈ A := mem_iUnion₂.mpr ⟨e,Finset.mem_filter.mpr ⟨he.1,.refl⟩,hze⟩
  have hwB : w ∈ B := mem_iUnion₂.mpr ⟨g,Finset.mem_filter.mpr ⟨hg.1,hNo⟩,hwg⟩
  have hc : Q ⊆ Bᶜ ∪ Aᶜ := by
    intro z hz
    rcases hsplit hz with ha | hb
    · exact Or.inl (hDis z hz ha)
    · exact Or.inr (fun ha ↦ hDis z hz ha hb)
  obtain ⟨v,hv,hvB,hvA⟩ := hConn Bᶜ Aᶜ hB.isOpen_compl hA.isOpen_compl hc
    ⟨z,hz,hDis z hz hzA⟩ ⟨w,hw,fun hwA ↦ hDis w hw hwA hwB⟩
  exact (hsplit hv).elim hvA hvB

theorem closed_rectangle_marked_tiles_connected {n : ℕ} (hn : 0 < n) {p : ℝ} (hp : 1 < p)
    {h : Vertex n → ℝ} (hh : HasElectrodeValues h) (hrange : ∀ a, h a ∈ Icc 0 1)
    {S : ℕ → ℕ → ℝ} (hS : IsGridStream (fun e ↦ signedPower p (h e.2 - h e.1)) S)
    (hheight : S 0 0 < S 0 (3 ^ n))
    (hleft : MonotoneOn (S 0) (Iic (3 ^ n))) (hright : MonotoneOn (S (3 ^ n)) (Iic (3 ^ n)))
    {a b c d : ℝ} (hQ : Icc a b ×ˢ Icc c d ⊆ Icc (0 : ℝ) 1 ×ˢ Icc (S 0 0) (S 0 (3 ^ n)))
    {e g : Vertex n × Vertex n} (he : TileMarked h hS.faceValues (Icc a b ×ˢ Icc c d) e)
    (hg : TileMarked h hS.faceValues (Icc a b ×ˢ Icc c d) g) :
    let P := TileMarked h hS.faceValues (Icc a b ×ˢ Icc c d)
    ReflTransGen (fun a b ↦ P a ∧ P b ∧ TileEdgeLink a b) e g :=
  marked_tiles_connected_on_preconnected_set hn hp hh hrange hS hheight hleft hright hQ
    (isPreconnected_Icc.prod isPreconnected_Icc) he hg

end AttainmentCarpet
