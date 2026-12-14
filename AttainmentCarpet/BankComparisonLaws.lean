module

public import AttainmentCarpet.NegatedModelComparison

/-!
# Comparison laws used by the reflected bank argument

The scalar voltage and stream comparisons are tied to the same
two normalized maps and the same exponent.
-/

public section

open Set Filter Function
open scoped BigOperators

namespace AttainmentCarpet

structure BankComparisonLaws (p : ℝ) (F : Fin 2 → Carpet → ℝ × ℝ) : Prop where
  sublevel : ∀ i j : Fin 2, i ≠ j → ∀ a b : ℝ, 0 < a → 0 < b → ∀ x : Carpet,
    ∃ E : Set Carpet, IsPreconnected E ∧ x ∈ E ∧ (E ∩ gridPerimeterInCarpet (cornerVertex 0)).Nonempty ∧
      ∀ y ∈ E, a*(F i y).2-b*(F j y).2 ≤ a*(F i x).2-b*(F j x).2
  interior : ∀ i j : Fin 2, i ≠ j → ∀ a b : ℝ, 0 < a → 0 < b →
    (∀ x, 0 ≤ a*(F i x).2-b*(F j x).2) →
    (∃ x ∈ gridCellInterior (cornerVertex 0), a*(F i x).2-b*(F j x).2 = 0) →
    ∀ x, a*(F i x).2-b*(F j x).2 = 0
  equality : ∀ i j : Fin 2, i ≠ j → ∀ a b : ℝ, 0 < a → 0 < b →
    (∀ x, a*(F i x).2-b*(F j x).2 = 0) →
    let G x := a^(p/(p-1)-1)*(F i x).1-b^(p/(p-1)-1)*(F j x).1
    ∀ x y, G x = G y
  bottom : ∀ i j : Fin 2, i ≠ j → ∀ a b : ℝ, 0 < a → 0 < b →
    (∀ x, 0 ≤ a*(F i x).2-b*(F j x).2) →
    (∃ g : ℝ, ∀ x, x.val 1 = 0 →
      a^(p/(p-1)-1)*(F i x).1-b^(p/(p-1)-1)*(F j x).1 = g) →
    ∀ x, a*(F i x).2-b*(F j x).2 = 0

namespace BankComparisonLaws

variable {F : Fin 2 → Carpet → ℝ × ℝ} {p : ℝ}

theorem of_arrays (hp : 1 < p) (hp₂ : p < 2)
    {κ : ℝ} (hκ : 0 < κ) (hcap : ∀ m > 0, κ ≤ oppositeColumnCapacity m p)
    (C : ∀ i, ModelComparisonChart (F i))
    (hslit : ∀ (i : Fin 2) (t u v : ℝ), u < v →
      (∀ s ∈ Ioo u v, (t,s) ∈ F i '' gridCellInterior (cornerVertex 0)) →
      ∃ (d : ℕ) (w : Vertex d) (l r s : ℝ),
        F i '' (MissingBlock.center w.val).perimeter = Icc l r ×ˢ {s} ∧ t ∈ Ioo l r ∧ s ∈ Ioo u v)
    (hS : ∀ i x, 0 < x.val 1 → 0 < (F i x).2)
    (hS₀ : ∀ i x, x.val 1 = 0 → (F i x).2 = 0)
    (hmono : ∀ i, StrictMono (Prod.fst ∘ F i ∘ modelBottom) ∨ StrictAnti (Prod.fst ∘ F i ∘ modelBottom))
    (hT : ∀ i j : Fin 2, i ≠ j →
      ∃ (T : ConvergentModelTiling univ (F i)) (D : ModelComparisonArrays T p (F j)),
        ∀ k, ∃ d₁ d₂ : ℝ, ∀ e ∈ (edges (T.m k)).filter (fun e ↦ e.2.val.2.val = 0),
          T.modelStreamLabel k (rightFace e) = d₁ ∧ D.stream k (rightFace e) = d₂) :
    BankComparisonLaws p F := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i j hij a b ha hb x
    obtain ⟨T,D,_⟩ := hT i j hij
    obtain ⟨E,_,hE,hx,hb',hs⟩ := D.sublevel hp ha hb 0 (C i).continuous (C j).continuous x
    exact ⟨E,hE,hx,hb',fun y hy ↦ by simpa only [ModelComparisonArrays.H,add_zero] using hs y hy⟩
  · intro i j hij a b ha hb hpos ⟨x,hx,hx₀⟩ y
    obtain ⟨T,D,_⟩ := hT i j hij
    have hh := D.interior_comparison hp hp₂ hκ hcap ha hb 0 (C i).continuous (C j).continuous
      (fun z _ ↦ (C i).finite_fibre z) (fun E _ ↦ (C i).light_voltage E)
      (fun n u x hx y hy ↦ ((C j).peripheral_stream n u x hx y hy).symm)
      (hslit i) (fun x ↦ by simpa only [ModelComparisonArrays.H,add_zero] using hpos x)
      hx (by simpa only [ModelComparisonArrays.H,add_zero] using hx₀) y
    simpa only [ModelComparisonArrays.H,add_zero] using hh
  · intro i j hij a b ha hb hzero
    obtain ⟨T,D,_⟩ := hT i j hij
    exact D.voltage_constant_of_streams_equal hp hp₂ hκ hcap ha hb 0 (C i).continuous (C j).continuous
      (fun x ↦ by simpa only [ModelComparisonArrays.H,add_zero] using hzero x)
  · intro i j hij a b ha hb hpos ⟨g,hg⟩ x
    obtain ⟨T,D,hbot⟩ := hT i j hij
    have htrace (k : ℕ) : ∃ d : ℝ, ∀ e ∈ (edges (T.m k)).filter (fun e ↦ e.2.val.2.val = 0),
        D.faceDifference a b 0 k (rightFace e) = d := by
      obtain ⟨d₁,d₂,hd⟩ := hbot k
      refine ⟨a*d₁-b*d₂,fun e he ↦ ?_⟩
      simp only [ModelComparisonArrays.faceDifference,(hd e he).1,(hd e he).2,add_zero]
    have h := D.bottom_comparison hp hp₂ hκ hcap ha hb 0 (C i) (C j) (hslit i)
      (fun y ↦ by simpa only [ModelComparisonArrays.H,add_zero] using hpos y)
      (hS i) (hS₀ i)
      (fun y hy ↦ by simp only [ModelComparisonArrays.H,hS₀ i y hy,hS₀ j y hy,mul_zero,sub_zero,add_zero])
      hg (hmono i) htrace x
    simpa only [ModelComparisonArrays.H,add_zero] using h

end BankComparisonLaws

end AttainmentCarpet
