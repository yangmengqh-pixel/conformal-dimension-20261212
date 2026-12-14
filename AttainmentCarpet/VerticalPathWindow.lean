module

public import AttainmentCarpet.ModelVerticalPath

/-!
# A finite window with controlled endpoint errors

Keep the consecutive edges between the tiles containing the endpoints.
The excess length is bounded by the heights of those two tiles.
-/

public section

open Set Function

namespace AttainmentCarpet

theorem exists_vertical_path_window {E F : Type*} (P : E → Prop)
    (l r : E → F) (s : F → ℝ) {N : ℕ} (f : ℕ → F) (e : Fin N ↪ E)
    {a b η : ℝ} (ha : s (f 0) ≤ a) (hab : a ≤ b) (hb : b < s (f N))
    (hpath : ∀ i : Fin N, s (f i.val) < s (f (i.val+1)) ∧
      ({l (e i),r (e i)} : Set F) = {f i.val,f (i.val+1)})
    (hmark : ∀ i : Fin N, (Icc a b ∩ Icc (s (f i.val)) (s (f (i.val+1)))).Nonempty →
      P (e i) ∧ s (f (i.val+1))-s (f i.val) ≤ η) :
    ∃ (M : ℕ) (g : ℕ → F) (d : Fin M ↪ E), 0 < M ∧
      a ∈ Icc (s (g 0)) (s (g 1)) ∧ b ∈ Icc (s (g (M-1))) (s (g M)) ∧
      0 ≤ a-s (g 0) ∧ a-s (g 0) ≤ η ∧ 0 ≤ s (g M)-b ∧ s (g M)-b ≤ η ∧
      ∀ i : Fin M, d i ∈ range e ∧ P (d i) ∧ s (g i.val) < s (g (i.val+1)) ∧
        ({l (d i),r (d i)} : Set F) = {g i.val,g (i.val+1)} := by
  have hinc (i : ℕ) (hi : i < N) : (s ∘ f) i < (s ∘ f) (i+1) := (hpath ⟨i,hi⟩).1
  obtain ⟨i,j,hij,hj,hai,hbj,hm⟩ := exists_contiguous_increasing_subpath hinc ha hab hb
  let M := j+1-i
  have hM : 0 < M := by dsimp [M]; omega
  let g (t : ℕ) := f (i+t)
  let ρ (b : Fin M) : Fin N := ⟨i+b.val,by have := b.isLt; dsimp [M] at this; omega⟩
  have hρ : Injective ρ := by
    intro x y he
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg Fin.val he)
  let d : Fin M ↪ E := ⟨e ∘ ρ,e.injective.comp hρ⟩
  have hi := hij.trans_lt hj
  have hiη := (hmark ⟨i,hi⟩ (hm i ⟨le_rfl,hij⟩)).2
  have hjη := (hmark ⟨j,hj⟩ (hm j ⟨hij,le_rfl⟩)).2
  have he : i+M = j+1 := by dsimp [M]; omega
  have he' : i+(M-1) = j := by omega
  have hgb : s (g M) = (s ∘ f) (j+1) := by change s (f (i+M)) = _; rw [he]; rfl
  have hga : s (g 0) = (s ∘ f) i := rfl
  have hgb' : s (g (M-1)) = (s ∘ f) j := by change s (f (i+(M-1))) = _; rw [he']; rfl
  refine ⟨M,g,d,hM,hai,?_,?_,?_,?_,?_,?_⟩
  · rwa [hgb,hgb']
  · exact sub_nonneg.mpr hai.1
  · calc
      _ ≤ s (f (i+1))-s (f i) := sub_le_sub_right hai.2 _
      _ ≤ _ := hiη
  · rw [hgb]
    exact sub_nonneg.mpr hbj.2
  · rw [hgb]
    exact (sub_le_sub_left hbj.1 _).trans hjη
  · intro x
    have hx : i+x.val ∈ Icc i j := by
      have hx := x.isLt
      dsimp [M] at hx
      exact ⟨by omega,by omega⟩
    have hh := hpath (ρ x)
    refine ⟨⟨ρ x,rfl⟩,(hmark (ρ x) (hm _ hx)).1,?_,?_⟩
    · simpa only [g,ρ,Nat.add_assoc] using hh.1
    · simpa only [g,d,ρ,Nat.add_assoc,Function.Embedding.coeFn_mk,Function.comp_apply] using hh.2

end AttainmentCarpet
