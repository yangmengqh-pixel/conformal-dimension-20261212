module

public import AttainmentCarpet.CurrentPaths

/-!
# Connected portions of increasing slice paths

For a path whose level is strictly increasing along its darts, the darts
whose closed level intervals meet a given interval form a contiguous
part of the path. This holds for a single marked level as well.
-/

public section

open Set SimpleGraph Relation

namespace AttainmentCarpet

theorem symmetric_reflTransGen_of_symmetric {X : Type*} {R : X → X → Prop}
    (hR : Std.Symm R) : Std.Symm (ReflTransGen R) := by
  constructor
  intro x y h
  exact ReflTransGen.mono (fun _ _ h' ↦ hR.symm _ _ h') y x h.swap

theorem reflTransGen_labels_of_marked_increasing_darts
    {X E : Type*} {G : SimpleGraph X} (f : X → ℝ) (label : G.Dart → E)
    {lo hi : ℝ} (P : E → Prop) (R : E → E → Prop) (hR : Std.Symm R)
    {u v : X} (w : G.Walk u v)
    (hinc : ∀ d ∈ w.darts, f d.fst < f d.snd)
    (hstep : ∀ d ∈ w.darts, ∀ e ∈ w.darts, d.snd = e.fst → R (label d) (label e))
    (hP : ∀ d ∈ w.darts, (Icc lo hi ∩ Icc (f d.fst) (f d.snd)).Nonempty → P (label d))
    {d e : G.Dart} (hd : d ∈ w.darts) (he : e ∈ w.darts)
    (hdI : (Icc lo hi ∩ Icc (f d.fst) (f d.snd)).Nonempty)
    (heI : (Icc lo hi ∩ Icc (f e.fst) (f e.snd)).Nonempty) :
    ReflTransGen (fun a b ↦ P a ∧ P b ∧ R a b) (label d) (label e) := by
  let Q (a b : E) := P a ∧ P b ∧ R a b
  have hQ : Std.Symm Q := ⟨fun _ _ h ↦ ⟨h.2.1,h.1,hR.symm _ _ h.2.2⟩⟩
  have hs := symmetric_reflTransGen_of_symmetric hQ
  induction w generalizing d e with
  | nil => simp at hd
  | @cons u a v hua w ih =>
    let d₀ : G.Dart := ⟨(u,a),hua⟩
    have h₀ : d₀ ∈ (Walk.cons hua w).darts := by simp [d₀,Walk.darts_cons]
    have htail (g : G.Dart) (hg : g ∈ w.darts) : g ∈ (Walk.cons hua w).darts :=
      List.mem_cons_of_mem _ hg
    have hwn (g : G.Dart) (hg : g ∈ w.darts) : f g.fst < f g.snd := hinc g (htail g hg)
    have hS (g : G.Dart) (hg : g ∈ w.darts) (j : G.Dart) (hj : j ∈ w.darts) (h : g.snd = j.fst) :
        R (label g) (label j) := hstep g (htail g hg) j (htail j hj) h
    have htP (g : G.Dart) (hg : g ∈ w.darts)
        (hI : (Icc lo hi ∩ Icc (f g.fst) (f g.snd)).Nonempty) : P (label g) := hP g (htail g hg) hI
    have hfirst (hI₀ : (Icc lo hi ∩ Icc (f d₀.fst) (f d₀.snd)).Nonempty)
        (g : G.Dart) (hg : g ∈ w.darts)
        (hgI : (Icc lo hi ∩ Icc (f g.fst) (f g.snd)).Nonempty) :
        ReflTransGen Q (label d₀) (label g) := by
      have hP₀ := hP d₀ h₀ hI₀
      have hgI' := hgI
      obtain ⟨s,hsI,hsd⟩ := hI₀
      obtain ⟨t,htI,htg⟩ := hgI
      have hla : lo ≤ f a := hsI.1.trans hsd.2
      have hah : f a ≤ hi := (level_le_on_increasingWalk f w hwn _ (w.dart_fst_mem_support_of_mem_darts hg)).trans
        (htg.1.trans htI.2)
      cases w with
      | nil => simp at hg
      | @cons a b v hab w' =>
        let d₁ : G.Dart := ⟨(a,b),hab⟩
        have h₁ : d₁ ∈ (Walk.cons hab w').darts := by simp [d₁,Walk.darts_cons]
        have hI₁ : (Icc lo hi ∩ Icc (f d₁.fst) (f d₁.snd)).Nonempty :=
          ⟨f a,⟨hla,hah⟩,le_rfl,(hwn _ h₁).le⟩
        exact ReflTransGen.head ⟨hP₀,htP _ h₁ hI₁,hstep _ h₀ _ (htail _ h₁) rfl⟩
          (ih hwn hS htP h₁ hg hI₁ hgI')
    have hd' : d = d₀ ∨ d ∈ w.darts := List.mem_cons.mp hd
    have he' : e = d₀ ∨ e ∈ w.darts := List.mem_cons.mp he
    rcases hd' with rfl | hd'
    · rcases he' with rfl | he'
      · exact ReflTransGen.refl
      · exact hfirst hdI e he' heI
    · rcases he' with rfl | he'
      · exact hs.symm _ _ (hfirst heI d hd' hdI)
      · exact ih hwn hS htP hd' he' hdI heI

end AttainmentCarpet
