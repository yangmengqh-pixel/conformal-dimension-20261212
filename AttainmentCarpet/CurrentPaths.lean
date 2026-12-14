module

public import AttainmentCarpet.CarpetCurrent
public import AttainmentCarpet.VertexModulus
public import AttainmentCarpet.FaceGraphPaths

/-!
# Paths following a finite current

A nonzero incoming current at a conservative vertex can be continued along
an outgoing edge. A potential strictly increasing in the current direction
forces every continued path to terminate.
-/

public section

open Relation Set SimpleGraph
open scoped BigOperators

namespace AttainmentCarpet

/-- Traversing a retained edge in its direction of positive current. -/
@[expose] def FollowsCurrent {n : ℕ} (J : Vertex n × Vertex n → ℝ) (a b : Vertex n) : Prop :=
  ((a, b) ∈ edges n ∧ 0 < J (a, b)) ∨ ((b, a) ∈ edges n ∧ J (b, a) < 0)

@[expose] def primalFaceGraph (n : ℕ) : FaceGraph (Vertex n × Vertex n) (Vertex n) :=
  ⟨edges n, Prod.snd, Prod.fst⟩

private theorem followsCurrent_iff_primal {n : ℕ} {J : Vertex n × Vertex n → ℝ} {a b : Vertex n} :
    FollowsCurrent J a b ↔ (primalFaceGraph n).Follows J a b := by
  constructor
  · rintro (⟨he, h⟩ | ⟨he, h⟩)
    · exact ⟨(a, b), he, Or.inl ⟨rfl, rfl, h⟩⟩
    · exact ⟨(b, a), he, Or.inr ⟨rfl, rfl, h⟩⟩
  · rintro ⟨e, he, ⟨h₁, h₂, hs⟩ | ⟨h₁, h₂, hs⟩⟩
    · have h : e = (a, b) := Prod.ext h₁ h₂
      subst e
      exact Or.inl ⟨he, hs⟩
    · have h : e = (b, a) := Prod.ext h₂ h₁
      subst e
      exact Or.inr ⟨he, hs⟩

/-- A current edge whose voltage increases along its direction can be
continued to a terminal when charge vanishes at all other incoming ends. -/
theorem current_path_to_electrode {n : ℕ} {J : Vertex n × Vertex n → ℝ}
    (f : Vertex n → ℝ) (hf : ∀ a b, FollowsCurrent J a b → f a < f b)
    {P : Vertex n → Prop}
    (hzero : ∀ a b, FollowsCurrent J a b → ¬ P b → vertexCharge J b = 0)
    {a b : Vertex n} (hab : FollowsCurrent J a b) :
    ∃ c : Vertex n, P c ∧ ReflTransGen (FollowsCurrent J) b c := by
  obtain ⟨c, hc, hbc⟩ := (primalFaceGraph n).current_path_to_terminal f
    (fun x y hxy ↦ hf x y (followsCurrent_iff_primal.mpr hxy))
    (fun x y hxy hy ↦ hzero x y (followsCurrent_iff_primal.mpr hxy) hy)
    (followsCurrent_iff_primal.mp hab)
  exact ⟨c, hc, ReflTransGen.mono (fun _ _ hxy ↦ followsCurrent_iff_primal.mpr hxy) b c hbc⟩

/-- Continue a primal current path backwards through vertices of zero charge. -/
theorem current_path_from_electrode {n : ℕ} {J : Vertex n × Vertex n → ℝ}
    (f : Vertex n → ℝ) (hf : ∀ a b, FollowsCurrent J a b → f a < f b)
    {P : Vertex n → Prop}
    (hzero : ∀ a b, FollowsCurrent J a b → ¬ P a → vertexCharge J a = 0)
    {a b : Vertex n} (hab : FollowsCurrent J a b) :
    ∃ c : Vertex n, P c ∧ ReflTransGen (FollowsCurrent J) c a := by
  obtain ⟨c, hc, hca⟩ := (primalFaceGraph n).current_path_from_terminal f
    (fun x y hxy ↦ hf x y (followsCurrent_iff_primal.mpr hxy))
    (fun x y hxy hx ↦ hzero x y (followsCurrent_iff_primal.mpr hxy) hx)
    (followsCurrent_iff_primal.mp hab)
  exact ⟨c, hc, ReflTransGen.mono (fun _ _ hxy ↦ followsCurrent_iff_primal.mpr hxy) c a hca⟩

theorem FollowsCurrent.adj {n : ℕ} {J : Vertex n × Vertex n → ℝ} {a b : Vertex n}
    (hab : FollowsCurrent J a b) : (sideGraph n).Adj a b := by
  rcases hab with ⟨he, _⟩ | ⟨he, _⟩
  · exact Or.inl (Finset.mem_filter.mp he).2
  · exact Or.inr (Finset.mem_filter.mp he).2

theorem exists_walk_following_relation {V : Type*} {G : SimpleGraph V} {R : V → V → Prop}
    (hR : ∀ a b, R a b → G.Adj a b) {a b : V} (hab : ReflTransGen R a b) :
    ∃ w : G.Walk a b, ∀ e ∈ w.darts, R e.fst e.snd := by
  induction hab using ReflTransGen.head_induction_on with
  | refl => exact ⟨Walk.nil, by simp⟩
  | head hab _ ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨Walk.cons (hR _ _ hab) w, fun e he ↦ ?_⟩
    rw [Walk.darts_cons, List.mem_cons] at he
    rcases he with rfl | he
    · exact hab
    · exact hw e he

theorem level_le_on_increasingWalk {V : Type*} {G : SimpleGraph V} (h : V → ℝ)
    {a b : V} (w : G.Walk a b) (hw : ∀ e ∈ w.darts, h e.fst < h e.snd) :
    ∀ x ∈ w.support, h a ≤ h x := by
  induction w with
  | nil => simp
  | @cons a c b hac w ih =>
    intro x hx
    rw [Walk.support_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_rfl
    · have hstep : h a < h c := hw ⟨(a, c), hac⟩ (by simp [Walk.darts_cons])
      have hnext (e : G.Dart) (he : e ∈ w.darts) : h e.fst < h e.snd :=
        hw e (by rw [Walk.darts_cons]; exact List.mem_cons_of_mem _ he)
      exact hstep.le.trans (ih hnext x hx)

theorem isPath_of_increasingWalk {V : Type*} {G : SimpleGraph V} (h : V → ℝ)
    {a b : V} (w : G.Walk a b) (hw : ∀ e ∈ w.darts, h e.fst < h e.snd) : w.IsPath := by
  apply Walk.IsPath.mk'
  induction w with
  | nil => simp
  | @cons a c b hac w ih =>
    rw [Walk.support_cons, List.nodup_cons]
    have hstep : h a < h c := hw ⟨(a, c), hac⟩ (by simp [Walk.darts_cons])
    have hnext (e : G.Dart) (he : e ∈ w.darts) : h e.fst < h e.snd :=
      hw e (by rw [Walk.darts_cons]; exact List.mem_cons_of_mem _ he)
    exact ⟨fun ha ↦ hstep.not_ge (level_le_on_increasingWalk h w hnext a ha), ih hnext⟩

theorem exists_walk_dart_at_level {V : Type*} {G : SimpleGraph V}
    (h : V → ℝ) {a b : V} (w : G.Walk a b) {u : ℝ} (hu : u ∈ Ico (h a) (h b)) :
    ∃ e ∈ w.darts, u ∈ Ico (h e.fst) (h e.snd) := by
  induction w with
  | nil => exact False.elim (hu.2.not_ge hu.1)
  | @cons a c b hac w ih =>
    by_cases hc : u < h c
    · exact ⟨⟨(a, c), hac⟩, by simp [Walk.darts_cons], hu.1, hc⟩
    · obtain ⟨e, he, hu'⟩ := ih ⟨le_of_not_gt hc, hu.2⟩
      exact ⟨e, by rw [Walk.darts_cons]; exact List.mem_cons_of_mem _ he, hu'⟩

end AttainmentCarpet
