module

public import AttainmentCarpet.LocalUniformLimits
import Mathlib.Topology.Connected.Clopen

/-!
# Pointwise boundedness of centered approximations on a connected set

For any positive step size, every point can be reached from the center
by finitely many shorter steps. Eventual small-distance estimates
therefore bound each sequence of centered values.
-/

public section

open Filter Set Relation
open scoped Topology

namespace AttainmentCarpet

theorem reflTransGen_dist_lt_of_preconnected {X : Type*} [PseudoMetricSpace X] [PreconnectedSpace X]
    {δ : ℝ} (hδ : 0 < δ) (a b : X) :
    ReflTransGen (fun x y : X ↦ dist x y < δ) a b := by
  let A : Set X := {z | ReflTransGen (fun x y : X ↦ dist x y < δ) a z}
  have ho : IsOpen A := Metric.isOpen_iff.mpr fun z hz ↦
    ⟨δ, hδ, fun w hw ↦ hz.tail (by rw [dist_comm]; exact Metric.mem_ball.mp hw)⟩
  have hc : IsOpen Aᶜ := Metric.isOpen_iff.mpr fun z hz ↦
    ⟨δ, hδ, fun w hw hw' ↦ hz (hw'.tail (Metric.mem_ball.mp hw))⟩
  have hclosed : IsClosed A := by simpa only [compl_compl] using hc.isClosed_compl
  have hA := IsClopen.eq_univ ⟨hclosed, ho⟩ ⟨a, ReflTransGen.refl⟩
  have hb : b ∈ A := hA.symm ▸ mem_univ b
  exact hb

theorem isBounded_range_of_centered_eventually_small {X Y : Type*}
    [PseudoMetricSpace X] [PreconnectedSpace X] [PseudoMetricSpace Y]
    (f : ℕ → X → Y) (a : X) (v : Y) (hcenter : ∀ n, f n a = v)
    (hsmall : ∃ δ > 0, ∀ᶠ n in atTop, ∀ x y, dist x y < δ → dist (f n x) (f n y) ≤ 1)
    (b : X) : Bornology.IsBounded (range (fun n ↦ f n b)) := by
  obtain ⟨δ, hδ, he⟩ := hsmall
  have hpath := reflTransGen_dist_lt_of_preconnected hδ a b
  have hbound : ∃ B : ℝ, ∀ᶠ n in atTop, dist (f n b) v ≤ B := by
    induction hpath with
    | refl => exact ⟨0, Eventually.of_forall fun n ↦ by rw [hcenter, dist_self]⟩
    | @tail x y _ hs ih =>
      obtain ⟨B,hB⟩ := ih
      refine ⟨1 + B, ?_⟩
      filter_upwards [hB, he] with n hn h
      rw [dist_comm x y] at hs
      exact (dist_triangle (f n y) (f n x) v).trans (add_le_add (h y x hs) hn)
  obtain ⟨B, N, hB⟩ := hbound.imp fun B hB ↦ eventually_atTop.mp hB
  have hhead : Bornology.IsBounded ((fun n ↦ f n b) '' Iio N) :=
    ((Set.finite_Iio N).image _).isBounded
  have htail : Bornology.IsBounded (Metric.closedBall v B) := Metric.isBounded_closedBall
  apply (hhead.union htail).subset
  rintro z ⟨n, rfl⟩
  exact if hn : n < N then Or.inl ⟨n, hn, rfl⟩ else Or.inr (hB n (le_of_not_gt hn))

end AttainmentCarpet
