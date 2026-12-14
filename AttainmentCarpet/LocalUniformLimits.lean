module

public import Mathlib.Topology.MetricSpace.Defs
public import Mathlib.Topology.MetricSpace.Bounded
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Sequences
import Mathlib.Tactic.Linarith

/-!
# Compactness for eventually equicontinuous approximations

The approximating functions may be discontinuous. A common small-distance
bound for all sufficiently late indices suffices to obtain continuous
limits, uniformly on compact sets.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

namespace AttainmentCarpet

theorem exists_local_uniform_subseq {X Y : Type*} [PseudoMetricSpace X] [SeparableSpace X]
    [Nonempty X] [PseudoMetricSpace Y] [ProperSpace Y] (f : ℕ → X → Y)
    (hbounded : ∀ x, Bornology.IsBounded (range (fun n ↦ f n x)))
    (hsmall : ∀ K : Set X, IsCompact K → ∀ ε > (0 : ℝ), ∃ δ > 0,
      ∀ᶠ n in atTop, ∀ x ∈ K, ∀ y, dist x y < δ → dist (f n x) (f n y) ≤ ε) :
    ∃ (φ : ℕ → ℕ) (g : X → Y), StrictMono φ ∧ Continuous g ∧
      ∀ K : Set X, IsCompact K → TendstoUniformlyOn (fun n ↦ f (φ n)) g atTop K := by
  classical
  let d := TopologicalSpace.denseSeq X
  have hd : Dense (range d) := TopologicalSpace.denseRange_denseSeq X
  let C (i : ℕ) := closure (range fun n ↦ f n (d i))
  let (i : ℕ) : CompactSpace (C i) := isCompact_iff_compactSpace.mp (hbounded (d i)).isCompact_closure
  let F (n : ℕ) (i : ℕ) : C i := ⟨f n (d i), subset_closure (mem_range_self n)⟩
  have hC : IsSeqCompact (univ : Set ((i : ℕ) → C i)) := isCompact_univ.isSeqCompact
  obtain ⟨v, _, φ, hφ, hlim⟩ := hC (fun n ↦ mem_univ (F n))
  have hlimD (i : ℕ) : Tendsto (fun n ↦ f (φ n) (d i)) atTop (𝓝 (v i).val) := by
    have hc : Continuous (fun x : (i : ℕ) → C i ↦ (x i).val) :=
      continuous_subtypeVal.comp (continuous_apply i)
    have he := (hc.tendsto v).comp hlim
    change Tendsto (fun n ↦ f (φ n) (d i)) atTop (𝓝 (v i).val) at he
    exact he
  have hmod (K : Set X) (hK : IsCompact K) : UniformCauchySeqOn (fun n ↦ f (φ n)) atTop K := by
    refine Metric.uniformCauchySeqOn_iff.mpr (fun ε hε ↦ ?_)
    obtain ⟨δ, hδ, he⟩ := hsmall K hK (ε / 4) (by linarith)
    have hcover : K ⊆ ⋃ j, Metric.ball (d j) δ := by
      intro x _
      obtain ⟨y, hxy, ⟨j, rfl⟩⟩ := hd.inter_open_nonempty _ Metric.isOpen_ball
        ⟨x, Metric.mem_ball_self hδ⟩
      exact mem_iUnion.mpr ⟨j, Metric.mem_ball.mpr (by rw [dist_comm]; exact Metric.mem_ball.mp hxy)⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun j ↦ Metric.ball (d j) δ)
      (fun _ ↦ Metric.isOpen_ball) hcover
    have hc (j : ℕ) : ∀ᶠ n in atTop, dist (f (φ n) (d j)) (v j).val < ε / 4 :=
      Metric.tendsto_nhds.mp (hlimD j) _ (by linarith)
    have hf : ∀ᶠ n in atTop, ∀ j ∈ t, dist (f (φ n) (d j)) (v j).val < ε / 4 := by
      exact (eventually_all_finset t).mpr (fun j _ ↦ hc j)
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((hφ.tendsto_atTop.eventually he).and hf)
    refine ⟨N, fun m hm n hn x hx ↦ ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.mp (ht hx)
    obtain ⟨hjt, hnear⟩ := mem_iUnion.mp hj
    have hmd := (hN m hm).1 x hx (d j) (Metric.mem_ball.mp hnear)
    have hnd := (hN n hn).1 x hx (d j) (Metric.mem_ball.mp hnear)
    have hmd' := (hN m hm).2 j hjt
    have hnd' := (hN n hn).2 j hjt
    have hh := dist_triangle4 (f (φ m) (d j)) (v j).val (f (φ n) (d j)) (f (φ n) x)
    rw [dist_comm (v j).val, dist_comm (f (φ n) (d j)) (f (φ n) x)] at hh
    exact (dist_triangle (f (φ m) x) (f (φ m) (d j)) (f (φ n) x)).trans_lt (by linarith)
  have hcauchy (x : X) : CauchySeq (fun n ↦ f (φ n) x) :=
    (hmod {x} isCompact_singleton).cauchySeq (mem_singleton x)
  choose g hg using fun x ↦ cauchySeq_tendsto_of_complete (hcauchy x)
  refine ⟨φ, g, hφ, ?_, fun K hK ↦ (hmod K hK).tendstoUniformlyOn_of_tendsto (fun x _ ↦ hg x)⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  apply Metric.continuousAt_iff.mpr
  intro ε hε
  obtain ⟨δ, hδ, he⟩ := hsmall {x} isCompact_singleton (ε / 2) (by linarith)
  refine ⟨δ, hδ, fun y hy ↦ ?_⟩
  have hbound : dist (g x) (g y) ≤ ε / 2 := le_of_tendsto ((hg x).dist (hg y))
    ((hφ.tendsto_atTop.eventually he).mono (fun n hn ↦ hn x (mem_singleton x) y (by rwa [dist_comm])))
  rw [dist_comm]
  exact hbound.trans_lt (by linarith)

end AttainmentCarpet
