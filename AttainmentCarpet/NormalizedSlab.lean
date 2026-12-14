module

public import AttainmentCarpet.TruncatedVariation
public import AttainmentCarpet.RestrictedOscillation

/-!
# The truncated-voltage estimate under model normalization

Apply the variational identity with the original electrode values.
Translation and scaling of the truncation give the same estimate
with both voltage energies divided by the diameter power.
-/

public section

open Set
open scoped BigOperators

namespace AttainmentCarpet

theorem normalized_edgeEnergyOn_le_slab_cutoff {n : ℕ} {p : ℝ} (hp : 1 < p)
    {h ψ : Vertex n → ℝ} (hh : HasElectrodeValues h)
    (hmin : ∀ g : Vertex n → ℝ, HasElectrodeValues g → voltageEnergy p h ≤ voltageEnergy p g)
    (hψ : ∀ a, 0 ≤ ψ a)
    (hψ₀ : ∀ a : Vertex n, a.val.1.val = 0 → ψ a = 0)
    (hψ₁ : ∀ a : Vertex n, a.val.1.val + 1 = 3 ^ n → ψ a = 0)
    {r z t : ℝ} (hr : 0 ≤ r) (ht : 0 < t) (c : ℝ) {s w : Finset (Vertex n × Vertex n)}
    (hs : s ⊆ edges n) (hw : w ⊆ edges n)
    (hsupport : ∀ e ∈ edges n \ s, ψ e.2 = ψ e.1)
    (hslab : ∀ e ∈ w, ψ e.1 = 1 ∧ ψ e.2 = 1 ∧
      |(h e.1 - c) / t - z| ≤ r ∧ |(h e.2 - c) / t - z| ≤ r) :
    edgeEnergyOn p h w / t ^ p ≤
      r * (edgeEnergyOn p ψ s ^ (1 / p) * (edgeEnergyOn p h s / t ^ p) ^ (1 / (p / (p - 1)))) := by
  let q := p / (p - 1)
  have change_level (x : ℝ) (hx : |(x - c) / t - z| ≤ r) : |x - (c + t * z)| ≤ t * r := by
    have he : x - (c + t*z) = t * ((x-c)/t - z) := by
      field_simp [ht.ne']
      ring
    rw [he, abs_mul, abs_of_nonneg ht.le]
    exact mul_le_mul_of_nonneg_left hx ht.le
  have H (e : Vertex n × Vertex n) (he : e ∈ w) :
      ψ e.1 = 1 ∧ ψ e.2 = 1 ∧ |h e.1 - (c + t * z)| ≤ t * r ∧ |h e.2 - (c + t * z)| ≤ t * r := by
    obtain ⟨h₁,h₂,h₃,h₄⟩ := hslab e he
    exact ⟨h₁,h₂,change_level _ h₃,change_level _ h₄⟩
  have hslabBound := edgeEnergyOn_le_slab_cutoff hp hh hmin hψ hψ₀ hψ₁
    (mul_nonneg ht.le hr) hs hw hsupport H
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hq : p * (1 / q) = p - 1 := by dsimp [q]; field_simp [hp₀.ne', (sub_pos.mpr hp).ne']
  have hE : 0 ≤ edgeEnergyOn p h s := Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have htE : 0 < t ^ p := Real.rpow_pos_of_pos ht _
  have ht' : 0 < t ^ (p-1) := Real.rpow_pos_of_pos ht _
  have htp : t ^ p = t * t ^ (p-1) := by
    rw [mul_comm t, ← Real.rpow_add_one ht.ne']
    congr 1
    ring
  calc
    _ ≤ t * r * (edgeEnergyOn p ψ s ^ (1 / p) * edgeEnergyOn p h s ^ (1 / q)) / t ^ p :=
      div_le_div_of_nonneg_right hslabBound htE.le
    _ = _ := by
      change _ = r * (edgeEnergyOn p ψ s ^ (1 / p) * (edgeEnergyOn p h s / t ^ p) ^ (1 / q))
      rw [Real.div_rpow hE htE.le, ← Real.rpow_mul ht.le, hq, htp]
      field_simp [ht.ne', ht'.ne']

end AttainmentCarpet
