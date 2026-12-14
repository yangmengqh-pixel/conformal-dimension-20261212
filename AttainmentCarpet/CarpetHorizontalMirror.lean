module

public import AttainmentCarpet.ReflectedGridStream
public import AttainmentCarpet.NormalizedCells
public import AttainmentCarpet.FaceCellSupport

/-!
# Horizontal reflection on the model carpet

The reflection preserves retained squares, takes the grid model to
the mirrored cell, and commutes with the finite face incidence.
-/

public section

open Set Function

namespace AttainmentCarpet

@[expose] noncomputable def horizontalMirrorPlane (x : Plane) : Plane :=
  WithLp.toLp 2 ![1-x 0,x 1]

@[simp] theorem horizontalMirrorPlane_zero (x : Plane) :
    horizontalMirrorPlane x 0 = 1-x 0 := rfl

@[simp] theorem horizontalMirrorPlane_one (x : Plane) :
    horizontalMirrorPlane x 1 = x 1 := rfl

theorem horizontalMirrorPlane_involutive : Involutive horizontalMirrorPlane := by
  intro x
  apply PiLp.ext
  intro j
  fin_cases j <;> simp

theorem horizontalMirrorPlane_isometry : Isometry horizontalMirrorPlane := by
  apply Isometry.of_dist_eq
  intro x y
  rw [PiLp.dist_eq_of_L2,PiLp.dist_eq_of_L2]
  congr 1
  simp only [Fin.sum_univ_two,horizontalMirrorPlane_zero,horizontalMirrorPlane_one,Real.dist_eq]
  rw [show 1-x 0-(1-y 0) = -(x 0-y 0) by ring,abs_neg]

theorem horizontalMirrorPlane_mem_gridSquare {n : ℕ} (a : Vertex n) {x : Plane}
    (hx : x ∈ gridSquare a) : horizontalMirrorPlane x ∈ gridSquare (horizontalMirror a) := by
  apply mem_gridSquare_iff.mpr
  intro j
  fin_cases j
  · have h := mem_gridSquare_iff.mp hx (0 : Fin 2)
    have hNat : gridIndex (horizontalMirror a) 0 + gridIndex a 0 + 1 = 3^n := by
      change 3^n-(a.val.1.val+1)+a.val.1.val+1 = 3^n
      have := a.val.1.isLt
      omega
    have hR : (gridIndex (horizontalMirror a) 0 : ℝ) + gridIndex a 0 + 1 = (3:ℝ)^n := by
      exact_mod_cast hNat
    change (gridIndex (horizontalMirror a) 0 : ℝ) ≤ (3:ℝ)^n*(horizontalMirrorPlane x) 0 ∧
      (3:ℝ)^n*(horizontalMirrorPlane x) 0 ≤ (gridIndex (horizontalMirror a) 0 : ℝ)+1
    simp only [horizontalMirrorPlane_zero,mul_sub,mul_one]
    exact ⟨by linarith only [h.2,hR],by linarith only [h.1,hR]⟩
  · exact mem_gridSquare_iff.mp hx (1 : Fin 2)

theorem horizontalMirrorPlane_mem_carpet {x : Plane} (hx : x ∈ carpet) :
    horizontalMirrorPlane x ∈ carpet := by
  apply mem_iInter.mpr
  intro n
  have hn := mem_iInter.mp hx n
  rw [stage_eq_iUnion_gridSquare] at hn ⊢
  obtain ⟨a,ha⟩ := mem_iUnion.mp hn
  exact mem_iUnion.mpr ⟨horizontalMirror a,horizontalMirrorPlane_mem_gridSquare a ha⟩

@[expose] noncomputable def horizontalMirrorCarpet (x : Carpet) : Carpet :=
  ⟨horizontalMirrorPlane x.val,horizontalMirrorPlane_mem_carpet x.property⟩

theorem horizontalMirrorCarpet_involutive : Involutive horizontalMirrorCarpet :=
  fun x ↦ Subtype.ext (horizontalMirrorPlane_involutive x.val)

theorem horizontalMirrorCarpet_isometry : Isometry horizontalMirrorCarpet :=
  Isometry.of_dist_eq fun x y ↦ horizontalMirrorPlane_isometry.dist_eq x.val y.val

theorem horizontalMirrorCarpet_gridMap {n : ℕ} (a : Vertex n) (x : Carpet) :
    horizontalMirrorCarpet (gridMapOnCarpet a x) = gridMapOnCarpet (horizontalMirror a) (horizontalMirrorCarpet x) := by
  apply Subtype.ext
  apply PiLp.ext
  intro j
  change horizontalMirrorPlane (gridMap a x.val) j =
    gridMap (horizontalMirror a) (horizontalMirrorPlane x.val) j
  fin_cases j
  · change horizontalMirrorPlane (gridMap a x.val) 0 = gridMap (horizontalMirror a) (horizontalMirrorPlane x.val) 0
    rw [horizontalMirrorPlane_zero,gridMap_apply,gridMap_apply,horizontalMirrorPlane_zero]
    have hNat : gridIndex (horizontalMirror a) 0 + gridIndex a 0 + 1 = 3^n := by
      change 3^n-(a.val.1.val+1)+a.val.1.val+1 = 3^n
      have := a.val.1.isLt
      omega
    have hR : (gridIndex (horizontalMirror a) 0 : ℝ) + gridIndex a 0 + 1 = (3:ℝ)^n := by
      exact_mod_cast hNat
    have hn : (0:ℝ) < 3^n := by positivity
    apply (eq_div_iff hn.ne').mpr
    rw [sub_mul,one_mul,div_mul_cancel₀ _ hn.ne']
    linarith only [hR]
  · change horizontalMirrorPlane (gridMap a x.val) 1 = gridMap (horizontalMirror a) (horizontalMirrorPlane x.val) 1
    rw [horizontalMirrorPlane_one,gridMap_apply,gridMap_apply,horizontalMirrorPlane_one]
    rfl

theorem horizontalMirrorCarpet_mem_gridCell {n : ℕ} (a : Vertex n) {x : Carpet}
    (hx : x ∈ gridCellInCarpet a) : horizontalMirrorCarpet x ∈ gridCellInCarpet (horizontalMirror a) := by
  rw [← range_gridMapOnCarpet] at hx ⊢
  obtain ⟨y,rfl⟩ := hx
  exact ⟨horizontalMirrorCarpet y,(horizontalMirrorCarpet_gridMap a y).symm⟩

theorem CellTouchesFace.horizontalMirror {n : ℕ} {a : Vertex n} {f : GridFace n}
    (h : CellTouchesFace a f) : CellTouchesFace (horizontalMirror a) (horizontalMirrorFace f) := by
  obtain ⟨z,hz,rfl⟩ := h
  refine ⟨horizontalMirrorCorner z,?_,rfl⟩
  obtain ⟨hx₀,hx₁,hy₀,hy₁⟩ := hz
  have hN := a.val.1.isLt
  have hZ := z.property.1
  change 3^n-(a.val.1.val+1) ≤ 3^n-z.val.1 ∧ 3^n-z.val.1 ≤ 3^n-(a.val.1.val+1)+1 ∧
    a.val.2.val ≤ z.val.2 ∧ z.val.2 ≤ a.val.2.val+1
  exact ⟨by omega,by omega,hy₀,hy₁⟩

end AttainmentCarpet
