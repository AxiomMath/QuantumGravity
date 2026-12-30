import QG.Geometry.Hamiltonian.TransversePairing

/-! The two-axis calculation is local because the adjoint of the
transverse block is a differential operator. -/

noncomputable section
open Filter
open scoped Topology
namespace QG.Geometry
open ScalarModel

namespace LocalBlock

variable {f : Test} {F : Function3}

theorem transverse (h : ⇑f =ᶠ[𝓝 0] F) (i j : Axis) :
    ⇑(transverseTest i j f) =ᶠ[𝓝 0]
      fun x => kr i j * grad2 F x - partialD (partialD F j) i x := by
  have h₂ (a b : Axis) :
      partialD (partialD f b) a =ᶠ[𝓝 0] partialD (partialD F b) a :=
    spatial_congr_nhds h [a,b]
  have hall := eventually_all.mpr (fun k => h₂ k k)
  filter_upwards [hall, h₂ i j] with x hx h'
  change kr i j * testLap f x - partialD (partialD f j) i x = _
  simp only [testLap_apply, grad2, h', hx]

theorem zero (h : ⇑f =ᶠ[𝓝 0] (0 : Function3)) (i j : Axis) :
    ⇑(transverseTest i j f) =ᶠ[𝓝 0] (0 : Function3) := by
  simpa [grad2] using! transverse h i j

theorem off (h : ⇑f =ᶠ[𝓝 0] F) {i j : Axis} (hi : i ≠ j) (hd : partialD F j = 0) :
    ⇑(transverseTest i j f) =ᶠ[𝓝 0] (0 : Function3) := by
  simpa [kr, hi, hd] using! transverse h i j

theorem along (i j : Axis) (u : ℝ → ℝ) (hu : Differentiable ℝ u) :
    partialD (fun x => u (x i)) j = fun x => deriv u (x i) * kr i j := by
  funext x
  let p : Space3 →L[ℝ] ℝ := EuclideanSpace.proj i
  change fderiv ℝ (u ∘ p) x (axis j) = _
  rw [((hu (p x)).hasDerivAt.comp_hasFDerivAt x p.hasFDerivAt).fderiv]
  simp [p, axis, kr, EuclideanSpace.proj, PiLp.single_apply, mul_comm]

theorem single (i : Axis) (u : ℝ → ℝ) (hu : Differentiable ℝ u)
    (h : ⇑f =ᶠ[𝓝 0] fun x => u (x i)) :
    ⇑(transverseTest i i f) =ᶠ[𝓝 0] (0 : Function3) := by
  apply (transverse h i i).trans
  refine Eventually.of_forall fun x => ?_
  have hd (j : Axis) (hj : j ≠ i) : partialD (fun y => u (y i)) j = 0 := by
    simp [along i j u hu, kr, Ne.symm hj]
    rfl
  dsimp only
  rw [grad2, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp [kr]
  · intro j _ hj
    rw [hd j hj, partialD_zero]
    rfl

theorem separated (u v : ℝ → ℝ) (hu : Differentiable ℝ u) (hv : Differentiable ℝ v)
    (k : Axis) : partialD (fun x => u (x 0) * v (x 1)) k =
      fun x => u (x 0) * (deriv v (x 1) * kr 1 k) + v (x 1) * (deriv u (x 0) * kr 0 k) := by
  funext x
  have hd (a : Axis) (w : ℝ → ℝ) (hw : Differentiable ℝ w) :
      Differentiable ℝ (fun y : Space3 => w (y a)) :=
    hw.comp (EuclideanSpace.proj a : Space3 →L[ℝ] ℝ).differentiable
  rw [partialD_mul (hd 0 u hu x) (hd 1 v hv x), along _ _ u hu, along _ _ v hv]

theorem mixed (h : ⇑f =ᶠ[𝓝 0] fun x => Real.sin (x 0) * Real.sin (x 1)) :
    ⇑(transverseTest 0 1 f) =ᶠ[𝓝 0] fun x => -(Real.cos (x 0) * Real.cos (x 1)) := by
  have ha := Real.differentiable_sin
  have hb := Real.differentiable_cos
  apply (transverse h 0 1).trans
  refine Eventually.of_forall fun x => ?_
  simp [kr, separated _ _ ha ha, separated _ _ ha hb, Real.deriv_sin, Real.deriv_cos, mul_comm]

theorem last (h : ⇑f =ᶠ[𝓝 0] fun x => -(Real.cos (x 0) * Real.cos (x 1))) :
    transverseTest 2 2 f 0 = 2 := by
  have ha := Real.differentiable_sin
  have hb := Real.differentiable_cos
  let g : Function3 := fun x => Real.cos (x 0) * Real.cos (x 1)
  have hl : partialD g 0 = -(fun x : Space3 => Real.sin (x 0) * Real.cos (x 1)) := by
    funext x
    simp [g, kr, separated _ _ hb hb, Real.deriv_cos, mul_comm]
  have hr : partialD g 1 = -(fun x : Space3 => Real.cos (x 0) * Real.sin (x 1)) := by
    funext x
    simp [g, kr, separated _ _ hb hb, Real.deriv_cos]
  change ⇑f =ᶠ[𝓝 0] -g at h
  rw [(transverse h 2 2).eq_of_nhds]
  simp [grad2, Fin.sum_univ_three, kr, hl, hr, separated _ _ ha hb, separated _ _ hb ha,
    Real.deriv_sin, Real.deriv_cos]
  ring

end LocalBlock
end QG.Geometry
