import QG.Scalar.Integration.LocalTests.RegisteredTensorRotation
import QG.Scalar.Scattering.Reserves.PhysicalDirectionFrame
import QG.Scalar.Geometry.Radial.Mesh.RadialMeshTTProjection

/-! Reduction of the incoming TT screen to the first axis at nonzero momentum. -/

noncomputable section

open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Integration.RegisteredTensor

open ScalarModel Boson.TensorTests QG.Scalar.Binding
open BindingInternalRotation (spatial)
open BindingSourceRotation (spinEntry spinWeight)
open Scattering (physicalDirectionFrame physicalDirectionFrame_scale_axis)
open QG.Scalar.Geometry (radialMeshFibreProjection_eq_of_screen)
open private spatial_inv spin_inner from QG.Scalar.BlackHoles.Binding.Vacancies.BindingInternalRotation
open private trialScreenProject trialScreenProject_screen
  from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialLocalScreenNorm

set_option autoImplicit false

/-- The Cartesian screen projection fixes every screened incident tensor at nonzero momentum. -/
theorem project_fixed {p : Space3} (hp : p ≠ 0) {v : Fibre} (hv : Screen p v) :
    trialScreenProject p v = v :=
  radialMeshFibreProjection_eq_of_screen hp hv

private theorem turn_scalar (G : VacancySO3) (v : Fibre) :
    turn G v sc = v sc := by
  simp [turn, sc, spinEntry, Fintype.sum_sum_type]

private theorem turn_norm_sq (G : VacancySO3) (v : Fibre) :
    (∑ d, ‖turn G v d‖ ^ 2) = ∑ d, ‖v d‖ ^ 2 := by
  let E : Spins 1 ≃ Component := Equiv.funUnique (Fin 1) Component
  have hMix (s : Spins 1) :
      (∑ t, spinWeight (spatial G) s t • v (E t)) = turn G v (E s) := by
    rw [turn, ← E.sum_comp (fun d => spinEntry (spatial G) (E s) d * v d)]
    simp only [spinWeight, Fin.prod_univ_one, smul_eq_mul]
    rfl
  have h := congrArg Complex.re (spin_inner G (v ∘ E) (v ∘ E))
  simp only [Function.comp_apply, hMix, Complex.re_sum, inner_self_eq_norm_sq_to_K,
    RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re] at h
  calc
    _ = ∑ s, ‖turn G v (E s)‖ ^ 2 := (E.sum_comp (fun d => ‖turn G v d‖ ^ 2)).symm
    _ = ∑ s, ‖v (E s)‖ ^ 2 := h
    _ = _ := E.sum_comp (fun d => ‖v d‖ ^ 2)

private theorem screen_axis_tensor {r : ℝ} (hr : r ≠ 0) {w : Fibre}
    (hw : Screen (r • axis 0) w) (hs : w sc = 0) :
    w = axialTensor (w (tt 1 1)) (w (tt 1 2)) := by
  have hrow (j : Axis) : w (tt 0 j) = 0 := by
    have h : (r : ℂ) * w (tt 0 j) = 0 := by
      simpa [Fin.sum_univ_three, axis, PiLp.smul_apply, Pi.single_apply] using hw.2.2 j
    exact (mul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hr)
  have hcol (i : Axis) : w (tt i 0) = 0 := (hw.1 i 0).trans (hrow i)
  have hdiag : w (tt 2 2) = -w (tt 1 1) := by
    have h := hw.2.1
    rw [Fin.sum_univ_three, hrow 0, zero_add] at h
    linear_combination h
  funext d
  rcases d with ⟨i, j⟩ | ⟨⟩
  · change w (tt i j) = _
    fin_cases i <;> fin_cases j <;>
      first | exact hrow _ | exact hcol _ | rfl | exact hw.1 2 1 | exact hdiag
  · exact hs

private theorem axialTensor_norm_sq (x y : ℂ) :
    (∑ d, ‖axialTensor x y d‖ ^ 2) = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  simp [axialTensor, Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_three]
  ring

/-- Rotate a screened incident tensor with vanishing scalar slot to its plus and
cross components at the first axis, preserving power and squared norm. -/
theorem exists_axial (a : ℝ) (j : ℕ) {p : Space3} (hp : p ≠ 0) {v : Fibre}
    (hv : Screen p v) (hs : v sc = 0) :
    ∃ x y : ℂ, power a j p v = power a j (‖p‖ • axis 0) (axialTensor x y) ∧
      (∑ d, ‖v d‖ ^ 2) = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  let G := (physicalDirectionFrame p)⁻¹
  let w := turn G v
  have haxis : spatial G p = ‖p‖ • axis 0 := by
    change spatial (physicalDirectionFrame p)⁻¹ p = _
    rw [spatial_inv]
    apply (spatial (physicalDirectionFrame p)).injective
    rw [LinearIsometryEquiv.apply_symm_apply, map_smul, physicalDirectionFrame_scale_axis hp]
  have hscreen : Screen (‖p‖ • axis 0) w := by
    have h := trialScreenProject_screen (spatial G p) w
    change Screen (spatial G p) (trialScreenProject (spatial G p) (turn G v)) at h
    rw [project_rotation, project_fixed hp hv, haxis] at h
    exact h
  have hscalar : w sc = 0 := (turn_scalar G v).trans hs
  have haxial := screen_axis_tensor (norm_ne_zero_iff.mpr hp) hscreen hscalar
  refine ⟨w (tt 1 1), w (tt 1 2), ?_, ?_⟩
  · calc
      _ = power a j (spatial G p) w := (power_rotation a j G p v).symm
      _ = _ := by
        rw [haxis]
        exact congrArg (power a j (‖p‖ • axis 0)) haxial
  · calc
      _ = ∑ d, ‖w d‖ ^ 2 := (turn_norm_sq G v).symm
      _ = ∑ d, ‖axialTensor (w (tt 1 1)) (w (tt 1 2)) d‖ ^ 2 :=
        congrArg (fun u : Fibre => ∑ d, ‖u d‖ ^ 2) haxial
      _ = _ := axialTensor_norm_sq _ _


end QG.Scalar.Integration.RegisteredTensor
