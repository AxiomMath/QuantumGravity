import QG.Scalar.Fields.Peierls.WaitMomentumFourier
import QG.Scalar.Geometry.Dirichlet.AuxOrbit

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel MeasureTheory QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open scoped InnerProductSpace

open Filter QG.Geometry QG.Boson.Labels
open scoped ENNReal

open private angularFourierL2_schwartz from QG.Scalar.Fields.Peierls.WaitMomentumFourier
open private scalarL2_shiftTest from QG.Scalar.Geometry.Dirichlet.AuxOrbit
open private spectralMultiplier spectralMultiplier_ae from QG.Scalar.Geometry.Dirichlet.Plancherel

set_option autoImplicit false

private theorem angularShift_transform (x k : Space3) (f : Test) :
    transformSchwartz (shiftTest x f) k = cis ⟪k,x⟫_ℝ * transformSchwartz f k := by
  simp only [transformSchwartz_apply, ScalarModel.transform, shiftTest_apply]
  have hChange :
      (∫ y : Space3, Complex.exp (-Complex.I * (⟪k,y⟫_ℝ : ℂ)) * (f (y + x) : ℂ)) =
        ∫ y : Space3, Complex.exp (-Complex.I * (⟪k,y - x⟫_ℝ : ℂ)) * (f y : ℂ) := by
    simpa only [add_sub_cancel_right] using
      integral_add_right_eq_self
        (fun y : Space3 => Complex.exp (-Complex.I * (⟪k,y - x⟫_ℝ : ℂ)) * (f y : ℂ)) x
  have hPhase (y : Space3) :
      Complex.exp (-Complex.I * (⟪k,y - x⟫_ℝ : ℂ)) * (f y : ℂ) =
        cis ⟪k,x⟫_ℝ * (Complex.exp (-Complex.I * (⟪k,y⟫_ℝ : ℂ)) * (f y : ℂ)) := by
    simp only [inner_sub_right, Complex.ofReal_sub, mul_sub, neg_mul, sub_neg_eq_add,
      Complex.exp_add, cis]
    ring
  rw [hChange]
  simp_rw [hPhase, integral_const_mul]
  ring

/-- A physical translation by addition to the argument has the positive angular phase. -/
theorem flight_frame_time_angular_shift (x : Space3) (v : PhysicalL2) :
    ⇑(angularFourierL2 (realL2Shift x v)) =ᵐ[volume] fun k =>
      cis ⟪k,x⟫_ℝ * angularFourierL2 v k := by
  have hMeas : Measurable (fun k : Space3 => cis ⟪k,x⟫_ℝ) := by
    unfold cis
    fun_prop
  have hBound (k : Space3) : ‖cis ⟪k,x⟫_ℝ‖ ≤ 1 :=
    (Complex.norm_exp_I_mul_ofReal _).le
  let T := spectralMultiplier hMeas hBound
  have hT (u : FourierLp) : ⇑(T u) =ᵐ[volume] fun k => cis ⟪k,x⟫_ℝ * u k :=
    spectralMultiplier_ae hMeas hBound u
  have hDense : DenseRange scalarL2 :=
    SchwartzMap.denseRange_toLpCLM (E := Space3) (F := ℝ) (μ := (volume : Measure Space3))
      (p := 2) ENNReal.ofNat_ne_top
  have hSchwartz (f : Test) : ⇑(angularFourierL2 (scalarL2 f)) =ᵐ[volume] transformSchwartz f :=
    angularFourierL2_schwartz f
  have hEq : angularFourierL2 (realL2Shift x v) = T (angularFourierL2 v) := by
    refine hDense.induction_on
      (p := fun u => angularFourierL2 (realL2Shift x u) = T (angularFourierL2 u)) v
      (isClosed_eq (angularFourierL2.continuous.comp (realL2Shift x).continuous)
        (T.continuous.comp angularFourierL2.continuous)) ?_
    intro f
    rw [← scalarL2_shiftTest]
    apply Lp.ext
    filter_upwards [hSchwartz (shiftTest x f), hT (angularFourierL2 (scalarL2 f)), hSchwartz f]
      with k hShift hMult hFourier
    rw [hShift, hMult, hFourier]
    exact angularShift_transform x k f
  rw [hEq]
  exact hT (angularFourierL2 v)

end QG.Scalar.Fields
