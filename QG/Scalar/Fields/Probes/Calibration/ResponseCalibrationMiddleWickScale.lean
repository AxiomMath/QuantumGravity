import QG.Scalar.Fields.Probes.Calibration.ResponseCalibrationMiddleWickExpansion

/-! Match the unscaled basis coordinates to the divided Wick convention. -/

noncomputable section
open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson Removal

variable {J : Type*} {I : J → Type*} (e : ∀ j, I j → Amp)

private theorem indexedProbe_scale (r : ℝ) (A : List (Σ j, I j)) (z : Modes A.length) :
    responseCalibrationIndexedProbe e r A z =
      ((r⁻¹ : ℝ) : ℂ)^A.length * responseCalibrationIndexedProbe e 1 A z := by
  induction A with
  | nil => simp [responseCalibrationIndexedProbe]
  | cons a as ih =>
    simp only [responseCalibrationIndexedProbe, Function.comp_apply, responseCalibration_joinedProbe,
      List.length_cons, inv_one, Complex.ofReal_one, one_mul, ih, pow_succ]
    ring

private theorem indexedModeProbe_scale {k : ℕ} (r : ℝ) (P : Fin k → Σ j, I j)
    (z : Modes k) :
    responseCalibrationIndexedModeProbe e r P z =
      ((r⁻¹ : ℝ) : ℂ)^k * responseCalibrationIndexedModeProbe e 1 P z := by
  unfold responseCalibrationIndexedModeProbe
  rw [Function.comp_apply, indexedProbe_scale]
  simp only [Function.comp_apply]
  congr 1
  rw [List.length_ofFn]

/-- A Cartesian product of divided removal probes has one inverse power
of the radius per leg. For this middle term the exponent is five. -/
theorem responseCalibration_wickKernel_scale (he : ∀ j a, Amplitude (e j a))
    {k l : ℕ} (r : ℝ) (P : Fin k → Σ j, I j) (Q : Fin l → Σ j, I j) :
    responseCalibrationWickKernel e he r P Q =
      (((r⁻¹ : ℝ) : ℂ)^(k+l)) • responseCalibrationWickKernel e he 1 P Q := by
  let α : ℂ := ((r⁻¹ : ℝ) : ℂ)^(k+l)
  have hSmul := Lp.coeFn_smul α (responseCalibrationWickKernel e he 1 P Q)
  apply Lp.ext
  have hRep (a : ℝ) :
      (responseCalibrationWickKernel e he a P Q : Modes l × Modes k → ℂ)
        =ᵐ[(dm l).prod (dm k)] fun z =>
          conj (responseCalibrationIndexedModeProbe e a Q z.1) *
            conj (conj (responseCalibrationIndexedModeProbe e a P z.2)) := by
    unfold responseCalibrationWickKernel
    exact MemLp.coeFn_toLp _
  filter_upwards [hSmul, hRep r, hRep 1] with z hs hr h₁
  rw [hs, hr, Pi.smul_apply, h₁]
  dsimp only [α]
  rw [indexedModeProbe_scale e r Q, indexedModeProbe_scale e r P]
  simp only [smul_eq_mul, RCLike.conj_conj,
    map_mul, map_pow, Complex.conj_ofReal, pow_add]
  ring

end QG.Scalar.Fields
