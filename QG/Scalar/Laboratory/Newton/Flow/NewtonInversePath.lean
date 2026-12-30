import QG.Scalar.Laboratory.Newton.Flow.NewtonInverseFrequency
import QG.Scalar.Laboratory.Newton.Shear.NewtonWeightedIncrements
import QG.Scalar.Geometry.Flow.FlowSelection

/-! Propagation of the inverse-frequency norm along a solved Newton path. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory

open ScalarModel Boson Geometry.Dirichlet
open private amplitude_congr normAmp_congr from QG.Scalar.Geometry.Flow.FlowSelection

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private theorem inverse_velocity {g : Amp} (hg : Amplitude g) :
    Amplitude (weightAmp newtonInverseFrequency (vectorField g)) ∧
      normAmp (weightAmp newtonInverseFrequency (vectorField g)) = normAmp g := by
  have heq : weightAmp newtonInverseFrequency (vectorField g) =ᵐ[volume] (-Complex.I) • g := by
    filter_upwards [Measure.ae_ne (volume : Measure Space3) (0 : Space3)] with k hk
    funext i
    have hK : (‖k‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hk)
    simp only [weightAmp, newtonInverseFrequency, vectorField, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_inv]
    calc
      _ = -Complex.I * ((‖k‖ : ℂ)⁻¹ * (‖k‖ : ℂ)) * g k i := by ring
      _ = _ := by rw [inv_mul_cancel₀ hK, mul_one]
  have hs := amplitude_smul (-Complex.I) hg
  refine ⟨(amplitude_congr heq).mpr hs, ?_⟩
  rw [normAmp_congr heq, ← ampLp_norm hs, ampLp_smul _ hg, norm_smul,
    norm_neg, Complex.norm_I, one_mul, ampLp_norm hg]

/-- A uniform physical gradient bound propagates the inverse-frequency
norm on both sides of the initial date. -/
theorem newton_inverse_path {ρ T M R : ℝ} {grad : Amp → Amp} {z : Amp} {y : ℝ → Amp}
    (hsolves : solves ρ grad z y T) (hT : 0 ≤ T) (hM : 0 ≤ M) (_hz : X 2 z)
    (hInitial : Amplitude (weightAmp newtonInverseFrequency z))
    (hInitialBound : normAmp (weightAmp newtonInverseFrequency z) ≤ R)
    (hgrad : ∀ t, |t| ≤ T → X 2 (grad (y t)) ∧ normAmp (grad (y t)) ≤ M) :
    ∀ t, |t| ≤ T → Amplitude (weightAmp newtonInverseFrequency (y t)) ∧
      normAmp (weightAmp newtonInverseFrequency (y t)) ≤ R + M * |t| := by
  have hw : Measurable newtonInverseFrequency := measurable_norm.inv
  have hnonneg (k : Space3) : 0 ≤ newtonInverseFrequency k := inv_nonneg.mpr (norm_nonneg k)
  let v (t : ℝ) : Amp := vectorField (grad (y t))
  have hv (t : ℝ) (ht : |t| ≤ T) :
      Amplitude (weightAmp newtonInverseFrequency (v t)) ∧
        normAmp (weightAmp newtonInverseFrequency (v t)) ≤ M := by
    obtain ⟨hg, hNorm⟩ := hgrad t ht
    obtain ⟨hvAmp, hvNorm⟩ := inverse_velocity (amplitude_norm_of_X hg).1
    exact ⟨hvAmp, hvNorm.le.trans hNorm⟩
  have hInc := newton_weighted_increments (y := y) (v := v) hw hnonneg hM
    (fun t ht => (hsolves.2 t (abs_le.mp ht)).2.1 0)
    (fun t ht => vectorField_X0 (hgrad t ht).1)
    (fun t ht => solves_coordinates_hasDerivAt hsolves 0 t (abs_le.mp ht)) hv
  have hEq : weightAmp newtonInverseFrequency (y 0) =ᵐ[volume] weightAmp newtonInverseFrequency z :=
    hsolves.1.mono fun k hk => by simp only [weightAmp, hk]
  have hZero := (amplitude_congr hEq).mpr hInitial
  have hZeroBound := (normAmp_congr hEq).le.trans hInitialBound
  intro t ht
  obtain ⟨hStep, hStepBound⟩ := hInc t ht 0 (by simpa)
  let f := weightAmp newtonInverseFrequency (y t - y 0)
  let g := weightAmp newtonInverseFrequency (y 0)
  have hSum : f + g = weightAmp newtonInverseFrequency (y t) := by
    simp only [f, g, weightAmp_sub, sub_add_cancel]
  rw [← hSum]
  have hValid : Amplitude (f + g) := amplitude_add hStep hZero
  refine ⟨hValid, ?_⟩
  rw [← ampLp_norm hValid, ampLp_add hStep hZero]
  refine (norm_add_le _ _).trans ?_
  rw [ampLp_norm hStep, ampLp_norm hZero, add_comm]
  exact add_le_add hZeroBound (by simpa only [sub_zero] using hStepBound)

end QG.Scalar.Laboratory
