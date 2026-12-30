import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingInverseIncrement
import QG.Scalar.Geometry.Flow.TangentAmplitude
import QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointHamiltonian

/-! Physical amplitude residual from an energy residual and an earlier inverse-momentum trace. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Canonical.BH.RegularFlow QG.Scalar.Geometry Set
open QG.Scalar.Geometry.Dirichlet (normAmp_sub_le_add)
open private xWeight_zero_eq from QG.Scalar.Geometry.Flow.AmplitudeCurve
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.TangentAmplitude
open private weighted_norm_sq_le normAmp_add_bound normAmp_complex_smul
  from QG.Scalar.Measurements.Survey.Apparatus.PilotEndpointHamiltonian

set_option autoImplicit false

private theorem toAmp_twice_weight (c : Constants) (u : Amp) :
    toAmp c (toAmp c u) =
      weightedAmp u (fun k => ((Real.sqrt (c.hbar * ‖k‖))⁻¹)^2) := by
  funext k
  simp only [toAmp, weightedAmp, pow_two, smul_smul]

private theorem toAmp_twice_inverse (c : Constants) (u : Amp) :
    toAmp c (toAmp c u) = ((c.hbar⁻¹ : ℝ) : ℂ) • weightedAmp u (fun k => ‖k‖⁻¹) := by
  rw [toAmp_twice_weight]
  funext k i
  have h (k : Space3) :
      ((Real.sqrt (c.hbar * ‖k‖))⁻¹)^2 = c.hbar⁻¹ * ‖k‖⁻¹ := by
    rw [inv_pow, Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg k)),
      mul_inv_rev, mul_comm]
  simp only [weightedAmp, Pi.smul_apply, Complex.real_smul, smul_eq_mul, h,
    Complex.ofReal_mul, mul_assoc]

/-- The squared amplitude residual is controlled by the ordinary residual and
the full inverse multiplier at an earlier time, including the flight increment. -/
theorem pilotGrazingAmplitude_residual {c : Constants}
    {a b : ℝ} {f g : ℝ → Amp} {M : ℝ}
    (hs : ∀ t ∈ Icc a b, X 0 (f t))
    (hg : ∀ t ∈ Icc a b, X 2 (g t) ∧ normAmp (g t) ≤ M)
    (hd : ∀ t ∈ Icc a b, HasDerivWithinAt (coordinates 0 ∘ f)
      (coordinates 0 (vectorField (g t))) (Icc a b) t)
    (t s : ℝ) (ht : t ∈ Icc a b) (hu : s ∈ Icc a b)
    (ht' : Amplitude (toAmp c (f t))) (hs' : Amplitude (toAmp c (toAmp c (f s))))
    {v : Amp} (hv : X 0 v) (hv' : Amplitude (toAmp c v)) (hv'' : Amplitude (toAmp c (toAmp c v))) :
    normAmp (toAmp c v - toAmp c (f t)) ^ 2 ≤ normAmp (v - f t) *
      (normAmp (toAmp c (toAmp c v)) + normAmp (toAmp c (toAmp c (f s))) +
        c.hbar⁻¹ * (Real.sqrt (Fintype.card Component) * M * |t-s|)) := by
  obtain ⟨hInverse, hInverseBound⟩ := pilotGrazingInverse_increment hs hg hd t s ht hu
  have hIncrement : Amplitude (toAmp c (toAmp c (f t - f s))) := by
    rw [toAmp_twice_inverse]
    exact amplitude_smul _ hInverse
  have hIncrementBound : normAmp (toAmp c (toAmp c (f t - f s))) ≤
      c.hbar⁻¹ * (Real.sqrt (Fintype.card Component) * M * |t - s|) := by
    rw [toAmp_twice_inverse, normAmp_complex_smul hInverse, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr c.quantum.le)]
    exact mul_le_mul_of_nonneg_left hInverseBound (inv_nonneg.mpr c.quantum.le)
  have hFlight : toAmp c (toAmp c (f t)) =
      toAmp c (toAmp c (f t - f s)) + toAmp c (toAmp c (f s)) := by
    rw [toAmp_sub_eq, toAmp_sub_eq, sub_add_cancel]
  have ht'' : Amplitude (toAmp c (toAmp c (f t))) := by
    rw [hFlight]
    exact amplitude_add hIncrement hs'
  have hArrivalBound : normAmp (toAmp c (toAmp c (f t))) ≤
      normAmp (toAmp c (toAmp c (f s))) +
        c.hbar⁻¹ * (Real.sqrt (Fintype.card Component) * M * |t - s|) := by
    rw [hFlight]
    refine (normAmp_add_bound hIncrement hs').trans ?_
    rw [add_comm (normAmp (toAmp c (toAmp c (f t - f s))))]
    exact add_le_add_right hIncrementBound _
  have hResidual : Amplitude (v - f t) := by
    exact amplitude_sub
      (by simpa only [X, xWeight_zero_eq] using hv)
      (by simpa only [X, xWeight_zero_eq] using hs t ht)
  have hFirst : Amplitude (toAmp c (v - f t)) := by
    rw [toAmp_sub_eq]
    exact amplitude_sub hv' ht'
  have hSecond :
      Amplitude (weightedAmp (v - f t) (fun k => ((Real.sqrt (c.hbar * ‖k‖))⁻¹)^2)) := by
    rw [← toAmp_twice_weight, toAmp_sub_eq, toAmp_sub_eq]
    exact amplitude_sub hv'' ht''
  have hInterpolation := weighted_norm_sq_le hResidual hFirst hSecond (fun _ => rfl)
  change normAmp (toAmp c (v - f t)) ^ 2 ≤ _ at hInterpolation
  rw [← toAmp_twice_weight, toAmp_sub_eq, toAmp_sub_eq] at hInterpolation
  refine hInterpolation.trans (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))
  rw [add_assoc]
  exact (normAmp_sub_le_add hv'' ht'').trans (add_le_add_right hArrivalBound _)

end QG.Scalar.Measurements.Stations
