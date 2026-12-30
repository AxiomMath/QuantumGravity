import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProjectedDilation

/-! Transfer the radial weights of the projected cubic to its strong input and test legs. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open private weighted_amp_of_bound from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude
open private weight_shiftAmp from QG.Boson.Removal.Spin
open private strongWeight strongWeight_pos shearShell from
  QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel
open private trialEinsteinStrongSymbol from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

/-- The inverse square of the bracket preserves the amplitude domain. -/
theorem orbit_projected_inverse_weight_valid {z : Amp} (hz : Amplitude z) :
    Amplitude (weightedAmp z fun k => (bracket k ^ 2)⁻¹) := by
  have hb : Continuous (fun k : Space3 => bracket k) := by
    unfold bracket
    fun_prop
  apply weighted_amp_of_bound hz (w := fun k => (bracket k ^ 2)⁻¹)
    (hb.pow 2).measurable.inv (C := 1) zero_le_one
  intro k
  rw [abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
  exact inv_le_one_of_one_le₀ (one_le_pow₀ (QG.Geometry.one_le_bracket k))

private theorem projected_weight_shift_rep (ω : Space3 → ℝ) (hEven : ∀ k, ω (-k) = ω k)
    {f : Amp} (hf : Amplitude f) (hw : Amplitude (weightAmp ω f)) :
    frameRep (shift (weightAmp ω f)) =ᵐ[volume] weightAmp ω (frameRep (shift f)) := by
  filter_upwards [shift_rep hf, shift_rep hw] with k hfRep hwRep
  exact hwRep.trans ((congrFun (weight_shiftAmp ω hEven f) k).symm.trans
    (congrArg ((ω k : ℂ) • ·) hfRep.symm))

private theorem projected_bracket_sq (k : Space3) : bracket k ^ 2 = strongWeight k :=
  Real.sq_sqrt (by positivity)

private theorem projected_strong_input_rep {x : Amp} (hx : Amplitude x) (h₂ : X 2 x) :
    frameRep (trialStrongWhiteInput (coordinates 2 x)) =ᵐ[volume]
      weightAmp strongWeight (frameRep (shift x)) := by
  have hWeight : xWeight 2 x = weightAmp strongWeight x := by
    funext k
    simp only [xWeight, weightedAmp, weightAmp, projected_bracket_sq, Complex.coe_smul]
  rw [trialStrongWhiteInput_coordinates h₂, hWeight]
  exact projected_weight_shift_rep strongWeight (fun k => by simp only [strongWeight, norm_neg])
    hx (hWeight ▸ h₂)

private theorem projected_strong_test_rep {z : Amp} (hz : Amplitude z)
    (ht : Amplitude (weightAmp (fun k => ‖k‖) z)) :
    frameRep (shift (weightAmp (fun k => ‖k‖) z)) =ᵐ[volume]
      weightAmp (fun k => ‖k‖ * strongWeight k)
        (frameRep (shift (weightedAmp z fun k => (bracket k^2)⁻¹))) := by
  let y := weightedAmp z fun k => (bracket k^2)⁻¹
  have hWeight : weightAmp (fun k => ‖k‖ * strongWeight k) y = weightAmp (fun k => ‖k‖) z := by
    funext k a
    simp only [y, weightAmp, weightedAmp, Pi.smul_apply, smul_eq_mul, Complex.real_smul,
      projected_bracket_sq, Complex.ofReal_mul, Complex.ofReal_inv]
    field_simp [Complex.ofReal_ne_zero.mpr (strongWeight_pos k).ne']
  rw [← hWeight]
  exact projected_weight_shift_rep (fun k => ‖k‖ * strongWeight k)
    (fun k => by simp only [strongWeight, norm_neg]) (orbit_projected_inverse_weight_valid hz)
    (hWeight.symm ▸ ht)

private theorem projected_symbol_legs (c : Constants) (k : Shell 3) (a : Spins 3) :
    trialEinsteinStrongSymbol c k a * (strongWeight (k 0) : ℂ) * (strongWeight (k 1) : ℂ) =
      trialEinsteinPlaneCubic c k a * ((‖k 2‖ * strongWeight (k 2) : ℝ) : ℂ) := by
  by_cases hk : k ∈ shearShell
  · simp only [trialEinsteinStrongSymbol, trialStrongShearSymbol, trialEinsteinPlaneCubic,
      indicator_of_mem hk, Complex.ofReal_div, Complex.ofReal_mul]
    field_simp [Complex.ofReal_ne_zero.mpr (strongWeight_pos (k 0)).ne',
      Complex.ofReal_ne_zero.mpr (strongWeight_pos (k 1)).ne']
  · simp only [trialEinsteinStrongSymbol, trialStrongShearSymbol, trialEinsteinPlaneCubic,
      indicator_of_notMem hk, zero_mul]

private theorem projected_strong_spin_ae (c : Constants) (j : ℕ) (B : ℝ)
    {x z : Amp} (hx : Amplitude x) (h₂ : X 2 x) (hz : Amplitude z)
    (ht : Amplitude (weightAmp (fun k => ‖k‖) z)) (a : Spins 3) :
    let u := trialStrongWhiteInput (coordinates 2 x)
    let w := shift (weightedAmp z fun k => (bracket k ^ 2)⁻¹)
    spinTriple (a 0) (a 1) (a 2)
      (fun k => (orbitUnitMask j (B⁻¹ • k) : ℂ) * trialEinsteinPlaneCubic c k a)
      (frameRep (shift x)) (frameRep (shift x)) (frameRep (shift (weightAmp (fun k => ‖k‖) z)))
    =ᵐ[volume] spinTriple (a 0) (a 1) (a 2)
      (fun k => (orbitUnitMask j (B⁻¹ • k) : ℂ) * trialEinsteinStrongSymbol c k a)
      (frameRep u) (frameRep u) (frameRep w) := by
  intro u w
  have hInput := projected_strong_input_rep hx h₂
  have hTest := projected_strong_test_rep hz ht
  filter_upwards [plane_leg_congr hInput 0, plane_leg_congr hInput 1, plane_leg_congr hTest 2]
    with p h₀ h₁ h₂'
  let k := planeTriple p
  let M := (orbitUnitMask j (B⁻¹ • k) : ℂ)
  change (M * trialEinsteinPlaneCubic c k a * frameRep (shift x) (k 0) (a 0) *
      frameRep (shift x) (k 1) (a 1) * frameRep (shift (weightAmp (fun q => ‖q‖) z)) (k 2) (a 2)) =
    M * trialEinsteinStrongSymbol c k a * frameRep u (k 0) (a 0) *
      frameRep u (k 1) (a 1) * frameRep w (k 2) (a 2)
  change frameRep u (k 0) = weightAmp strongWeight (frameRep (shift x)) (k 0) at h₀
  change frameRep u (k 1) = weightAmp strongWeight (frameRep (shift x)) (k 1) at h₁
  change frameRep (shift (weightAmp (fun q => ‖q‖) z)) (k 2) =
    weightAmp (fun q => ‖q‖ * strongWeight q) (frameRep w) (k 2) at h₂'
  rw [congrFun h₀ (a 0), congrFun h₁ (a 1), congrFun h₂' (a 2)]
  simp only [weightAmp, Pi.smul_apply, smul_eq_mul]
  calc
    _ = M * (trialEinsteinPlaneCubic c k a * ((‖k 2‖ * strongWeight (k 2) : ℝ) : ℂ)) *
        frameRep (shift x) (k 0) (a 0) * frameRep (shift x) (k 1) (a 1) * frameRep w (k 2) (a 2) := by
      ring
    _ = _ := by rw [← projected_symbol_legs]; ring

end QG.Scalar.Dynamics.Einstein
