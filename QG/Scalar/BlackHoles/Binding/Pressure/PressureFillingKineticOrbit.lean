import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingEnergyFilter
import QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingOrbitIntegral

/-! Physical free-flight and translation formulas for the two preliminary kinetic filters. -/

noncomputable section

open MeasureTheory QG.ScalarModel QG.Boson QG.Recognition QG.Spectral Set
open scoped FourierTransform InnerProductSpace SchwartzMap

namespace QG.Scalar.Binding.PressureFillingKineticOrbit

open PressureFillingEnergyFilter
open PressureFillingNeutralFilter (filtered filterSymbol filterSymbol_bb)
open PressureFillingNeutralSpectral (momentumFrequency translation singlet rotation)
open PressureFillingMomentumBump
open PressureFillingOrbitIntegral
open private frequency_measurable rotation_integrable from QG.Scalar.BlackHoles.Binding.Pressure.PressureFillingNeutralSpectral

variable {c : Constants} (x : Realized c)

/-- The actual dimensionful short flight corresponding to the energy Fourier variable. -/
def energyTime (c : Constants) (A : ℝ) (t : ℝ) : ℝ := 2 * Real.pi * A * c.length * t

private def energyAddress (c : Constants) (A : ℝ) (t : ℝ) : Four :=
  (-energyTime c A t, 0)

/-- The centre contributes only a scalar phase, keeping the time profile supported. -/
def energyWeight (η : 𝓢(ℝ, ℂ)) (A e t : ℝ) : ℂ :=
  Complex.exp (Complex.I * (2 * Real.pi * A * e * t : ℝ)) * η t

theorem energyWeight_norm (η : 𝓢(ℝ, ℂ)) (A e t : ℝ) : ‖energyWeight η A e t‖ = ‖η t‖ := by
  rw [energyWeight, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]

private theorem energyWeight_continuous (η : 𝓢(ℝ, ℂ)) (A e : ℝ) :
    Continuous (energyWeight η A e) := by
  unfold energyWeight
  fun_prop

private theorem energyWeight_integrable (η : 𝓢(ℝ, ℂ)) (A e : ℝ) :
    Integrable (energyWeight η A e) :=
  η.integrable.norm.mono' (energyWeight_continuous η A e).aestronglyMeasurable
    (ae_of_all _ fun t => (energyWeight_norm η A e t).le)

private theorem energyAddress_continuous (c : Constants) (A : ℝ) : Continuous (energyAddress c A) := by
  unfold energyAddress energyTime
  fun_prop

private theorem energyOrbit_eq (A t : ℝ) (v : x.H.E) :
    (freeOrbit x.F c.quantum).V (energyAddress c A t) v = x.F.free (energyTime c A t) v :=
  translations_time x.F _ _

private theorem energySymbol_integral (η : 𝓢(ℝ, ℂ)) (A e : ℝ) (q : Four) :
    energySymbol c η A e q = ∫ t, energyWeight η A e t * character c.hbar (energyAddress c A t) q := by
  rw [energySymbol, SchwartzMap.fourier_coe, Real.fourier_real_eq_integral_exp_smul]
  apply integral_congr_ae
  refine ae_of_all _ fun t => ?_
  dsimp only
  rw [energyWeight, character, smul_eq_mul]
  conv_rhs => rw [mul_assoc, mul_comm (η t), ← mul_assoc, ← Complex.exp_add]
  congr 2
  simp only [bodyEnergy, energyAddress, energyTime, inner_zero_left, sub_zero]
  push_cast
  ring

/-- The original energy filter is a scalar-weighted average of the same physical
free evolution. This retains the cutoff of the time profile. -/
theorem energyFilter_integral (η : 𝓢(ℝ, ℂ)) (A e : ℝ) (v : x.H.E) :
    energyFilter x η A e v = ∫ t, energyWeight η A e t • x.F.free (energyTime c A t) v := by
  rw [energyFilter, bounded_eq_orbit_integral x (energyAddress_continuous c A)
    (energyWeight_continuous η A e) (energyWeight_integrable η A e) (energySymbol_bb c η A e)
    (energySymbol_integral η A e)]
  exact integral_congr_ae (ae_of_all _ fun t => by rw [orbitIntegrand, energyOrbit_eq])

private def momentumAddress (c : Constants) (A : ℝ) (z : Space3) : Four :=
  (0, c.length • (A • z))

private theorem momentumAddress_continuous (c : Constants) (A : ℝ) : Continuous (momentumAddress c A) := by
  unfold momentumAddress
  fun_prop

private theorem momentumWeight_continuous (r : ℝ) :
    Continuous (fun z => (momentumBump r z : ℂ)) :=
  Complex.continuous_ofReal.comp (momentumBump_smooth r).continuous

private theorem momentumWeight_integrable {r : ℝ} (hr : 0 < r) :
    Integrable (fun z => (momentumBump r z : ℂ)) :=
  Complex.ofRealCLM.integrable_comp (momentumBump_integrable hr)

private theorem momentumOrbit_eq (A : ℝ) (z : Space3) (v : x.H.E) :
    (freeOrbit x.F c.quantum).V (momentumAddress c A z) v = translation x (-(A • z)) v := by
  simp only [translation, momentumAddress, smul_neg, neg_smul, neg_neg]

private theorem momentumSymbol_integral (r A : ℝ) (q : Four) :
    filterSymbol r A (momentumFrequency (c := c) q) = ∫ z,
      (momentumBump r z : ℂ) * character c.hbar (momentumAddress c A z) q := by
  rw [filterSymbol, Real.fourier_eq']
  apply integral_congr_ae
  refine ae_of_all _ fun z => ?_
  dsimp only
  rw [smul_eq_mul, mul_comm, character]
  congr 2
  simp only [momentumAddress, zero_mul, zero_sub,
    real_inner_smul_left, real_inner_smul_right, momentumFrequency]
  push_cast
  field_simp [Real.pi_ne_zero, c.quantum.ne']

/-- The same radial spectral filter averages actual translations of the
Haar-projected input. Its translation offset stays in the momentum bump. -/
theorem filtered_integral {r : ℝ} (hr : 0 < r) (A : ℝ) (v : x.H.E) :
    filtered x r A v = ∫ z, (momentumBump r z : ℂ) • translation x (-(A • z)) (singlet x v) := by
  have hf : IsBoundedBorel (filterSymbol r A ∘ momentumFrequency (c := c)) :=
    ⟨(filterSymbol_bb hr A).1.comp frequency_measurable,
      (filterSymbol_bb hr A).2.choose, fun q => (filterSymbol_bb hr A).2.choose_spec _⟩
  rw [filtered, PressureFillingNeutralSpectral.momentumPVM,
    marginalBounded _ frequency_measurable (filterSymbol_bb hr A),
    bounded_eq_orbit_integral x (momentumAddress_continuous c A) (momentumWeight_continuous r)
      (momentumWeight_integrable hr) hf (momentumSymbol_integral r A)]
  exact integral_congr_ae (ae_of_all _ fun z => by rw [orbitIntegrand, momentumOrbit_eq])

private theorem read_weighted_le {Z E : Type*} [MeasurableSpace Z] {ν : Measure Z}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : x.H.E →L[ℂ] E) {w : Z → ℂ} {v : Z → x.H.E} {b : ℝ}
    (hw : Integrable w ν) (hv : Integrable (fun z => w z • v z) ν)
    (h : ∀ z, w z ≠ 0 → ‖T (v z)‖ ≤ b) :
    ‖T (∫ z, w z • v z ∂ν)‖ ≤ (∫ z, ‖w z‖ ∂ν) * b := by
  rw [← T.integral_comp_comm hv]
  have hNorm (z : Z) : ‖T (w z • v z)‖ ≤ ‖w z‖ * b := by
    rw [map_smul, norm_smul]
    by_cases hz : w z = 0
    · simp [hz]
    · exact mul_le_mul_of_nonneg_left (h z hz) (norm_nonneg _)
  exact (norm_integral_le_of_norm_le (hw.norm.mul_const b) (ae_of_all _ hNorm)).trans_eq
    (integral_mul_const _ _)

/-- The preliminary filtered vector retains the original short-flight bound.
Only the L¹ masses of the two fixed profiles multiply the error. The exterior
read can include any later fixed linear maps on the same carrier. -/
theorem kineticFilter_read {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (T : x.H.E →L[ℂ] E) {r τ A e B : ℝ} (hr : 0 < r) (η : 𝓢(ℝ, ℂ))
    (hη : tsupport η ⊆ Icc (-τ) τ) (v : x.H.E)
    (hLocal : ∀ (t : ℝ) (z : Space3) (g : VacancySO3), |t| ≤ τ → ‖z‖ < r →
      ‖T (x.F.free (energyTime c A t) (translation x (-(A • z)) (rotation x g v)))‖ ≤ B) :
    ‖T (energyFilter x η A e (filtered x r A v))‖ ≤
      (∫ t, ‖η t‖) * (∫ z, momentumBump r z) * B := by
  have hTime : Integrable (fun t => energyWeight η A e t •
      x.F.free (energyTime c A t) (filtered x r A v)) := by
    convert orbitIntegrand_integrable x (energyAddress_continuous c A)
      (energyWeight_continuous η A e) (energyWeight_integrable η A e) (filtered x r A v) using 1
    funext t
    rw [orbitIntegrand, energyOrbit_eq]
  rw [energyFilter_integral]
  have hT : ∀ t, energyWeight η A e t ≠ 0 →
      ‖T (x.F.free (energyTime c A t) (filtered x r A v))‖ ≤ (∫ z, momentumBump r z) * B := by
    intro t ht
    have ht' : |t| ≤ τ := abs_le.mpr (hη (subset_closure (show t ∈ Function.support η from
      fun hz => ht (by simp [energyWeight, hz]))))
    let U := T.comp (x.F.free (energyTime c A t))
    change ‖U (filtered x r A v)‖ ≤ _
    rw [filtered_integral x hr]
    have hSpace : Integrable (fun z => (momentumBump r z : ℂ) •
        translation x (-(A • z)) (singlet x v)) := by
      convert orbitIntegrand_integrable x (momentumAddress_continuous c A)
        (momentumWeight_continuous r) (momentumWeight_integrable hr) (singlet x v) using 1
      funext z
      rw [orbitIntegrand, momentumOrbit_eq]
    refine (read_weighted_le x U (b := B) (momentumWeight_integrable hr) hSpace (fun z hz => ?_)).trans_eq ?_
    · have hz' : ‖z‖ < r := (momentumBump_pos_iff hr z).mp
        (lt_of_le_of_ne (momentumBump_nonneg r z) (Ne.symm (Complex.ofReal_ne_zero.mp hz)))
      let V := U.comp (unitaryOp (translation x (-(A • z))))
      change ‖V (singlet x v)‖ ≤ B
      rw [singlet, ← V.integral_comp_comm (rotation_integrable x v)]
      exact (norm_integral_le_of_norm_le (integrable_const B)
        (ae_of_all _ fun g => hLocal t z g ht' hz')).trans_eq (by simp)
    · simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (momentumBump_nonneg r _)]
  refine (read_weighted_le x T (energyWeight_integrable η A e) hTime hT).trans_eq ?_
  simp_rw [energyWeight_norm, mul_assoc]

end QG.Scalar.Binding.PressureFillingKineticOrbit
