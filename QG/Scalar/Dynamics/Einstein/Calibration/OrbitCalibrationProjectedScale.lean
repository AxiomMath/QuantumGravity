import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProjectedIntegral
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationBankMask
import QG.Scalar.Laboratory.Newton.Shear.NewtonShearDilation

/-! The plane integral under simultaneous dilation of its three inputs. -/

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Scattering Scattering.ParticleCalibration
open private shearShell from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel
open private fastShear_coefficient_scale from QG.Scalar.Scattering.DatedPackets.FastShearScale
open private dilation_power from QG.Scalar.Laboratory.Newton.Shear.NewtonShearDilation

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

local instance : (volume : Measure (Space3 × Space3)).IsAddHaarMeasure := by
  rw [Measure.volume_eq_prod]
  exact Measure.prod.instIsAddHaarMeasure _ _

private def projectedPhysicalSymbol (c : Constants) (j : ℕ) (B : ℝ)
    (k : Shell 3) (a : Spins 3) : ℂ :=
  (orbitUnitMask j (B⁻¹ • k) : ℂ) * trialEinsteinPlaneCubic c k a

private def projectedUnitSymbol (c : Constants) (j : ℕ) (k : Shell 3) (a : Spins 3) : ℂ :=
  (orbitUnitMask j k : ℂ) * trialEinsteinPlaneCubic c k a

private theorem projected_plane_cubic_scale (c : Constants) {B : ℝ} (hB : 0 < B)
    (k : Shell 3) (a : Spins 3) :
    (B : ℂ)^2 * trialEinsteinPlaneCubic c (B • k) a = trialEinsteinPlaneCubic c k a := by
  have hSum : (B • k) 0 + (B • k) 1 + (B • k) 2 = B • (k 0 + k 1 + k 2) := by
    simp only [Pi.smul_apply, smul_add]
  have hs : B • k ∈ shearShell ↔ k ∈ shearShell := by
    constructor
    · intro hk
      exact ⟨(smul_eq_zero.mp (hSum.symm.trans hk.1)).resolve_left hB.ne', fun i hi =>
        hk.2 i (show B • k i = 0 by rw [hi, smul_zero])⟩
    · intro hk
      exact ⟨hSum.trans (by rw [hk.1, smul_zero]), fun i => smul_ne_zero hB.ne' (hk.2 i)⟩
  by_cases hk : k ∈ shearShell
  · simpa only [trialEinsteinPlaneCubic, indicator_of_mem hk, indicator_of_mem (hs.mpr hk)] using
      fastShear_coefficient_scale c hB k hk.2 a
  · simp only [trialEinsteinPlaneCubic, indicator_of_notMem hk, indicator_of_notMem (hs.not.mpr hk),
      mul_zero]

private theorem projected_dilate_amp_value {B : ℝ} (hB : 0 < B) (f : Amp)
    (k : Space3) (a : Component) :
    (((Real.sqrt B : ℝ) : ℂ) • dilate B f) k a = (B : ℂ)^2 * f (B • k) a := by
  have hSq : (Real.sqrt B : ℂ)^2 = (B : ℂ) := by exact_mod_cast Real.sq_sqrt hB.le
  simp only [Pi.smul_apply, smul_eq_mul, dilate, dilation_power hB, Complex.ofReal_mul]
  calc
    _ = (B : ℂ) * (Real.sqrt B : ℂ)^2 * f (B • k) a := by ring
    _ = _ := by rw [hSq, pow_two]

private theorem projected_spinTriple_scale_point (c : Constants) (j : ℕ) {B : ℝ}
    (hB : 0 < B) (a : Spins 3) (f g h : Amp) (p : Space3 × Space3) :
    spinTriple (a 0) (a 1) (a 2) (fun k => projectedUnitSymbol c j k a)
        ((Real.sqrt B : ℂ) • dilate B f) ((Real.sqrt B : ℂ) • dilate B g)
        ((Real.sqrt B : ℂ) • dilate B h) p =
      (B^8 : ℝ) • spinTriple (a 0) (a 1) (a 2)
        (fun k => projectedPhysicalSymbol c j B k a) f g h (B • p) := by
  let k := planeTriple p
  have hPlane : planeTriple (B • p) = B • k := by
    funext i
    fin_cases i <;> simp [planeTriple, k, smul_sub, smul_neg]
  have hMask : orbitUnitMask j (B⁻¹ • (B • k)) = orbitUnitMask j k := by
    rw [smul_smul, inv_mul_cancel₀ hB.ne', one_smul]
  change ((orbitUnitMask j k : ℂ) * trialEinsteinPlaneCubic c k a) *
      (((Real.sqrt B : ℂ) • dilate B f) (k 0) (a 0)) *
      (((Real.sqrt B : ℂ) • dilate B g) (k 1) (a 1)) *
      (((Real.sqrt B : ℂ) • dilate B h) (k 2) (a 2)) =
    (B^8 : ℝ) • (((orbitUnitMask j (B⁻¹ • planeTriple (B • p)) : ℂ) *
        trialEinsteinPlaneCubic c (planeTriple (B • p)) a) *
      f (planeTriple (B • p) 0) (a 0) * g (planeTriple (B • p) 1) (a 1) *
      h (planeTriple (B • p) 2) (a 2))
  rw [hPlane, hMask, projected_dilate_amp_value hB, projected_dilate_amp_value hB,
    projected_dilate_amp_value hB, ← projected_plane_cubic_scale c hB k a]
  simp only [Pi.smul_apply, Complex.real_smul, Complex.ofReal_pow]
  ring

/-- The physical spin integrand is integrable for any three amplitudes. -/
theorem orbit_projected_physical_spinTriple_integrable (c : Constants) (j : ℕ) {B : ℝ}
    (hB : 0 < B) (a : Spins 3) {f g h : Amp} (hf : Amplitude f) (hg : Amplitude g)
    (hh : Amplitude h) :
    Integrable (spinTriple (a 0) (a 1) (a 2)
      (fun k => (orbitUnitMask j (B⁻¹ • k) : ℂ) * trialEinsteinPlaneCubic c k a) f g h) := by
  let P := spinTriple (a 0) (a 1) (a 2) (fun k => projectedPhysicalSymbol c j B k a) f g h
  have hUnit := orbit_projected_spinTriple_integrable c j a
    (amplitude_smul (Real.sqrt B : ℂ) (dilate_valid hB hf))
    (amplitude_smul (Real.sqrt B : ℂ) (dilate_valid hB hg))
    (amplitude_smul (Real.sqrt B : ℂ) (dilate_valid hB hh))
  have hScaled : Integrable (fun p => (B^8 : ℝ) • P (B • p)) :=
    hUnit.congr (.of_forall (projected_spinTriple_scale_point c j hB a f g h))
  apply (integrable_comp_smul_iff volume P hB.ne').mp
  exact (hScaled.smul ((B^8)⁻¹ : ℝ)).congr (.of_forall fun p => by
    change (B^8)⁻¹ • ((B^8 : ℝ) • P (B • p)) = P (B • p)
    rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hB.ne'), one_smul])

private theorem orbit_projected_spin_integral_dilation (c : Constants) (j : ℕ) {B : ℝ}
    (hB : 0 < B) (a : Spins 3) (f g h : Amp) :
    (∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => projectedUnitSymbol c j k a)
      ((Real.sqrt B : ℂ) • dilate B f) ((Real.sqrt B : ℂ) • dilate B g)
      ((Real.sqrt B : ℂ) • dilate B h) p) =
      (B^2 : ℝ) • ∫ p, spinTriple (a 0) (a 1) (a 2)
        (fun k => projectedPhysicalSymbol c j B k a) f g h p := by
  let P := spinTriple (a 0) (a 1) (a 2) (fun k => projectedPhysicalSymbol c j B k a) f g h
  have hDim : Module.finrank ℝ (Space3 × Space3) = 6 := by
    norm_num [Module.finrank_prod, finrank_euclideanSpace_fin]
  calc
    _ = ∫ p, (B^8 : ℝ) • P (B • p) :=
      integral_congr_ae (.of_forall (projected_spinTriple_scale_point c j hB a f g h))
    _ = _ := by
      rw [integral_smul, Measure.integral_comp_smul_of_nonneg volume P B (hR := hB.le),
        hDim, smul_smul, show B^8 * (B^6)⁻¹ = B^2 by field_simp [hB.ne']]

end QG.Scalar.Dynamics.Einstein
