import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProjectedScale
import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationDilation
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick

/-! The dilated screen cubic in physical momentum coordinates. -/

noncomputable section

open Filter MeasureTheory
open scoped BigOperators Classical

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields Scattering Scattering.ParticleCalibration
open private shiftAmp_dilate from QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private projectedUnitSymbol projectedPhysicalSymbol orbit_projected_spin_integral_dilation
  from QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationProjectedScale

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

local notation "E" => (screenSpace : Type)

private theorem projected_shift_dilate_rep {B : ℝ} (hB : 0 < B) (x : E) :
    frameRep (shift (frameRep (Real.sqrt B • orbitDilate hB x))) =ᵐ[volume]
      (Real.sqrt B : ℂ) • dilate B (frameRep (shift (frameRep x))) := by
  let r := Real.sqrt B
  let d := dilate B (frameRep x)
  have hd : Amplitude d := dilate_valid hB (screen_valid x)
  have hRep : frameRep (r • orbitDilate hB x) =ᵐ[volume] (r : ℂ) • d :=
    (frameRep_smul (r : ℂ) (orbitDilate hB x : RealFrameAmbient)).trans
      ((orbit_dilate_rep hB x).const_smul (r : ℂ))
  have hShift : frameRep (shift d) =ᵐ[volume] dilate B (frameRep (shift (frameRep x))) := by
    refine (shift_rep hd).trans ?_
    rw [shiftAmp_dilate]
    exact dilate_congr_amp hB (shift_rep (screen_valid x)).symm
  calc
    _ =ᵐ[volume] frameRep (shift ((r : ℂ) • d)) :=
      EventuallyEq.of_eq (congrArg (fun y : realFrameSpace => frameRep y)
        (shift_congr (screen_valid (r • orbitDilate hB x)) (amplitude_smul (r : ℂ) hd) hRep))
    _ =ᵐ[volume] _ := by
      rw [shift_smul r hd]
      exact (frameRep_smul (r : ℂ) (shift d : RealFrameAmbient)).trans
        (hShift.const_smul (r : ℂ))

/-- The common screen scale yields exactly the physical mask at
inverse-dilated momenta after cancelling the overall cubic factor. -/
theorem orbit_projected_dilation (c : Constants) (j : ℕ) {B : ℝ} (hB : 0 < B) (z : Fin 3 → E) :
    (B⁻¹)^2 * orbitProjected c j (fun i => Real.sqrt B • orbitDilate hB (z i)) =
      (1 / (2 * Real.sqrt 2)) * (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2)
        (fun k => (orbitUnitMask j (B⁻¹ • k) : ℂ) * trialEinsteinPlaneCubic c k a)
        (frameRep (shift (frameRep (z 0)))) (frameRep (shift (frameRep (z 1))))
        (frameRep (shift (frameRep (z 2)))) p).re := by
  let F (t : Fin 3) := frameRep (shift (frameRep (z t)))
  let G (t : Fin 3) := frameRep (shift (frameRep (Real.sqrt B • orbitDilate hB (z t))))
  let U (a : Spins 3) := ∫ p, spinTriple (a 0) (a 1) (a 2)
    (fun k => projectedUnitSymbol c j k a) (G 0) (G 1) (G 2) p
  let V (a : Spins 3) := ∫ p, spinTriple (a 0) (a 1) (a 2)
    (fun k => projectedPhysicalSymbol c j B k a) (F 0) (F 1) (F 2) p
  have hRep (t : Fin 3) : G t =ᵐ[volume] (Real.sqrt B : ℂ) • dilate B (F t) :=
    projected_shift_dilate_rep hB (z t)
  have hTerm (a : Spins 3) : U a = (B^2 : ℝ) • V a :=
    (integral_congr_ae (spinTriple_congr (a 0) (a 1) (a 2) (fun k => projectedUnitSymbol c j k a)
      ((hRep 0).mono fun _ hk => congrFun hk (a 0))
      ((hRep 1).mono fun _ hk => congrFun hk (a 1))
      ((hRep 2).mono fun _ hk => congrFun hk (a 2)))).trans
        (orbit_projected_spin_integral_dilation c j hB a (F 0) (F 1) (F 2))
  have hSum : (∑ a, U a) = (B^2 : ℝ) • ∑ a, V a := by
    rw [Finset.smul_sum]
    exact Finset.sum_congr rfl fun a _ => hTerm a
  rw [orbit_projected_integral]
  change (B⁻¹)^2 * ((1 / (2 * Real.sqrt 2)) * (∑ a, U a).re) =
    (1 / (2 * Real.sqrt 2)) * (∑ a, V a).re
  rw [hSum, Complex.real_smul, Complex.re_ofReal_mul]
  calc
    _ = ((B⁻¹)^2 * B^2) * ((1 / (2 * Real.sqrt 2)) * (∑ a, V a).re) := by ring
    _ = _ := by rw [← mul_pow, inv_mul_cancel₀ hB.ne', one_pow, one_mul]

end QG.Scalar.Dynamics.Einstein
