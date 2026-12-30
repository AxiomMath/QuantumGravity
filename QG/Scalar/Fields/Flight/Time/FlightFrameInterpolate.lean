import QG.Scalar.Measurements.Survey.Apparatus.PilotGrazingFlightInsertions
import QG.Scalar.Geometry.Flow.TangentAmplitude
import QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Laboratory.PilotGrazingFlightInsertions

set_option autoImplicit false

open scoped ComplexConjugate
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.TangentAmplitude
open private toAmp_complex_smul ampCore_unit_smul from QG.Scalar.Geometry.Flow.AmplitudeAdjoint
open private weighted_amp_pair from QG.Scalar.Geometry.CalibrationNative.PhysicalClockLowAmplitude

theorem flight_frame_interpolate {c : Constants} (F : EinsteinFlow c)
    {z f w : Amp} {A T t : ℝ}
    (forward : F.TangentInterval A z T) (reverse : F.TangentInterval A (F.flow z t) T)
    (ht : 2 * |t| ≤ T) (hf : AmpCore c f) (hw : AmpCore c w)
    (hf' : Amplitude (toAmp c (toAmp c f))) (hw' : Amplitude (toAmp c (toAmp c w))) :
    let v := F.tangent z f t
    normAmp (toAmp c v - toAmp c w)^2 ≤
      (A * normAmp (toAmp c (toAmp c f)) + normAmp (toAmp c (toAmp c w))) * normAmp (v-w) := by

  intro v
  have ht' : |t| ≤ T := by linarith only [ht, abs_nonneg t]
  have hNeg : |-t| ≤ T := by simpa only [abs_neg] using ht'
  have hv : AmpCore c v := ((forward.physical hf).1 t ht').1
  have hDiff : AmpCore c (v - w) := by
    refine ⟨fun n => x_sub (hv.1 n) (hw.1 n), ?_⟩
    rw [toAmp_sub_eq]
    exact amplitude_sub hv.2 hw.2
  let u : Amp := (-Complex.I) • (v - w)
  obtain ⟨hu, huNorm⟩ : AmpCore c u ∧ normAmp u = normAmp (v - w) :=
    ampCore_unit_smul (by rw [norm_neg, Complex.norm_I]) hDiff
  let q := F.tangent (F.flow z t) u (-t)
  have hq : AmpCore c q := ((reverse.physical hu).1 (-t) hNeg).1
  have hqNorm : normAmp q ≤ A * normAmp u := reverse.bound u hu.1 (-t) hNeg
  have hRel : (pairAmp (toAmp c u) (toAmp c v)).im =
      (pairAmp (toAmp c q) (toAmp c f)).im :=
    einstein_pair_relocate F forward reverse ht ht' EventuallyEq.rfl hu hf
  have hPair {a b : Amp} (ha : AmpCore c a) (hb : Amplitude (toAmp c (toAmp c b))) :
      |(pairAmp (toAmp c a) (toAmp c b)).im| ≤ normAmp a * normAmp (toAmp c (toAmp c b)) := by
    have he : pairAmp (toAmp c a) (toAmp c b) = pairAmp a (toAmp c (toAmp c b)) :=
      weighted_amp_pair _ _ _
    rw [he]
    exact (Complex.abs_im_le_norm _).trans (pair_bound (amplitude_norm_of_X (ha.1 2)).1 hb)
  have hForward : |(pairAmp (toAmp c u) (toAmp c v)).im| ≤
      (A * normAmp u) * normAmp (toAmp c (toAmp c f)) := by
    rw [hRel]
    exact (hPair hq hf').trans (mul_le_mul_of_nonneg_right hqNorm (Real.sqrt_nonneg _))
  let d := toAmp c v - toAmp c w
  have hd : Amplitude d := amplitude_sub hv.2 hw.2
  have huAmp : toAmp c u = (-Complex.I) • d := by
    change toAmp c ((-Complex.I) • (v - w)) = (-Complex.I) • d
    rw [toAmp_complex_smul, toAmp_sub_eq]
  have hSquare : (pairAmp (toAmp c u) d).im = normAmp d ^ 2 := by
    rw [huAmp, pair_smul_left, map_neg, Complex.conj_I, neg_neg, Complex.I_mul_im, pair_norm_sq hd,
      ← Complex.ofReal_pow, Complex.ofReal_re]
  have hSubPair : (pairAmp (toAmp c u) d).im =
      (pairAmp (toAmp c u) (toAmp c v)).im - (pairAmp (toAmp c u) (toAmp c w)).im := by
    have hNegPair : pairAmp (toAmp c u) (-toAmp c w) = -pairAmp (toAmp c u) (toAmp c w) := by
      rw [← neg_one_smul ℂ (toAmp c w), pair_smul_right, neg_one_mul]
    rw [show d = toAmp c v - toAmp c w from rfl, sub_eq_add_neg,
      pair_add_right hv.2 (amplitude_neg hw.2) hu.2, hNegPair, ← sub_eq_add_neg, Complex.sub_im]
  calc
    normAmp d ^ 2 = (pairAmp (toAmp c u) d).im := hSquare.symm
    _ ≤ |(pairAmp (toAmp c u) (toAmp c v)).im| + |(pairAmp (toAmp c u) (toAmp c w)).im| := by
      rw [hSubPair, sub_eq_add_neg]
      exact add_le_add (le_abs_self _) (neg_le_abs _)
    _ ≤ (A * normAmp u) * normAmp (toAmp c (toAmp c f)) +
        normAmp u * normAmp (toAmp c (toAmp c w)) := add_le_add hForward (hPair hu hw')
    _ = _ := by rw [← huNorm]; ring

end QG.Scalar.Fields
