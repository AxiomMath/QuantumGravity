import QG.Scalar.Geometry.CalibrationNative.NativePreparedScalarCurrent
import QG.Scalar.Geometry.CalibrationNative.NativePlaneLocality

/-! The free part of the original fitted slope on the untapered low rays. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate Topology

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open ScalarModel ScalarModel.BH Boson QG.Canonical QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Scalar.Fields
open private native_affine from QG.Scalar.Geometry.CalibrationNative.NativeLowFittedEnergy
open private smooth_amplitude stageTapered_smoothEnergy from QG.Scalar.Geometry.CalibrationNative.NativePreparedScalarCurrent
open QG.Scalar.Geometry.NativePlaneLocality (amplitude_native)

private theorem toEnergy_dilate_normalization (f : Amp) {L : ℝ} (hL : 0 < L) :
    toEnergy units (L • dilate L f) = Real.sqrt L • dilate L (toEnergy units f) := by
  funext k i
  change Real.sqrt (units.hbar * ‖k‖) • (L • ((L ^ (3/2 : ℝ) : ℝ) * f (L • k) i)) =
    Real.sqrt L • ((L ^ (3/2 : ℝ) : ℝ) * (Real.sqrt (units.hbar * ‖L • k‖) • f (L • k) i))
  rw [norm_smul, Real.norm_of_nonneg hL.le,
    show units.hbar * (L * ‖k‖) = L * (units.hbar * ‖k‖) by ring, Real.sqrt_mul hL.le]
  simp only [Complex.real_smul, Complex.ofReal_mul]
  have hs : (↑(Real.sqrt L) : ℂ) * ↑(Real.sqrt L) = ↑L := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hL.le]
  calc
    _ = (L : ℂ) * (↑(Real.sqrt (units.hbar * ‖k‖)) : ℂ) *
        (↑(L ^ (3/2 : ℝ)) : ℂ) * f (L • k) i := by ring
    _ = _ := by rw [← hs]; ring

private theorem toEnergy_native_ae {R : ℝ} (hR : 0 < R) (j : ℕ) (y : Amp) :
    toEnergy units (native R j y) =ᵐ[volume] Real.sqrt (R / r j) • dilate (R / r j) y := by
  let L := R / r j
  have hL : 0 < L := div_pos hR (by unfold r; positivity)
  change toEnergy units (L • dilate L (toAmp units y)) =ᵐ[volume] _
  rw [toEnergy_dilate_normalization _ hL]
  filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae
    (energy_amp_ae y)] with k hk
  change toEnergy units (toAmp units y) (L • k) = y (L • k) at hk
  change Real.sqrt L • dilate L (toEnergy units (toAmp units y)) k =
    Real.sqrt L • dilate L y k
  funext i
  simp only [Pi.smul_apply, dilate, hk]

/-- The dyadic scale of the free slope cancels exactly when the native
variation lies in the plateau of the stage taper. The mixed base
keeps all of its Fourier components. -/
theorem native_tapered_free_slope_eq {s : Schedule} {j : ℕ} (S : Stage s j)
    {R : ℝ} (hR : 0 < R) {y u : Amp}
    (hyA : Amplitude (toAmp units y)) (huA : Amplitude (toAmp units u))
    (hLow : ∀ k : Space3, s.band j/2 < ‖k‖ → native R j u k = 0) :
    HasDerivAt (fun τ : ℝ => (r j / R) * regularEnergyNativeFree S (native R j (y + τ • u)))
      (2 * (pairAmp y u).re) 0 := by
  let L := R / r j
  let z := native R j y
  let v := native R j u
  let taper (k : Space3) := S.taper ‖k‖
  let ty := toEnergy units (weightedAmp z taper)
  let tu := toEnergy units (weightedAmp v taper)
  have hz := amplitude_native hR j hyA
  have hv := amplitude_native hR j huA
  have hty := smooth_amplitude (stageTapered_smoothEnergy S hz)
  have htu := smooth_amplitude (stageTapered_smoothEnergy S hv)
  have hL : 0 < L := div_pos hR (by unfold r; positivity)
  have hPair : pairAmp ty tu = pairAmp (toEnergy units z) (toEnergy units v) := by
    unfold pairAmp
    apply integral_congr_ae
    refine .of_forall fun k => ?_
    by_cases hk : ‖k‖ ≤ s.band j/2
    · have hTap₀ := S.taperStep.2.2.2.1 _ hk
      have hTap : taper k = 1 := by change S.taper ‖k‖ = 1; linarith
      simp [ty, tu, toEnergy, weightedAmp, hTap]
    · have hOff : v k = 0 := hLow k (lt_of_not_ge hk)
      simp [ty, tu, toEnergy, weightedAmp, hOff]
  have hPairScale : pairAmp (toEnergy units z) (toEnergy units v) = (L : ℂ) * pairAmp y u := by
    rw [Canonical.BH.RegularFlow.pair_congr_left (toEnergy_native_ae hR j y)]
    rw [← pair_conj, Canonical.BH.RegularFlow.pair_congr_left (toEnergy_native_ae hR j u), pair_conj]
    change pairAmp ((Real.sqrt L : ℂ) • dilate L y) ((Real.sqrt L : ℂ) • dilate L u) = _
    rw [pair_smul_left, pair_smul_right, dilate_pair hL, Complex.conj_ofReal, ← mul_assoc,
      ← Complex.ofReal_mul, Real.mul_self_sqrt hL.le]
  have hDer := (regularEnergyNativeFree_hasDerivAt_affine S hty htu).const_mul (r j / R)
  rw [hPair, hPairScale, Complex.re_ofReal_mul] at hDer
  have hRj : 0 < r j := by unfold r; positivity
  have hD : (r j / R) * (2 * (L * (pairAmp y u).re)) = 2 * (pairAmp y u).re := by
    dsimp only [L]
    field_simp
  rw [hD] at hDer
  simpa only [native_affine, z, v] using hDer

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
