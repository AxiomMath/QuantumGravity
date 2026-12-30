import QG.Scalar.Geometry.CalibrationNative.NativeLaunchStageGerms
import QG.Scalar.Geometry.Radial.Mesh.RadialFittedAmplitude

/-! The low-frequency part of the fitted/reference launch mismatch. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.NativeCoefficientPlacedCover

open ScalarModel ScalarModel.BH QG.Boson QG.Canonical.BH QG.Canonical.BH.FractionSymbol
open QG.Canonical.ClockMargins (neighbouring referencePath)
open Dirichlet (x_sub)
open private normAmp_scalar_part_le from QG.Scalar.Geometry.Radial.Mesh.RadialStagePlacement
open private normAmp_smul_real normAmp_dilate from QG.Scalar.Geometry.CalibrationNative.NativeStageLeakage
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.AmplitudeEvolution

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

/-- Physical scale changes multiply the scalar Fourier Lebesgue L²
mismatch by the native ratio. -/
theorem native_scalar_L2_mismatch_eq {R : ℝ} (hR : 0 < R) (j : ℕ) {y z : Amp}
    (hy : Amplitude (toAmp units y)) (hz : Amplitude (toAmp units z)) :
    lpNorm (fun k => native R j y k sc - native R j z k sc) 2 volume =
      (R / r j) * lpNorm (fun k => toAmp units (y - z) k sc) 2 volume := by
  let L := R / r j
  have hL : 0 < L := div_pos hR (by unfold r; positivity)
  have hDiff : Amplitude (toAmp units (y - z)) := by
    rw [toAmp_sub_eq]
    exact amplitude_sub hy hz
  have hNative := amplitude_sub (NativePlaneLocality.amplitude_native hR j hy)
    (NativePlaneLocality.amplitude_native hR j hz)
  have hEq : scalar (native R j y - native R j z) = L • dilate L (scalar (toAmp units (y - z))) := by
    rw [toAmp_sub_eq]
    funext k i
    rcases i with ⟨a, b⟩ | ⟨⟩
    · simp [scalar, dilate]
    · simp only [scalar, Sum.elim_inr, native, L, dilate, Pi.smul_apply, Pi.sub_apply,
        Complex.real_smul]
      ring
  change lpNorm (fun k => (native R j y - native R j z) k sc) 2 volume = _
  rw [← normAmp_scalar_eq_lpNorm hNative, ← normAmp_scalar_eq_lpNorm hDiff, hEq,
    normAmp_smul_real (dilate_valid hL (amplitude_scalar_part hDiff)) hL.le, normAmp_dilate hL]

/-- Only the scalar amplitude error at frequencies below the positive
cutoff is needed in addition to the original order-zero energy error. -/
theorem scalar_toAmp_L2_le_low_add_xNorm {y : Amp} (hy : X 0 y)
    (ha : Amplitude (toAmp units y)) {ell : ℝ} (hell : 0 < ell) :
    lpNorm (fun k => toAmp units y k sc) 2 volume ≤
      lpNorm ({k : Space3 | ‖k‖ < ell}.indicator (fun k => toAmp units y k sc)) 2 volume +
        (Real.sqrt (units.hbar * ell))⁻¹ * xNorm 0 y := by
  let W : Set Space3 := {k | ‖k‖ < ell}
  let F (k : Space3) := toAmp units y k sc
  let G (k : Space3) := y k sc
  let C := (Real.sqrt (units.hbar * ell))⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hW : MeasurableSet W := measurableSet_lt continuous_norm.measurable measurable_const
  have hWeight : xWeight 0 y = y := by
    funext k i
    simp only [xWeight, weightedAmp, pow_zero, Pi.smul_apply, one_smul]
  have hy' : Amplitude y := hWeight ▸ hy
  have hF : MemLp F 2 volume := ha.1 sc
  have hG : MemLp G 2 volume := hy'.1 sc
  have hSplit : F = W.indicator F + Wᶜ.indicator F := by
    funext k
    by_cases hk : k ∈ W <;> simp [Pi.add_apply, hk]
  have hHigh : lpNorm (Wᶜ.indicator F) 2 volume ≤ C * lpNorm G 2 volume := by
    have hg := (hG.norm.const_smul C)
    apply (lpNorm_mono_real hg (fun k => ?_)).trans_eq
      (by rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hC, lpNorm_norm hG.aestronglyMeasurable])
    by_cases hk : k ∈ W
    · rw [indicator_of_notMem (show k ∉ Wᶜ from not_not_intro hk), norm_zero]
      exact mul_nonneg hC (norm_nonneg _)
    · rw [indicator_of_mem (show k ∈ Wᶜ from hk)]
      change ‖(Real.sqrt (units.hbar * ‖k‖))⁻¹ • G k‖ ≤ C * ‖G k‖
      rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _))]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      have hkn : ell ≤ ‖k‖ := le_of_not_gt hk
      exact inv_anti₀ (Real.sqrt_pos.2 (mul_pos units.quantum hell))
        (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left hkn units.quantum.le))
  calc
    lpNorm F 2 volume ≤ lpNorm (W.indicator F) 2 volume + lpNorm (Wᶜ.indicator F) 2 volume := by
      nth_rw 1 [hSplit]
      exact lpNorm_add_le (hF.indicator hW.nullMeasurableSet) (by norm_num)
    _ ≤ lpNorm (W.indicator F) 2 volume + C * xNorm 0 y := by
      refine add_le_add_right (hHigh.trans ?_) _
      rw [show xNorm 0 y = normAmp y by rw [xNorm, hWeight]]
      rw [← normAmp_scalar_eq_lpNorm hy']
      exact mul_le_mul_of_nonneg_left (normAmp_scalar_part_le hy') hC

/-- On the literal clock activation slab, the native scalar mismatch is
bounded by the unscaled low-frequency scalar mismatch and the order-zero
fitted accuracy. The cutoff may be any positive function of the physical
radius. This also applies to every fixed-width neighbouring list. -/
theorem fittedPath_native_scalar_mismatch_le_low {J : ℝ} {a : QG.Canonical.BH.Pair J}
    {s : Schedule} (P : FittedPath s a) (i : Bool) (q width : ℕ) (cut : ℝ → ℝ)
    (hCut : ∀ᶠ R in atTop, 0 < cut R) :
    ∀ᶠ R in atTop, ∀ t ∈ Icc 0 (2 * activation s R / R), ∀ j, neighbouring width R j →
      let y := P.z i R t
      let z := referencePath a i t
      lpNorm (fun k => native R j y k sc - native R j z k sc) 2 volume ≤
        (R / r j) * (lpNorm ({k : Space3 | ‖k‖ < cut R}.indicator
          (fun k => toAmp units (y - z) k sc)) 2 volume +
          (Real.sqrt (units.hbar * cut R))⁻¹ * (R ^ q)⁻¹) := by
  filter_upwards [P.follows i, P.accuracy i 0 q, hCut, eventually_gt_atTop (0 : ℝ)]
    with R hMotion hAccuracy hcut hR t ht j _
  let y := P.z i R t
  let z := referencePath a i t
  have hy : Amplitude (toAmp units y) := (hMotion t ht).2.1
  have hLift := (a.ref i).evolution.lift ((a.ref i).evolution.launch 8 + t)
  have hz : Amplitude (toAmp units z) := hLift.2.2.1
  have ha : Amplitude (toAmp units (y - z)) := by
    rw [toAmp_sub_eq]
    exact amplitude_sub hy hz
  have hX : X 0 (y - z) := x_sub ((hMotion t ht).1 0) (hLift.2.1 0)
  change lpNorm (fun k => native R j y k sc - native R j z k sc) 2 volume ≤ _
  rw [native_scalar_L2_mismatch_eq hR j hy hz]
  apply mul_le_mul_of_nonneg_left _ (div_nonneg hR.le (by unfold r; positivity))
  exact (scalar_toAmp_L2_le_low_add_xNorm hX ha hcut).trans
    (add_le_add_right (mul_le_mul_of_nonneg_left (hAccuracy t ht)
      (inv_nonneg.mpr (Real.sqrt_nonneg _))) _)

end QG.Scalar.Geometry.NativeCoefficientPlacedCover
