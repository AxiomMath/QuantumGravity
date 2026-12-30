import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
import QG.Scalar.Laboratory.Newton.Flow.NewtonLowSlope

/-! Low-frequency tests of strong readings and their finite scalar compositions. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open private realMultiplier_physical realMultiplier_symmetric weighted_X
  from QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
open private weakPair_symmetric from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096

private abbrev E := ↥freeSpace

/-- The real reading multiplier preserves the support of the test and
contributes only its uniform bound to the inverse-frequency estimate. -/
theorem high_phase_reading_low {c : Constants} {L r κ : ℝ} {w : Space3 → ℝ}
    (hL : 0 < L) (hr : 0 < r) (hκ : 0 ≤ κ) (hw : Measurable w)
    (hW : ∀ k, |w k| ≤ κ * (c.hbar * ‖k‖))
    {u : ℝ} {y v : Amp} (hy : X 2 y)
    (hyW : Amplitude (weightAmp newtonInverseFrequency y)) (hu : 0 < u) (hv : X 2 v)
    (hSupport : ∀ k : Space3, u ≤ ‖k‖ → v k = 0) :
    NewtonLowSlope (newtonPoint y) (newtonPoint v) (newtonStrongReading hL hr hκ hw hW)
      (2 * (L / r * κ) * normAmp (weightAmp newtonInverseFrequency y) * u * normAmp v) := by
  let M := newtonEnergyMultiplier hL hr hκ hw hW
  let V := weightAmp (newtonEnergyReadingSymbol c L r w) v
  have hMeas := newtonEnergyReadingSymbol_measurable (L := L) (r := r) c hw
  have hSymbol := newtonEnergyReadingSymbol_bound hL hr hκ hw hW
  have hV : X 2 V := weighted_X hMeas hSymbol hv
  have hPoint : M (newtonPoint v) = newtonPoint V := by
    rw [newton_point_eq hv, newton_point_eq hV]
    exact realMultiplier_physical hMeas hSymbol hv
  have hVSupport (k : Space3) (hk : u ≤ ‖k‖) : V k = 0 := by
    simp [V, weightAmp, hSupport k hk]
  have hVNorm : normAmp V ≤ L / r * κ * normAmp v := by
    have hBound := newtonEnergyMultiplier_weak_bound hL hr hκ hw hW (newtonPoint v)
    rwa [show newtonEnergyMultiplier hL hr hκ hw hW (newtonPoint v) =
      newtonPoint V from hPoint, newton_point_eq hV, weakNorm_physical hV,
      newton_point_eq hv, weakNorm_physical hv] at hBound
  have hd := newtonStrongReading_hasFDerivAt hL hr hκ hw hW (newtonPoint y)
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv]
  change |trialWeakPhasePair (M (newtonPoint y)) (newtonPoint v)| ≤ _
  have hMove : trialWeakPhasePair (M (newtonPoint y)) (newtonPoint v) =
      trialWeakPhasePair (M (newtonPoint v)) (newtonPoint y) :=
    realMultiplier_symmetric hMeas hSymbol _ _
  rw [hMove, hPoint, weakPair_symmetric (newtonPoint V) (newtonPoint y)]
  calc
    _ ≤ 2 * normAmp (weightAmp newtonInverseFrequency y) * u * normAmp V :=
      newton_inverse_low hy hyW hu hV hVSupport
    _ ≤ 2 * normAmp (weightAmp newtonInverseFrequency y) * u * ((L / r * κ) * normAmp v) :=
      mul_le_mul_of_nonneg_left hVNorm
        (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) hu.le)
    _ = _ := by ring

/-- With the supremum norm on the real coordinates, a common low slope
bound passes through a differentiable scalar function at its derivative norm. -/
theorem high_phase_low_comp {ι : Type*} [Fintype ι] {x v : E} {B : ℝ}
    {f : ι → E → ℝ} {g : (ι → ℝ) → ℝ}
    (hB : 0 ≤ B) (hf : ∀ i, NewtonLowSlope x v (f i) B)
    (hg : DifferentiableAt ℝ g (fun i => f i x)) :
    NewtonLowSlope x v (g ∘ fun z i => f i z) (‖fderiv ℝ g (fun i => f i x)‖ * B) := by
  let D : E →L[ℝ] (ι → ℝ) := ContinuousLinearMap.pi (fun i => fderiv ℝ (f i) x)
  have hD : HasFDerivAt (fun z i => f i z) D x :=
    hasFDerivAt_pi.mpr fun i => (hf i).1.hasFDerivAt
  have hd := hg.hasFDerivAt.comp x hD
  have hv : ‖D v‖ ≤ B := (pi_norm_le_iff_of_nonneg hB).mpr fun i => by
    simpa only [D, ContinuousLinearMap.pi_apply, Real.norm_eq_abs] using (hf i).2
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.fderiv, ContinuousLinearMap.comp_apply, ← Real.norm_eq_abs]
  exact ((fderiv ℝ g (fun i => f i x)).le_opNorm (D v)).trans
    (mul_le_mul_of_nonneg_left hv (norm_nonneg _))

end QG.Scalar.Fields
