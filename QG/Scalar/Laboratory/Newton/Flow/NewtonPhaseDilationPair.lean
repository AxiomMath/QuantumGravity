import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseDilation
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

/-! The physical pairing and weak norm under positive phase dilation. -/

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open QG.Scalar.Geometry (dilatedEnergy)
open QG.Scalar.Geometry.Dirichlet (freeSpace freeSpace_realize)
open private dilatedEnergy_eq_weighted from QG.Scalar.Geometry.Radial.Evolution.RadialStationaryDilation
open private weakNorm weakNorm_nonneg weakPair_self
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false

private theorem physical_dilation_pair {s : ℝ} (hs : 0 < s) (u v : Amp) :
    pairAmp (dilatedEnergy s u) (dilatedEnergy s v) = (s : ℂ) * pairAmp u v := by
  rw [dilatedEnergy_eq_weighted hs, dilatedEnergy_eq_weighted hs]
  change pairAmp ((Real.sqrt s : ℂ) • dilate s u) ((Real.sqrt s : ℂ) • dilate s v) = _
  rw [pair_smul_left, pair_smul_right, dilate_pair hs, Complex.conj_ofReal, ← mul_assoc,
    ← pow_two, ← Complex.ofReal_pow, Real.sq_sqrt hs.le]

/-- Simultaneous phase dilation multiplies the physical pairing by the ratio. -/
theorem newtonPhaseDilation_pair {s : ℝ} (hs : 0 < s) (x z : ↥freeSpace) :
    trialWeakPhasePair (newtonPhaseDilation hs x) (newtonPhaseDilation hs z) =
      s * trialWeakPhasePair x z := by
  obtain ⟨u, hu, hu'⟩ := freeSpace_realize x.property
  obtain ⟨v, hv, hv'⟩ := freeSpace_realize z.property
  rw [← (Subtype.ext hu' : trialStrongPoint hu = x),
    ← (Subtype.ext hv' : trialStrongPoint hv = z),
    newtonPhaseDilation_apply, newtonPhaseDilation_apply,
    trialWeakPhasePair_physical, trialWeakPhasePair_physical, physical_dilation_pair hs,
    Complex.re_ofReal_mul]
  ring

/-- The physical weak norm scales by the square root of the dilation ratio. -/
theorem newtonPhaseDilation_weakNorm {s : ℝ} (hs : 0 < s) (x : ↥freeSpace) :
    weakNorm (newtonPhaseDilation hs x) = Real.sqrt s * weakNorm x := by
  have h := newtonPhaseDilation_pair hs x x
  rw [weakPair_self, weakPair_self] at h
  apply (sq_eq_sq₀ (weakNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (weakNorm_nonneg _))).mp
  rw [mul_pow, Real.sq_sqrt hs.le]
  linarith only [h]

end QG.Scalar.Laboratory
