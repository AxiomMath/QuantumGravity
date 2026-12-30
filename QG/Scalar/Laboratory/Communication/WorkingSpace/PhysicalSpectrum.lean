import QG.Scalar.Laboratory.Communication.Controllers.JointScaling
import QG.Witness.Continuum

/-! The ordinary joint graph carried to the physical laboratory coordinates. -/

noncomputable section

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Boson Recognition Spectral Witness

set_option autoImplicit false

variable {c : Constants} (x : Realized c) (S : Sectors x.H)

/-- The ordinary joint PVM carried by the physical field identification. -/
def physicalSpectrum : Spectrum x.H :=
  (carriedPVM x.J (S.jointEnergy c.hbar 1)).spectral

theorem physicalSpectrum_nonnegative : (physicalSpectrum x S).nonnegative := by
  have hNonneg : (S.jointEnergy c.hbar 1).P (Set.Iio 0) = 0 :=
    S.joint_nonnegative c.quantum zero_le_one
  apply ContinuousLinearMap.ext
  intro v
  change carry x.J ((S.jointEnergy c.hbar 1).P (Set.Iio 0)) v = (0 : Op x.H) v
  rw [hNonneg, carryApply]
  simp

/-- The field identification transports the maximal graph and preserves its
norm at every real power. -/
theorem physicalSpectrum_graphBound_iff (p : ℝ) (v : x.H.E) (b : ℝ) :
    (physicalSpectrum x S).graphBound p v b ↔
      (S.jointEnergy c.hbar 1).graphBound p (x.J.symm v) b :=
  transportBound (transportSymm (carried x.J (S.jointEnergy c.hbar 1))) p v b

/-- Dilation followed by the physical identification costs one on the
ordinary joint graph at every natural order. -/
theorem physicalSpectrum_scaling_graphBound {L : ℝ} (hL : 1 ≤ L) {m : ℕ}
    {v : x.H.E} {b : ℝ} (hv : (S.jointEnergy c.hbar 1).graphBound m v b) :
    (physicalSpectrum x S).graphBound m (x.J (S.scaling L v)) b := by
  apply (physicalSpectrum_graphBound_iff x S m _ _).mpr
  rw [x.J.symm_apply_apply]
  exact jointEnergy_scaling_graphBound S c.quantum hL hv

end QG.Scalar.Measurements.Laboratory
