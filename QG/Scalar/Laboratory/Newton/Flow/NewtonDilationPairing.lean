import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseDilationPair

/-! Physical pairing for the derivative of a rescaled energy. -/

noncomputable section

namespace QG.Scalar.Laboratory

open Scattering QG.Scalar.Geometry.Dirichlet

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- The scaled pullback of an energy gradient is the reciprocal dilation
of the gradient at the dilated point. -/
theorem newton_dilated_pair {s : ℝ} (hs : 0 < s) {f : ↥freeSpace → ℝ} {x g : ↥freeSpace}
    (hp : HasFDerivAt f (trialWeakPhasePair g) (newtonPhaseDilation hs x)) :
    HasFDerivAt (fun z => s⁻¹ * f (newtonPhaseDilation hs z))
      (trialWeakPhasePair (newtonPhaseDilation (inv_pos.mpr hs) g)) x := by
  have hInv : newtonPhaseDilation hs (newtonPhaseDilation (inv_pos.mpr hs) g) = g := by
    have h := DFunLike.congr_fun (newtonPhaseDilation_inverse (inv_pos.mpr hs)) g
    simpa only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, inv_inv] using h
  have hPair : s⁻¹ • (trialWeakPhasePair g).comp (newtonPhaseDilation hs) =
      trialWeakPhasePair (newtonPhaseDilation (inv_pos.mpr hs) g) := by
    ext v
    have h := newtonPhaseDilation_pair hs (newtonPhaseDilation (inv_pos.mpr hs) g) v
    rw [hInv] at h
    rw [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, h, ← mul_assoc,
      inv_mul_cancel₀ hs.ne', one_mul]
  rw [← hPair]
  exact (hp.comp x (newtonPhaseDilation hs).hasFDerivAt).const_mul s⁻¹

end QG.Scalar.Laboratory
