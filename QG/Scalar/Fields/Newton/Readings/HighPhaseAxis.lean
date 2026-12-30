import QG.Scalar.Fields.Newton.Readings.HighPhaseSmooth

/-! First-order control of the physical symmetrizer from weak Hessian and
spatial derivative bounds. -/

noncomputable section

open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Laboratory Scattering Canonical.BH.RegularFlow Geometry.Dirichlet
open private high_phase_norm from QG.Scalar.Fields.Newton.Readings.HighPhaseSymmetry
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

/-- The weak Hessian and its three spatial base derivatives bound the
order-one departure of the physical symmetrizer from the identity. -/
theorem high_phase_axis {f : ↥freeSpace → ℝ} (hPair : NewtonKernelPair f)
    (hSmooth : ContDiff ℝ ∞ (newtonGradient f))
    (hInvariant : ∀ b z, f (newtonTranslate b z) = f z)
    {y : Amp} (hy : SmoothEnergy y) {ε : ℝ} (hε : 0 ≤ ε) :
    let x := newtonPoint y
    let S := highPhaseSymmetrizer f x
    (∀ v, weakNorm (fderiv ℝ (newtonGradient f) x v) ≤ ε * weakNorm v) →
    (∀ j : Axis, ∀ v, weakNorm (iteratedFDeriv ℝ 2 (newtonGradient f) x
      ![newtonPoint (spatialAxis j y), v]) ≤ ε * weakNorm v) →
    ∀ z, SmoothEnergy z → xNorm 1 (S z - z) ≤ 7 * ε * xNorm 1 z := by
  intro x S hHessian hJet z hz
  let d := S z - z
  have hS : SmoothEnergy (S z) := high_phase_smooth hPair hSmooth hInvariant hy hz
  have hd : SmoothEnergy d := fun m => x_sub (hS m) (hz m)
  have hPoint : newtonPoint (S z) =
      newtonPoint z + fderiv ℝ (newtonGradient f) x (newtonPoint z) := by
    dsimp only [S, highPhaseSymmetrizer]
    rw [high_phase_lift_point, add_apply, ContinuousLinearMap.id_apply]
  have hDiff : newtonPoint d = fderiv ℝ (newtonGradient f) x (newtonPoint z) := by
    change newtonPoint (S z - z) = _
    rw [newton_point_sub (hS 2) (hz 2), hPoint, add_sub_cancel_left]
  have hBase : x = trialStrongPoint (hy 2) := newton_point_eq (hy 2)
  have hRep : trialStrongPoint (hd 2) =
      fderiv ℝ (newtonGradient f) (trialStrongPoint (hy 2)) (trialStrongPoint (hz 2)) := by
    rw [← newton_point_eq (hd 2), hDiff, hBase, newton_point_eq (hz 2)]
  have hzNorm : normAmp z ≤ xNorm 1 z := (amplitude_norm_of_order (hz 1)).2
  have hZero : xNorm 0 d ≤ ε * xNorm 1 z := by
    rw [xNorm_zero_eq_normAmp, ← high_phase_norm (hd 2), hDiff]
    exact (hHessian _).trans (by
      rw [high_phase_norm (hz 2)]
      exact mul_le_mul_of_nonneg_left hzNorm hε)
  have hAxis (j : Axis) : xNorm 0 (spatialAxis j d) ≤ 2 * ε * xNorm 1 z := by
    have hdj := (spatialAxis_smooth 2 j hd).1
    have hyj := (spatialAxis_smooth 2 j hy).1
    have hzj := (spatialAxis_smooth 2 j hz).1
    let J := iteratedFDeriv ℝ 2 (newtonGradient f) x
      ![newtonPoint (spatialAxis j y), newtonPoint z]
    let H := fderiv ℝ (newtonGradient f) x (newtonPoint (spatialAxis j z))
    have hAxisPoint : newtonPoint (spatialAxis j d) = J + H := by
      dsimp only [J, H]
      rw [newton_point_eq hdj, hBase, newton_point_eq hyj, newton_point_eq (hz 2),
        newton_point_eq hzj]
      exact newton_linearization_spatialAxis hPair hSmooth hInvariant hy hz hd hRep j
    have hzAxisNorm : normAmp (spatialAxis j z) ≤ xNorm 1 z := by
      simpa only [xNorm_zero_eq_normAmp] using (spatialAxis_bound 0 j (hz 1)).2
    rw [xNorm_zero_eq_normAmp, ← high_phase_norm hdj, hAxisPoint]
    calc
      weakNorm (J + H) ≤ weakNorm J + weakNorm H := by
        simp only [weakNorm, map_add]
        exact norm_add_le _ _
      _ ≤ ε * weakNorm (newtonPoint z) + ε * weakNorm (newtonPoint (spatialAxis j z)) :=
        add_le_add (hJet j _) (hHessian _)
      _ ≤ ε * xNorm 1 z + ε * xNorm 1 z := by
        rw [high_phase_norm (hz 2), high_phase_norm hzj]
        exact add_le_add (mul_le_mul_of_nonneg_left hzNorm hε)
          (mul_le_mul_of_nonneg_left hzAxisNorm hε)
      _ = 2 * ε * xNorm 1 z := by ring
  calc
    xNorm 1 d ≤ xNorm 0 d + ∑ j : Axis, xNorm 0 (spatialAxis j d) :=
      (higher_X_of_spatial 0 (hd 0) fun j => (spatialAxis_smooth 0 j hd).1).2
    _ ≤ ε * xNorm 1 z + ∑ _j : Axis, 2 * ε * xNorm 1 z :=
      add_le_add hZero (Finset.sum_le_sum fun j _ => hAxis j)
    _ = 7 * ε * xNorm 1 z := by simp [Axis]; ring

end QG.Scalar.Fields
