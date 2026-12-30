import QG.Scalar.Laboratory.Newton.Flow.NewtonComplement
import QG.Scalar.Laboratory.Newton.Flow.NewtonDilationTruncation
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhysicalStability

/-! The norm, mass and bounded band are invariant under rotating the high part. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate

namespace QG.Scalar.Laboratory

open ScalarModel Boson Fields Canonical.BH.RegularFlow Geometry.Dirichlet
open QG.Scalar.Geometry (x_add)
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false

/-- On a physical phase point the bounded phase cutoff is the amplitude cutoff. -/
theorem newton_cut_point_apply (N : ℕ) {y : Amp} (hy : X 2 y) :
    newtonCut N (newtonPoint y) = newtonPoint (energyCutoff N y) := by
  rw [newton_point_eq hy, newtonCut_apply, newton_point_eq (energyCutoff_smooth hy N 2)]

/-- The low part of a sum with a complementary amplitude is the original low part. -/
theorem newton_band_cut_point (N : ℕ) {u v : Amp} (hu : X 2 u) (hv : X 2 v)
    (huc : energyCutoff N u = u) (hvc : energyCutoff N v = 0) :
    newtonCut N (newtonPoint (u + v)) = newtonPoint u := by
  rw [newton_cut_point_apply N (x_add hu hv)]
  apply congrArg newtonPoint
  calc
    energyCutoff N (u + v) = energyCutoff N u + energyCutoff N v := by
      funext k
      by_cases hk : k ∈ Metric.ball (0 : Space3) (N : ℝ) <;> simp [energyCutoff, hk]
    _ = u := by rw [huc, hvc, add_zero]

private theorem band_rotation_xNorm (N m : ℕ) (θ : ℝ) {u v : Amp}
    (huc : energyCutoff N u = u) (hvc : energyCutoff N v = 0) :
    xNorm m (u + freeFlight θ v) = xNorm m (u + v) := by
  unfold xNorm normAmp pairAmp
  apply congrArg (fun q : ℂ => Real.sqrt q.re)
  apply integral_congr_ae
  refine Eventually.of_forall fun k => Finset.sum_congr rfl fun i _ => ?_
  by_cases hk : k ∈ Metric.ball (0 : Space3) (N : ℝ)
  · have hv₀ : v k = 0 := by simpa [energyCutoff, hk] using congrFun hvc k
    simp [xWeight, weightedAmp, freeFlight, hv₀]
  · have hu₀ : u k = 0 := by simpa [energyCutoff, hk] using (congrFun huc k).symm
    let q := Complex.exp (-Complex.I * (θ * ‖k‖ : ℝ))
    have hq : conj q * q = 1 := by
      rw [Complex.conj_mul']
      simp [q, Complex.norm_exp, Complex.mul_re]
    have hRot : xWeight m (u + freeFlight θ v) k i = q * xWeight m (u + v) k i := by
      simp only [xWeight, weightedAmp, Pi.add_apply, hu₀, zero_add, Pi.smul_apply,
        Complex.real_smul, freeFlight, q]
      ring
    rw [hRot, map_mul, mul_mul_mul_comm, hq, one_mul]

/-- Rotating only the high component preserves every weighted norm, the
total free energy and the bounded band. -/
theorem newton_band_rotation (N : ℕ) {u v : Amp} (hu : SmoothEnergy u) (hv : SmoothEnergy v)
    (huc : energyCutoff N u = u) (hvc : energyCutoff N v = 0) (θ : ℝ) :
    (∀ m, xNorm m (u + freeFlight θ v) = xNorm m (u + v)) ∧
      strongFree (newtonPoint (u + freeFlight θ v)) = strongFree (newtonPoint (u + v)) ∧
      newtonCut N (newtonPoint (u + freeFlight θ v)) = newtonCut N (newtonPoint (u + v)) := by
  have hnorm (m : ℕ) := band_rotation_xNorm N m θ huc hvc
  have hw := freeFlight_X θ (hv 2)
  have hwc : energyCutoff N (freeFlight θ v) = 0 := by
    rw [← freeFlight_cutoff, hvc]
    funext k i
    simp [freeFlight]
  refine ⟨hnorm, ?_, (newton_band_cut_point N (hu 2) hw huc hwc).trans
    (newton_band_cut_point N (hu 2) (hv 2) huc hvc).symm⟩
  rw [newton_point_eq (x_add (hu 2) hw), newton_point_eq (x_add (hu 2) (hv 2)),
    strongFree_weakNorm, strongFree_weakNorm, weakNorm_physical, weakNorm_physical,
    ← xNorm_zero_eq_normAmp, ← xNorm_zero_eq_normAmp, hnorm 0]

end QG.Scalar.Laboratory
