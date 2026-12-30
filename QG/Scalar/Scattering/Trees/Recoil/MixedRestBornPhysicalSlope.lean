import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCoefficient
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornTransport
import QG.Scalar.Scattering.Trees.Recoil.MixedRestBornCosineLaw

/-! Identification of the isolated mixed Born pairing with its measured slope. -/
noncomputable section
namespace QG.Scalar.Scattering
open ScalarModel
open scoped InnerProductSpace

theorem mixedRestBorn_spin_sum (c : Constants) (v u : Angle)
    (hlo : -1 < ⟪u.val, v.val⟫_ℝ) (hhi : ⟪u.val, v.val⟫_ℝ < 1) :
    (∑ i, ∑ j, ‖(1 - ⟪v.val, u.val⟫_ℝ) • mixedRestBornKernel c v u i j‖ ^ 2) =
      128 * Real.pi ^ 2 * (1 + ⟪u.val, v.val⟫_ℝ) ^ 2 :=
  mixedRestBorn_spin_sum_of_plane c u v hlo hhi fun _ hr p q =>
    MixedRestBornJet.common_plane_coefficient c hr p q

/-- The actual Cartesian Born pairing uses the declared physical angular
measures and the compactly supported adjustment bump. -/
theorem mixedRestBorn_pairing_eq_slope (A : CollisionData) (c : Constants) :
    2 * (⟪mixedRestBornBase c, mixedRestBornDirection A c⟫_ℂ).re =
      physicalMixedAdjustmentSlope A :=
  mixedRestBorn_pairing_of_spin_sum_and_cosine A c (mixedRestBorn_spin_sum c)
    mixedRestRelativeCosine_push

/-- For fixed collision data and constants, the isolated secant holds on
both complete trial balls once the common ceiling is sufficiently small. -/
theorem mixedAdjustmentIsolatedDefect_secant (A : CollisionData) (c : Constants) :
    ∃ e > (0 : ℝ), ∀ (T : ℝ), T ≤ e → ∀ (r s : MixedAdjustmentTrial T)
      (t : PositiveMassParameter), t.val < T →
      |mixedAdjustmentIsolatedDefect A c r t - mixedAdjustmentIsolatedDefect A c s t -
        physicalMixedAdjustmentSlope A * (mixedAdjustmentProfile r t - mixedAdjustmentProfile s t)| ≤
        (physicalMixedAdjustmentSlope A * mixedProfileWeight t) / 4 * dist r s :=
  mixedAdjustmentIsolatedDefect_secant_of_born_pairing A c (mixedRestBorn_pairing_eq_slope A c)

end QG.Scalar.Scattering
