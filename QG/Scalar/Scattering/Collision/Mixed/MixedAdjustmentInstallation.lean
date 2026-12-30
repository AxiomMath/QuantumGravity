import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentSmoothness
import QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentCubicOrder

/-! Install the fixed profile in the canonical collision datum. -/

noncomputable section
open Filter Set
open scoped NNReal Topology

namespace QG.Scalar.Scattering
open ScalarModel

open private physicalRestCentre from QG.Scalar.Scattering.Collision.Mixed.FixedTotalMixedAdjustment
open private mixedProfileWeight_pos from QG.Scalar.Scattering.Collision.Mixed.MixedAdjustmentPicard

/-- The fixed point of the exact physical Picard update yields an installed
canonical adjustment once its positive-mass smoothness and cubic order
are available. The datum uses the same profile and the same signed block
prescription, with exact zero on and beyond the original ceiling. -/
theorem exists_installedMixedAdjustment_of_picard (A : CollisionData) (c : Constants) {T : ℝ}
    (hT : T ∈ Ioo (0 : ℝ) 1) (G : MixedAdjustmentGroups c T)
    {Φ : MixedAdjustmentTrial T → MixedAdjustmentTrial T} (hΦ : ContractingWith (1/2 : ℝ≥0) Φ)
    (hUpdate : ∀ r t, (Φ r).val t = r.val t -
      (mixedAdjustmentIsolatedDefect A c r t + mixedAdjustmentCoupledDefect A c G r t) /
        (physicalMixedAdjustmentSlope A * mixedProfileWeight t))
    (hSmooth : ∀ n : ℕ, ContDiffOn ℝ n (mixedAdjustmentProfile hΦ.fixedPoint) (Ioi 0))
    (hOrder : ∃ b B : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |mixedAdjustmentProfile hΦ.fixedPoint t| ≤ B * t^3 * (1 + |Real.log t|)^b) :
    ∃ α : Adjustment, α.β = mixedAdjustmentProfile hΦ.fixedPoint ∧
      (∀ t ≥ T, α.β t = 0) ∧
      prescribedBlock (adjusted A α) c true = trialPrescribedBlock A c (mixedAdjustmentProfile hΦ.fixedPoint) ∧
      ∀ t : PositiveMassParameter,
        fixedTotalMixedDeflection A c α.β ((α.smooth 0).continuousOn)
          (physicalRestCentre c t) (G hΦ.fixedPoint t) = deflection (orderedExponential c A t) t := by
  let r := hΦ.fixedPoint
  let α : Adjustment := ⟨mixedAdjustmentProfile r, hSmooth,
    ⟨T,hT,fun _ ht => mixedAdjustmentProfile_zero_above r ht⟩, hOrder⟩
  refine ⟨α, rfl, fun _ ht => mixedAdjustmentProfile_zero_above r ht,
    (trialPrescribedBlock_adjusted A c α).symm, ?_⟩
  intro t
  have hFix := congrArg (fun q : MixedAdjustmentTrial T => q.val t) hΦ.fixedPoint_isFixedPt
  change (Φ r).val t = r.val t at hFix
  rw [hUpdate] at hFix
  have hZeroDiv : (mixedAdjustmentIsolatedDefect A c r t + mixedAdjustmentCoupledDefect A c G r t) /
      (physicalMixedAdjustmentSlope A * mixedProfileWeight t) = 0 := by linarith
  have hZero := (div_eq_zero_iff.mp hZeroDiv).resolve_right
    (mul_pos (physicalMixedAdjustmentSlope_pos A) (mixedProfileWeight_pos t)).ne'
  unfold mixedAdjustmentIsolatedDefect mixedAdjustmentCoupledDefect at hZero
  have hMatch : ‖mixedAdjustmentIsolated A c r t + mixedAdjustmentCorrection A c G r t‖^2 =
      deflection (orderedExponential c A t) t := by linarith
  exact hMatch

end QG.Scalar.Scattering
