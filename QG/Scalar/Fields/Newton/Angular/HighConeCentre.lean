import QG.Scalar.Fields.Newton.Angular.HighConeBias
import QG.Scalar.Fields.Newton.Angular.HighConeIntegral
import QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
import QG.Scalar.Geometry.Dirichlet.StrongBounds

/-! The biased cone bound for the actual lower-edge center mass. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Scattering Canonical.BH.RegularFlow
open Canonical.CellRegion (bandScale omega trialProfiles)
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private positionBump_compactSupport positionBump_abs_le_one edgeTaper_measurable
  edgePrimeTaper_measurable edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakNorm_physical from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private remainderCut strongFree_weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinDensityJets

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

/-- A stagewise additive bound on the defect increase of each actual
localized wave suffices for the integrated cone estimate. The input
strong radius is uniform in the stage and position scale. -/
theorem high_cone_centre (c : Constants)
    (hCone : ∃ ρ > 0, ∀ {R : ℝ} {z : Amp}, 0 ≤ R → inBall ρ z →
      (∀ᵐ k ∂volume, R < ‖k‖ → z k = 0) → ‖flux z‖ ≤ (einsteinStationary c).E z) :
    ∃ r > 0, ∀ a > (0 : ℝ), ∀ᶠ j : ℕ in atTop, ∃ ε > 0,
      ∀ (hj : 3 ≤ j) (A : ℝ) (hA : 1 ≤ A) {y : Amp} (hy : X 2 y),
        xNorm 2 y ≤ r → ∀ a' ≥ a,
        (∀ b, trialOrderedPhysicalDefect
          (trialLocalizedWave (fun s => trialPositionBump (A⁻¹ • s))
            (fun k => trialThetaAtLowerEdge trialProfiles j 1 (omega c 1 k))
            (fun k => trialPrimeThetaAtLowerEdge j 1 (omega c 1 k)) b y) ≤
          trialOrderedPhysicalDefect y + ε) →
        -((normAmp y ^ 2) ^ 2 * trialOrderedPhysicalDefect y) ≤
          trialEinsteinCenterMass
            (newtonEdgeOperators c trialProfiles j hj (q := 1) le_rfl A (zero_lt_one.trans_le hA))
            c (j ^ 4 - 2) (trialOrderedStageBeta a' j) (trialStrongPoint hy) := by
  obtain ⟨s, hs, hBias⟩ := high_cone_bias c hCone
  have hη := trialPositionBump_contDiff 2
  obtain ⟨K, hK, hInstalled⟩ :=
    trialEinsteinInstalledLocalizer_bounds hη positionBump_compactSupport positionBump_abs_le_one
  let D := Real.sqrt (Fintype.card Component)
  have hD : 0 < D := Real.sqrt_pos.mpr (by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Component))
  have hDK : 0 < D * K := mul_pos hD (zero_lt_one.trans_le hK)
  refine ⟨s / (D * K), div_pos hs hDK, ?_⟩
  intro a ha
  filter_upwards [hBias a ha] with j hStage
  obtain ⟨ε, hε, hPoint⟩ := hStage
  refine ⟨ε, hε, ?_⟩
  intro hj A hA y hy hSize a' ha' hDefect
  let L := newtonEdgeOperators c trialProfiles j hj (q := 1) le_rfl A (zero_lt_one.trans_le hA)
  have hθ := edgeTaper_measurable c trialProfiles j (q := 1)
  have hθ₁ := fun k => trialThetaAtLowerEdge_range trialProfiles j 1 (omega c 1 k)
  have hθR := edgeTaper_zero c trialProfiles j hj (q := 1) le_rfl
  have hθ' := edgePrimeTaper_measurable c j (q := 1)
  have hθ'₁ := fun k => trialPrimeThetaAtLowerEdge_range j 1 (omega c 1 k)
  obtain ⟨_, hLocal⟩ := hInstalled L hA hθ hθ₁ hθR hθ' hθ'₁
  have hd : 0 ≤ trialOrderedPhysicalDefect y :=
    (trialOrderedMeasured_bounds (Θ := fun _ => 0) (amplitude_norm_of_X hy).1 measurable_const
      (fun _ => ⟨le_rfl, zero_le_one⟩)).2.1.1
  have hDegree : j ^ 4 - 2 + 2 = j ^ 4 :=
    Nat.sub_add_cancel ((show 2 ≤ j by omega).trans
      (le_self_pow₀ (show 1 ≤ j by omega) (by decide)))
  refine high_cone_integral_physical L hη positionBump_compactSupport positionBump_abs_le_one
    hA hθ hθ₁ hθR hθ' hθ'₁ c (j ^ 4 - 2) (trialOrderedStageBeta a' j) hy ?_
  intro b
  let z := trialLocalizedWave (fun s => trialPositionBump (A⁻¹ • s))
    (fun k => trialThetaAtLowerEdge trialProfiles j 1 (omega c 1 k))
    (fun k => trialPrimeThetaAtLowerEdge j 1 (omega c 1 k)) b y
  obtain ⟨hz, hStrong, hSupport⟩ := L.localize_apply b hy
  have hRadial : ∀ᵐ k ∂volume, 2 * bandScale j ^ 16 / c.length < ‖k‖ → z k = 0 := by
    simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hSupport
  have hLocalSize : xNorm 2 z ≤ s := calc
    _ ≤ D * ‖trialStrongPoint hz‖ := xNorm_le_coordinates hz
    _ = D * ‖L.localize b (trialStrongPoint hy)‖ := by rw [hStrong]
    _ ≤ D * (‖L.localize b‖ * ‖trialStrongPoint hy‖) :=
      mul_le_mul_of_nonneg_left ((L.localize b).le_opNorm _) hD.le
    _ ≤ D * (K * xNorm 2 y) := mul_le_mul_of_nonneg_left
      (mul_le_mul (hLocal b).1 (coordinates_norm_le_xNorm hy) (norm_nonneg _)
        (zero_le_one.trans hK)) hD.le
    _ = (D * K) * xNorm 2 y := (mul_assoc _ _ _).symm
    _ ≤ s := (le_div_iff₀' hDK).mp hSize
  rw [← hStrong, remainderCut, hDegree, strongFree_weakNorm, weakNorm_physical hz]
  have hβ : trialOrderedStageBeta a j ≤ trialOrderedStageBeta a' j :=
    mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ha') (Real.exp_pos _).le
  exact (hPoint hz hRadial hLocalSize _ hd (hDefect b)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hβ (sq_nonneg _)))

end QG.Scalar.Fields
