import QG.Scalar.Fields.Newton.Cubic.NewtonCenterLocalize
import QG.Scalar.Fields.Newton.Cubic.NewtonCenterWave
import QG.Scalar.Fields.Newton.Cubic.NewtonCenterContinuity
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterMass
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageTaylor

/-! Installed center operators for the actual lower-edge tapers. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Scattering Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
  QG.Scalar.Geometry.Dirichlet
open private trialStageOmega_norm_le trialStageTheta_prime_support
  trialStageTheta_support_annulus from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialStageTaylor
open private trialOmega_continuous from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialDyadicTaylor

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private theorem positionBump_abs_le_one (b : Space3) : |trialPositionBump b| ≤ 1 := by
  rw [abs_of_nonneg (trialPositionBump_range b).1]
  exact (trialPositionBump_range b).2

private theorem positionBump_compactSupport : HasCompactSupport trialPositionBump := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) 2)
  intro b hb
  rw [Metric.mem_closedBall, dist_zero_right]
  by_contra! h
  exact hb (trialPositionBump_zero h.le)

section Tapers

variable (c : Constants) (F : Profiles) (j : ℕ) {q : ℝ}

local notation "R" => 2 * bandScale j ^ 16 / c.length
local notation "θ" => fun k => trialThetaAtLowerEdge F j q (omega c 1 k)
local notation "θ'" => fun k => trialPrimeThetaAtLowerEdge j q (omega c 1 k)

private theorem edgeTaper_measurable : Measurable θ :=
  ((trialThetaAtLowerEdge_continuous F j q).comp (trialOmega_continuous (c := c))).measurable

private theorem edgePrimeTaper_measurable : Measurable θ' :=
  ((trialPrimeThetaAtLowerEdge_continuous j q).comp (trialOmega_continuous (c := c))).measurable

private theorem edgeTaper_zero (hj : 3 ≤ j) (hq : 1 ≤ q) :
    ∀ k ∉ Metric.closedBall (0 : Space3) R, θ k = 0 := by
  intro k hk
  by_contra h
  apply hk
  rw [Metric.mem_closedBall, dist_zero_right]
  exact trialStageOmega_norm_le (c := c) j
    (trialStageTheta_support_annulus (c := c) j (trialThetaAtLowerEdge_support F hj hq) h)

/-- The bounded inverse Fourier evaluation and screened localizer at each center. -/
def newtonEdgeOperators (hj : 3 ≤ j) (hq : 1 ≤ q) (ℓ : ℝ) (hℓ : 0 < ℓ) :
    TrialEinsteinCenterOperators trialPositionBump θ θ' ℓ R := by
  let g : Space3 → ℝ := fun s => trialPositionBump (ℓ⁻¹ • s)
  have hg : Measurable g :=
    ((trialPositionBump_contDiff 0).continuous.comp (continuous_id.const_smul ℓ⁻¹)).measurable
  have hθ := edgeTaper_measurable c F j (q := q)
  have hθ₁ := fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k)
  have hθR := edgeTaper_zero c F j hj hq
  have hθ'R : ∀ k ∉ Metric.closedBall (0 : Space3) R, θ' k = 0 := by
    intro k hk
    by_contra h
    exact hk (trialStageTheta_prime_support (c := c) j (trialPrimeThetaAtLowerEdge_support j hq) h)
  have hWave := newton_center_wave hθ hθ₁ hθR
  have hLocalize := newton_center_localize hg
    (fun k => positionBump_abs_le_one (ℓ⁻¹ • k)) (trialPositionBump_scaled_integrable ℓ hℓ)
    hθ hθ₁ hθR (edgePrimeTaper_measurable c j (q := q))
    (fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k)) hθ'R
  exact
    { wave b := (hWave b).choose
      localize b := (hLocalize b).choose
      wave_apply b := (hWave b).choose_spec
      localize_apply b := (hLocalize b).choose_spec }

end Tapers

/-- The lower-edge center mass is continuous and obeys the uniform order-seven bound. -/
theorem newton_edge_operators (c : Constants) :
    ∃ K r C : ℝ, 1 ≤ K ∧ 0 < r ∧ 0 < C ∧
      ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j) {q : ℝ} (hq : 1 ≤ q) (ℓ : ℝ) (hℓ : 0 < ℓ),
        1 ≤ ℓ → ∀ (N : ℕ) (β : ℝ),
          let L := newtonEdgeOperators c F j hj hq ℓ hℓ
          Continuous (trialEinsteinCenterMass L c N β) ∧
            ∀ {t : ℝ} (x : ↥freeSpace), 0 ≤ β → β ≤ t → K * t ≤ r → ‖x‖ ≤ t →
              |trialEinsteinCenterMass L c N β x| ≤ C * t ^ 7 := by
  obtain ⟨K, r, C, hK, hr, hC, hMass⟩ := trialEinsteinInstalledCenterMass_bound c
    (trialPositionBump_contDiff 2) positionBump_compactSupport positionBump_abs_le_one
  refine ⟨K, r, C, hK, hr, hC, ?_⟩
  intro F j hj q hq ℓ hℓ hℓ₁ N β L
  have hθ := edgeTaper_measurable c F j (q := q)
  have hθ₁ := fun k => trialThetaAtLowerEdge_range F j q (omega c 1 k)
  have hθR := edgeTaper_zero c F j hj hq
  have hθ' := edgePrimeTaper_measurable c j (q := q)
  have hθ'₁ := fun k => trialPrimeThetaAtLowerEdge_range j q (omega c 1 k)
  exact ⟨newton_center_continuity c (trialPositionBump_contDiff 2) positionBump_compactSupport
    positionBump_abs_le_one L hℓ₁ hθ hθ₁ hθR hθ' hθ'₁ N β,
    fun x => hMass L hℓ₁ hθ hθ₁ hθR hθ' hθ'₁ N x⟩

end QG.Scalar.Fields
