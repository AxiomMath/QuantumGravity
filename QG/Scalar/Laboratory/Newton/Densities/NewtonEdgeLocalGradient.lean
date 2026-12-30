import QG.Scalar.Fields.Newton.Angular.NewtonEdgeLimit
import QG.Scalar.Laboratory.Newton.Localizers.NewtonLocalGradientLimit
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledCenterHessian

/-! The localizer-adjoint term on the actual lower-edge operator sequences. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open Geometry.Dirichlet
open private strongFree from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinGradientChain
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private localizeGradient from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterGradient
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private positionBump_abs_le_one positionBump_compactSupport edgeTaper_measurable
  edgePrimeTaper_measurable edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private edge_parameters free_eq_norm from QG.Scalar.Fields.Newton.Angular.NewtonEdgeLimit

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxRecDepth 8192

/-- On the lower-edge sequences, the second term of the center gradient
converges in the physical weak norm. The limiting wave contributes its
free energy as the scalar weight on the limiting density gradient. -/
theorem newton_edge_local_gradient (c : Constants) :
    ∃ r > (0 : ℝ), ∀ (F : Profiles) (a : ℝ) {q : ℝ} (hq : 1 ≤ q)
      (j : ℕ → ℕ) (hj : ∀ n, 3 ≤ j n) (A : ℕ → ℝ) (hA : ∀ n, 1 ≤ A n),
      Tendsto j atTop atTop → Tendsto A atTop atTop →
      ∀ {u : ℕ → ↥freeSpace} {x : ↥freeSpace}, ‖x‖ < r → Tendsto u atTop (𝓝 x) →
      let L n := newtonEdgeOperators c F (j n) (hj n) hq (A n) (zero_lt_one.trans_le (hA n))
      ∀ (P : ∀ n, TrialEinsteinCenterPullback (L n)),
      let N n := j n ^ 4 - 2
      let β n := trialOrderedStageBeta a (j n)
      (∀ᶠ n in atTop, AEStronglyMeasurable (fun b =>
        (P n).localizeAdjoint b (trialEinsteinDensityGradient c (N n) (β n) ((L n).localize b (u n))))
        volume) →
      (∀ᶠ n in atTop, Integrable (localizeGradient (P n) c (N n) (β n) (u n)) volume) →
      Tendsto (fun n => weakNorm ((∫ b, localizeGradient (P n) c (N n) (β n) (u n) b) -
        strongFree x • (trialEinsteinPhysicalRemainder c x • x +
          strongFree x • (trialEinsteinPhysicalGradient c).gradient x))) atTop (𝓝 0) := by
  obtain ⟨K, hK, hInstalled⟩ := trialEinsteinInstalledLocalizer_bounds (trialPositionBump_contDiff 2)
    positionBump_compactSupport positionBump_abs_le_one
  obtain ⟨r, hr, hLimit⟩ := newton_local_gradient_limit c hK
  obtain ⟨B, _, hB⟩ := newton_bump_bound
  refine ⟨r, hr, ?_⟩
  intro F a q hq j hj A hA hjt hAt u x hx hu L P N β hMeas hInt
  let θ (n : ℕ) (k : Space3) := trialThetaAtLowerEdge F (j n) q (omega c 1 k)
  let θ' (n : ℕ) (k : Space3) := trialPrimeThetaAtLowerEdge (j n) q (omega c 1 k)
  have hθ (n : ℕ) : Measurable (θ n) := edgeTaper_measurable c F (j n)
  have hθ' (n : ℕ) : Measurable (θ' n) := edgePrimeTaper_measurable c (j n)
  have hθ₁ (n : ℕ) (k : Space3) := trialThetaAtLowerEdge_range F (j n) q (omega c 1 k)
  have hθ'₁ (n : ℕ) (k : Space3) := trialPrimeThetaAtLowerEdge_range (j n) q (omega c 1 k)
  have hθt : ∀ᵐ k ∂(volume : Measure Space3), Tendsto (fun n => θ n k) atTop (𝓝 1) := by
    filter_upwards [Measure.ae_ne volume (0 : Space3)] with k hk
    exact (newton_lower_edge_taper_tendsto c F hq hk).comp hjt
  have hθ't : ∀ᵐ k ∂(volume : Measure Space3), Tendsto (fun n => θ' n k) atTop (𝓝 1) := by
    filter_upwards [Measure.ae_ne volume (0 : Space3)] with k hk
    exact (newton_prime_lower_edge_taper_tendsto c hq hk).comp hjt
  have hBound (n : ℕ) (b : Space3) :
      ‖(L n).localize b‖ ≤ K ∧ ∀ v, weakNorm ((L n).localize b v) ≤ weakNorm v := by
    obtain ⟨_, h⟩ := hInstalled (L n) (hA n) (hθ n) (hθ₁ n)
      (edgeTaper_zero c F _ (hj n) hq) (hθ' n) (hθ'₁ n)
    exact ⟨(h b).1, (h b).2.2⟩
  have hFixed (b : Space3) (v : ↥freeSpace) :
      Tendsto (fun n => (L n).localize b v) atTop (𝓝 v) := by
    apply newton_strong_screen A hA hAt b θ θ' hθ (fun n => taper_abs (hθ₁ n))
      hθ' (fun n => taper_abs (hθ'₁ n)) hθt hθ't tendsto_const_nhds
    intro n
    exact trialEinsteinInstalledLocalizer_eq (L n)
      (((trialPositionBump_contDiff 0).continuous.comp (continuous_id.const_smul (A n)⁻¹)).measurable)
      (fun k => positionBump_abs_le_one ((A n)⁻¹ • k))
      (trialPositionBump_scaled_integrable _ (zero_lt_one.trans_le (hA n)))
      (hθ n) (hθ₁ n) (edgeTaper_zero c F _ (hj n) hq) (hθ' n) (hθ'₁ n)
      b (hB _ (hA n) b) v
  let w n := trialEinsteinTaperedPosition (hθ n) (taper_abs (hθ₁ n)) (weakHilbert (u n))
  obtain ⟨w₀, hwt, hw₀⟩ := newton_tapered_position_tendsto θ hθ (fun n => taper_abs (hθ₁ n))
    hθt ((weakHilbert.continuous.tendsto _).comp hu)
  obtain ⟨hN, hβ⟩ := edge_parameters a hjt
  have hβ₀ : ∀ᶠ n in atTop, 0 ≤ β n :=
    Eventually.of_forall fun n => by
      dsimp only [β, trialOrderedStageBeta]
      positivity
  let D (n : ℕ) (b : Space3) :=
    (P n).localizeAdjoint b (trialEinsteinDensityGradient c (N n) (β n) ((L n).localize b (u n)))
  have hEq (n : ℕ) : (fun b => ‖w n b‖ ^ 2 • D n b) =ᵐ[volume]
      localizeGradient (P n) c (N n) (β n) (u n) := by
    filter_upwards [trialEinsteinTaperedPosition_ae (L n) (hθ n)
      (taper_abs (hθ₁ n)) (edgeTaper_zero c F _ (hj n) hq) (u n)] with b hb
    exact congrArg (fun z => ‖z‖ ^ 2 • D n b) hb
  have hInt' : ∀ᶠ n in atTop, Integrable (fun b => ‖w n b‖ ^ 2 • D n b) volume :=
    hInt.mono fun n hn => hn.congr (hEq n).symm
  have hResult := hLimit w w₀ N β (fun n => (L n).localize) (fun n => (P n).localizeAdjoint)
    hx hu hwt hN hβ hβ₀ (fun n b => (hBound n b).1) (fun n b => (hBound n b).2)
    hFixed (fun n => (P n).localize_identity) hMeas hInt'
  rw [hw₀, free_eq_norm] at hResult
  exact hResult.congr fun n => by rw [integral_congr_ae (hEq n)]

end QG.Scalar.Laboratory
