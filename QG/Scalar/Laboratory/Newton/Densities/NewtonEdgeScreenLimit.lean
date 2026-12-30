import QG.Scalar.Fields.Newton.Angular.NewtonEdgeLimit

/-! The two lower-edge position limits at one moving strong input. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Fields Canonical.CellRegion Canonical.RadialDelay Canonical.CellFrame
open Geometry.Dirichlet
open private weakHilbert weakNorm from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear
open private taper_abs from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinInstalledLocalizer
open private positionBump_abs_le_one edgeTaper_measurable edgePrimeTaper_measurable
  edgeTaper_zero from QG.Scalar.Fields.Newton.Angular.NewtonEdgeOperators
open private CenterWaveLp from QG.Scalar.Fields.Newton.Activation.NewtonIntensityLimit

set_option autoImplicit false
set_option synthInstance.maxSize 2048

/-- The same wave converges in L² and the localizer converges at
every center. This supplies both terms of the physical derivative. -/
theorem newton_edge_screen_limit (c : Constants) (F : Profiles) {q : ℝ} (hq : 1 ≤ q)
    (j : ℕ → ℕ) (hj : ∀ n, 3 ≤ j n) (A : ℕ → ℝ) (hA : ∀ n, 1 ≤ A n)
    (hjt : Tendsto j atTop atTop) (hAt : Tendsto A atTop atTop)
    {u : ℕ → ↥freeSpace} {x : ↥freeSpace} (hu : Tendsto u atTop (𝓝 x)) :
    let L n := newtonEdgeOperators c F (j n) (hj n) hq (A n) (zero_lt_one.trans_le (hA n))
    (∃ (w : ℕ → CenterWaveLp) (w₀ : CenterWaveLp), Tendsto w atTop (𝓝 w₀) ∧
      ‖w₀‖ = weakNorm x ∧ ∀ n, ⇑(w n) =ᵐ[volume] fun b => (L n).wave b (u n)) ∧
      ∀ b, Tendsto (fun n => (L n).localize b (u n)) atTop (𝓝 x) := by
  intro L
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
  obtain ⟨w₀, hwt, hw₀⟩ := newton_tapered_position_tendsto θ hθ (fun n => taper_abs (hθ₁ n))
    hθt ((weakHilbert.continuous.tendsto _).comp hu)
  refine ⟨⟨_,w₀,hwt,hw₀,fun n => trialEinsteinTaperedPosition_ae (L n) (hθ n)
    (taper_abs (hθ₁ n)) (edgeTaper_zero c F _ (hj n) hq) (u n)⟩,?_⟩
  obtain ⟨B,_,hB⟩ := newton_bump_bound
  intro b
  apply newton_strong_screen A hA hAt b θ θ' hθ (fun n => taper_abs (hθ₁ n))
    hθ' (fun n => taper_abs (hθ'₁ n)) hθt hθ't hu
  intro n
  exact trialEinsteinInstalledLocalizer_eq (L n)
    (((trialPositionBump_contDiff 0).continuous.comp (continuous_id.const_smul (A n)⁻¹)).measurable)
    (fun k => positionBump_abs_le_one ((A n)⁻¹ • k))
    (trialPositionBump_scaled_integrable _ (zero_lt_one.trans_le (hA n)))
    (hθ n) (hθ₁ n) (edgeTaper_zero c F _ (hj n) hq) (hθ' n) (hθ'₁ n) b (hB _ (hA n) b) (u n)

end QG.Scalar.Laboratory
