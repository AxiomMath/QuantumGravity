import QG.Scalar.Fields.Newton.Angular.NewtonTaperLimit
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPosition

/-! Strong convergence to the untapered position wave. -/

noncomputable section

open Filter MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Scattering QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Records (rotorSpatialInverse)
open private phaseVectorIso taperedPhase taperedPhase_ae taperedPhase_norm
  complexTaper_measurable complexTaper_bound from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinCenterPosition

set_option autoImplicit false
set_option synthInstance.maxSize 2048

private theorem tapered_phase_tendsto (θ : ℕ → Space3 → ℝ) (hθ : ∀ n, Measurable (θ n))
    (hθ₁ : ∀ n k, |θ n k| ≤ 1)
    (hlim : ∀ᵐ k ∂(volume : Measure Space3), Tendsto (fun n => θ n k) atTop (𝓝 1))
    (p : HilbertPhase) :
    Tendsto (fun n => taperedPhase (hθ n) (hθ₁ n) p) atTop (𝓝 p) := by
  let T (n : ℕ) := taperedPhase (hθ n) (hθ₁ n)
  have hc : ∀ᵐ k ∂(volume : Measure Space3), Tendsto (fun n => (θ n k : ℂ)) atTop (𝓝 1) := by
    filter_upwards [hlim] with k hk
    change Tendsto (Complex.ofReal ∘ fun n => θ n k) atTop (𝓝 (1 : ℂ))
    rw [← Complex.ofReal_one]
    exact (Complex.continuous_ofReal.tendsto (1 : ℝ)).comp hk
  have hCoord (i : Component) : Tendsto (fun n => (T n p).ofLp i) atTop (𝓝 (p.ofLp i)) := by
    have hM := newton_waveL2Multiplier_tendsto_one (fun n => complexTaper_measurable (hθ n))
      (fun n => complexTaper_bound (hθ₁ n)) hc (p.ofLp i)
    refine hM.congr fun n => Lp.ext ?_
    exact (waveL2Multiplier_ae (complexTaper_measurable (hθ n)) (complexTaper_bound (hθ₁ n))
      (p.ofLp i)).trans (taperedPhase_ae (hθ n) (hθ₁ n) p i).symm
  have hPi : Tendsto (fun n => (T n p).ofLp) atTop (𝓝 p.ofLp) := tendsto_pi_nhds.mpr hCoord
  exact ((PiLp.continuous_toLp 2 (fun _ : Component => Lp ℂ 2 (volume : Measure Space3))).tendsto
    p.ofLp).comp hPi

/-- The tapered position waves of converging weak phases converge to
the untapered inverse Fourier wave of the limit, preserving its norm. -/
theorem newton_tapered_position_tendsto (θ : ℕ → Space3 → ℝ) (hθ : ∀ n, Measurable (θ n))
    (hθ₁ : ∀ n k, |θ n k| ≤ 1)
    (hlim : ∀ᵐ k ∂(volume : Measure Space3), Tendsto (fun n => θ n k) atTop (𝓝 1))
    {u : ℕ → HilbertPhase} {p : HilbertPhase} (hu : Tendsto u atTop (𝓝 p)) :
    ∃ P : Lp (PiLp 2 (fun _ : Component => ℂ)) 2 (volume : Measure Space3),
      Tendsto (fun n => trialEinsteinTaperedPosition (hθ n) (hθ₁ n) (u n)) atTop (𝓝 P) ∧
      ‖P‖ = ‖p‖ := by
  let T (n : ℕ) := taperedPhase (hθ n) (hθ₁ n)
  have hErr : Tendsto (fun n => T n (u n - p)) atTop (𝓝 0) :=
    squeeze_zero_norm (fun n => taperedPhase_norm (hθ n) (hθ₁ n) (u n - p))
      (tendsto_iff_norm_sub_tendsto_zero.mp hu)
  have hFixed : Tendsto (fun n => T n p) atTop (𝓝 p) := tapered_phase_tendsto θ hθ hθ₁ hlim p
  have hPhase : Tendsto (fun n => T n (u n)) atTop (𝓝 p) := by
    simpa only [← map_add, sub_add_cancel, zero_add] using hErr.add hFixed
  let U := rotorSpatialInverse (PiLp 2 (fun _ : Component => ℂ))
  refine ⟨U (phaseVectorIso p), ?_, ?_⟩
  · exact (U.continuous.tendsto _).comp ((phaseVectorIso.continuous.tendsto _).comp hPhase)
  · rw [LinearIsometryEquiv.norm_map, LinearIsometry.norm_map]

end QG.Scalar.Fields
