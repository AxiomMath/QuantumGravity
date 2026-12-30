import QG.Scalar.Dynamics.Einstein.Transport.OrbitSubsequence
import QG.Scalar.Geometry.Flow.CutCompact

/-! Restricting terminal readings to a subsequence and changing limiting targets. -/

noncomputable section

open Filter
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Fields Boson
open QG.Scalar.Geometry.Dirichlet (x_sub xNorm_sub_le_add xNorm_zero_eq_normAmp)
open private jointColumn_extend from QG.Scalar.Dynamics.Radiation.Trials.LargeBroadSubsequence

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {f : Factors x} {S : Sectors x.H}
    {L a : ℕ → ℝ} {p z : ℕ → Amp}

/-- The calibrated reading restricts to a strictly increasing sequence of cuts. -/
theorem OrbitReading.subseq (h : OrbitReading f S L p z a) {φ : ℕ → ℕ}
    (hφ : StrictMono φ) (hL : ∀ᶠ n in atTop, 0 ≤ L n) :
    OrbitReading f S (L ∘ φ) (p ∘ φ) (z ∘ φ) (a ∘ φ) := by
  obtain ⟨r, grad, b, hp, hr, hCal, hGrad, hSize, ⟨k, hk⟩, hEnergy, hCentre⟩ := h
  have hTop := hφ.tendsto_atTop
  refine ⟨r ∘ φ, grad ∘ φ, b ∘ φ, hp.subseq hφ, hr.subseq hφ, ?_,
    hTop.eventually hGrad, fun ε hε => hTop.eventually (hSize ε hε), ⟨k, hTop.eventually hk⟩,
    hEnergy.comp hTop, hCentre.comp hTop⟩
  intro v hv q hq
  obtain ⟨u, hu, hError⟩ := hCal _ (jointColumn_extend hL hφ hv) q hq
  refine ⟨u ∘ φ, hu.subseq hTop, ?_⟩
  simpa only [Function.comp_apply, hφ.injective.extend_apply] using hTop.eventually hError

/-- The same calibration reads moving physical and energy targets with the given limits. -/
theorem OrbitReading.limit {v : Amp} {b : ℝ}
    (h : OrbitReading f S L p (fun _ => v) (fun _ => b)) (hv : SmoothEnergy v)
    (hz : ∀ n, SmoothEnergy (z n))
    (hClose : Tendsto (fun n => xNorm 0 (z n - v)) atTop (𝓝 0))
    (ha : Tendsto a atTop (𝓝 b)) : OrbitReading f S L p z a := by
  obtain ⟨r, grad, d, hp, hr, hCal, hGrad, hSize, hBand, hEnergy, hCentre⟩ := h
  refine ⟨r, grad, d, hp, hr, hCal, hGrad, hSize, hBand, ?_, ?_⟩
  · have hDiff : Tendsto (fun n => b - a n) atTop (𝓝 0) := by
      simpa only [sub_self] using ha.const_sub b
    simpa only [sub_add_sub_cancel, add_zero] using hEnergy.add hDiff
  · have hSum : Tendsto (fun n => normAmp (r n - v) + xNorm 0 (z n - v)) atTop (𝓝 0) := by
      simpa only [add_zero] using hCentre.add hClose
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hSum
    · intro n
      exact Real.sqrt_nonneg _
    · intro n
      simpa only [sub_sub_sub_cancel_right, xNorm_zero_eq_normAmp] using
        xNorm_sub_le_add (x_sub (hr.smooth n 0) (hv 0)) (x_sub (hz n 0) (hv 0))

end QG.Scalar.Dynamics.Einstein
