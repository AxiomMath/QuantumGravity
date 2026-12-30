import QG.Scalar.Measurements.Survey.Apparatus.NativePilotClipForm
import QG.Boson.Functional

/-! The scaled rim symbol in the original Stone functional calculus. -/

noncomputable section

open MeasureTheory
open scoped FourierTransform

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.Boson QG.Recognition
open QG.Scalar.Laboratory.NativePilotAdmission (bounded_eq_stoneFourier)
open private schwartzBB stoneFourier_integrable from QG.Scalar.Measurements.Survey.Apparatus.NativePilotClipForm

set_option autoImplicit false

/-- Scale the spectral coordinate while retaining the Fourier transform
of the original Schwartz symbol. -/
theorem stationRimFourier {H : Hilbert} {A : Spectrum H} {U : ℝ → Unitary H H}
    (hU : Stone A U) (f : SchwartzMap ℝ ℂ) {d : ℝ} (hd : 0 < d) (v : H.E) :
    Integrable (fun ξ : ℝ => (𝓕 f) ξ • U (2 * Real.pi * ξ / d) v) ∧
    A.bounded (fun r => (d:ℂ) * f (r/d)) v =
      (d:ℂ) • ∫ ξ : ℝ, (𝓕 f) ξ • U (2 * Real.pi * ξ / d) v := by
  let q : ℝ → ℝ := fun r => r / d
  have hq : Measurable q := measurable_id.div_const d
  let B : Spectrum H := (marginal A hq).spectral
  let V : ℝ → Unitary H H := fun t => U (t / d)
  have hV : Stone B V := by
    apply stoneOfGroup
    intro t u
    have hWave : wave (t / d) = wave t ∘ q := by
      funext r
      simp only [Function.comp_apply, wave, q]
      have he : (t / d) * r = t * (r / d) := by field_simp [hd.ne']
      rw [he]
    change U (t / d) u = B.bounded (wave t) u
    calc
      _ = A.bounded (wave (t / d)) u := hU.1 (t / d) u
      _ = _ := by rw [hWave, ← marginalBounded A hq (waveBB t)]
  refine ⟨stoneFourier_integrable hV f v, ?_⟩
  have hSymbol : ((d : ℂ) • (f : ℝ → ℂ)) ∘ q = fun r => (d : ℂ) * f (r / d) := rfl
  rw [← hSymbol, ← marginalBounded A hq (bbSmul (d : ℂ) (schwartzBB f))]
  change B.bounded ((d : ℂ) • (f : ℝ → ℂ)) v = _
  rw [bounded_smul B (schwartzBB f), bounded_eq_stoneFourier hV]

end QG.Scalar.Measurements.Stations
