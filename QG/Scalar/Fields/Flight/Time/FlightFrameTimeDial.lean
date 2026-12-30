import QG.Scalar.BlackHoles.Records.Histories.DialWidth

noncomputable section

namespace QG.Scalar.Fields

open Records Set Filter

set_option autoImplicit false

theorem flight_frame_time_dial {T : ℝ} (k : ℤ) {s : ℝ} {u : ℝ → ℂ}
    {D H l r B : ℝ} {v : ℂ}
    (hu : ∃ e : ℂ, ‖e‖ ≤ B ∧ HasDerivAt u
      (Complex.I * (r:ℂ) * u s + (l:ℂ) * v + e) s)
    (he : dialCenteredFreq T k + r = D * H) :
    let a := fun t : ℝ => (fourier k (t : AddCircle T) : ℂ)
    (∀ t, ‖a t‖ = 1) ∧ ∃ e : ℂ, ‖e‖ ≤ B ∧
      HasDerivAt (fun t => a t * u t)
        (Complex.I * ((D*H:ℝ):ℂ) * (a s * u s) + (l:ℂ) * (a s * v) + e) s := by
  intro a
  have hNorm (t : ℝ) : ‖a t‖ = 1 := Circle.norm_coe _
  obtain ⟨e, heBound, hDeriv⟩ := hu
  refine ⟨hNorm, a s * e, ?_, ?_⟩
  · rwa [norm_mul, hNorm, one_mul]
  have hFreq : (2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (T : ℂ)) =
      Complex.I * (dialCenteredFreq T k : ℂ) := by
    push_cast [dialCenteredFreq]
    ring
  have ha : HasDerivAt a (Complex.I * (dialCenteredFreq T k : ℂ) * a s) s := by
    simpa only [hFreq] using hasDerivAt_fourier T k s
  convert ha.mul hDeriv using 1
  rw [← he, Complex.ofReal_add]
  ring

end QG.Scalar.Fields
