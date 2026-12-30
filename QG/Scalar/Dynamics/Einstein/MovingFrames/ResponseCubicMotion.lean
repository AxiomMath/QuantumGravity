import QG.Scalar.Dynamics.Einstein.MovingFrames.MovingNormal
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCubicExpansion
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseCubicSharp
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseScaleSharpen
import QG.Scalar.Dynamics.Einstein.MovingFrames.ResponseSteps

noncomputable section

open Filter

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false

/-- Signed step estimates sharpen the polynomial cubic coefficients
and supply the motion estimate on every incident column. -/
theorem ScaleMotion.of_cubic_steps {H : Hilbert} {E : Spectrum H} {s : ResponseScale}
    {A : ℕ → ℝ → Op H} (hE : E.nonnegative)
    (hStrong : ∀ᶠ n in atTop, ResponseStrong (A n))
    (hValue : ∀ {u}, ScaleColumn E s 1 u → ScaleColumn E s 1 (fun n => A n 0 (u n)))
    (hCubic : ∀ {u}, ScaleColumn E s 1 u → ∃ d e, ScalePolynomial E s d ∧
      ScalePolynomial E s e ∧ ResponseCubic s (fun n t => A n t (u n)) d e)
    (hSteps : ∀ {u}, ScaleColumn E s 1 u → ∀ k : ℕ, 1 ≤ k →
      ResponseSteps s k (fun n => A n 0 (u n))
        (fun n => A n (((s.L n)^k)⁻¹) (u n))
        (fun n => A n (-((s.L n)^k)⁻¹) (u n))) :
    ScaleMotion E s A := by
  apply ScaleMotion.of_normal hStrong
  intro u hu
  obtain ⟨d, e, ⟨kD, hd⟩, ⟨kE, he⟩, hExpansion⟩ := hCubic hu
  obtain ⟨hNormD, hNormE⟩ := hExpansion.sharp (fun k hk => hSteps hu k hk)
  have hR : ∀ᶠ n in atTop, 1 ≤ s.R n := s.range.mono fun _ hn => hn.1
  have hR₂ : ∀ᶠ n in atTop, 1 ≤ (s.R * s.R) n :=
    hR.mono fun _ hn => one_le_mul_of_one_le_of_one_le hn hn
  have hPrice {k : ℕ} {p : ℕ → ℝ} (hp : ∀ᶠ n in atTop, 1 ≤ p n) :
      (fun n => (s.L n)^k) ≤ᶠ[atTop] (fun n => (s.L n)^k * p n) := by
    filter_upwards [s.range, hp] with n hn hpn
    have hL : 0 ≤ s.L n := zero_le_one.trans (hn.1.trans hn.2)
    exact le_mul_of_one_le_right (pow_nonneg hL _) hpn
  refine ⟨d, e, hValue hu, ?_, ?_, hExpansion.expansion⟩
  · exact (hd.mono (hPrice hR)).sharpen hE
      (hR.mono fun _ hn => zero_le_one.trans hn) hNormD
  · exact (he.mono (hPrice hR₂)).sharpen hE
      (hR₂.mono fun _ hn => zero_le_one.trans hn) hNormE

end QG.Scalar.Fields
