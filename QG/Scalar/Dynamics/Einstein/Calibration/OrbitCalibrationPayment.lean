import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationClipSecond

/-! The two quadratic pairs cancel the squared inverse reading.
Keep a paired test in the same annulus even in the cross terms. -/

noncomputable section

open Filter Set
open scoped Topology

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Boson Fields
open MeasureTheory Recognition Scattering Scattering.ParticleCalibration QG.Spectral
open scoped ComplexConjugate InnerProductSpace Classical ContDiff

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192

variable {c : Constants} {j : ℕ} {ℓ : ℝ}

/-- Product rule for the cutoff R and bare integral P. The scaled
bounds remain valid when the band is empty. In the last two
inequalities the test v is kept with its paired centre or input. -/
theorem orbit_calibration_payment {A B a D p q r s u : ℝ}
    {R Rv Rw Rwv P Pv Pw Pwv : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (ha : 0 ≤ a) (hD : 0 ≤ D) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : 0 ≤ u)
    (hR : a^4 * |R| ≤ A) (hRw : a^5 * |Rw| ≤ A*u)
    (hRv : a^6 * |Rv| ≤ A*q) (hRwv : a^7 * |Rwv| ≤ A*(a*s + q*u))
    (hP : |P| ≤ B*a^4*D) (hPv : |Pv| ≤ 4*B*a^2*p*D) (hPw : |Pw| ≤ 4*B*a^3*u*D)
    (hPwv : |Pwv| ≤ 16*B*(a^2*r + a*p*u)*D) :
    let C := 25*A*B
    |R*P| ≤ C*D ∧
    a^2 * |R*Pv + Rv*P| ≤ C*(p+q)*D ∧
    a * |R*Pw + Rw*P| ≤ C*u*D ∧
    a^3 * |(R*Pwv + Rw*Pv) + (Rv*Pw + Rwv*P)| ≤ C*(a*(r+s) + (p+q)*u)*D := by
  dsimp only
  refine ⟨?_,?_,?_,?_⟩
  · rw [abs_mul]
    have h := mul_le_mul_of_nonneg_left hP (abs_nonneg R)
    linarith only [h, mul_le_mul_of_nonneg_right hR (show 0 ≤ B*D by positivity),
      show 0 ≤ A*B*D by positivity]
  · refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (sq_nonneg a)).trans ?_
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul_of_nonneg_left hPv (show 0 ≤ a^2*|R| by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hP (show 0 ≤ a^2*|Rv| by positivity)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hR (show 0 ≤ B*p*D by positivity),
      mul_le_mul_of_nonneg_right hRv (show 0 ≤ B*D by positivity),
      show 0 ≤ A*B*p*D by positivity, show 0 ≤ A*B*q*D by positivity]
  · refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) ha).trans ?_
    rw [abs_mul,abs_mul]
    have h₁ := mul_le_mul_of_nonneg_left hPw (show 0 ≤ a*|R| by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hP (show 0 ≤ a*|Rw| by positivity)
    linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hR (show 0 ≤ B*u*D by positivity),
      mul_le_mul_of_nonneg_right hRw (show 0 ≤ B*D by positivity),
      show 0 ≤ A*B*u*D by positivity]
  · refine (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
      (add_le_add (abs_add_le _ _) (abs_add_le _ _))) (pow_nonneg ha 3)).trans ?_
    simp only [abs_mul]
    have h₁ := mul_le_mul_of_nonneg_left hPwv (show 0 ≤ a^3*|R| by positivity)
    have h₂ := mul_le_mul_of_nonneg_left hPv (show 0 ≤ a^3*|Rw| by positivity)
    have h₃ := mul_le_mul_of_nonneg_left hPw (show 0 ≤ a^3*|Rv| by positivity)
    have h₄ := mul_le_mul_of_nonneg_left hP (show 0 ≤ a^3*|Rwv| by positivity)
    linarith only [h₁,h₂,h₃,h₄,
      mul_le_mul_of_nonneg_right hR (show 0 ≤ B*(a*r + p*u)*D by positivity),
      mul_le_mul_of_nonneg_right hRw (show 0 ≤ B*p*D by positivity),
      mul_le_mul_of_nonneg_right hRv (show 0 ≤ B*u*D by positivity),
      mul_le_mul_of_nonneg_right hRwv (show 0 ≤ B*D by positivity),
      show 0 ≤ A*B*a*r*D by positivity, show 0 ≤ A*B*a*s*D by positivity,
      show 0 ≤ A*B*p*u*D by positivity, show 0 ≤ A*B*q*u*D by positivity]

end QG.Scalar.Dynamics.Einstein
