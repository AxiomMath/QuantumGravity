import QG.Scalar.Dynamics.Einstein.Calibration.OrbitCalibrationPlaneSlots

/-! Cancellation by the anchor and third masses. H and U refer to
the centre, V and T to the test, and h and t to the varied input. -/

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

/-- In the two-open-anchor term both masses must be retained for
the final Cauchy–Schwarz sum. All other terms have a paired test
or an anchor at the centre. -/
theorem orbit_plane_payment {K a H U V T h t W p q : ℝ}
    (hK : 0 ≤ K) (ha : 0 ≤ a) (hH : 0 ≤ H) (hU : 0 ≤ U) (hV : 0 ≤ V) (hT : 0 ≤ T)
    (hh : 0 ≤ h) (ht : 0 ≤ t) (hW : 0 ≤ W) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (hHa : H ≤ K*a) (hUa : U ≤ K*a) (hhW : h ≤ K*W) (htW : t ≤ K*W) :
    let G := p*H + V*H*U + H^2*T
    let D := H*q + p*W + H*(V+T)*W + V*h*U
    let M := 18*(1+K+K^2+K^3)
    p * (6*H^2*U) ≤ a^2 * (M*G) ∧
    6 * (2*V*H*U + H^2*T) ≤ M*G ∧
    (a*q + p*W) * (6*H^2*U) ≤ a^3 * (M*D) ∧
    p * (6*(2*h*H*U + H^2*t)) ≤ a^2 * (M*D) ∧
    W * (6*(2*V*H*U + H^2*T)) ≤ a * (M*D) ∧
    6 * (V*h*U + H*h*T + V*H*t) ≤ M*D := by
  intro G D M
  have hM : 0 ≤ M := by dsimp only [M]; positivity
  have h₀ : 12 ≤ M := by dsimp only [M]; linarith [sq_nonneg K,pow_nonneg hK 3]
  have h₁ : 12*K ≤ M := by dsimp only [M]; linarith [sq_nonneg K,pow_nonneg hK 3]
  have h₂ : 6*K^2 ≤ M := by dsimp only [M]; linarith [sq_nonneg K,pow_nonneg hK 3]
  have h₃ : 18*K^3 ≤ M := by dsimp only [M]; linarith [sq_nonneg K]
  have hHU := mul_le_mul hHa hUa hU (by positivity)
  have hSq := pow_le_pow_left₀ hH hHa 2
  have hG : p*H ≤ G := by dsimp only [G]; exact (le_add_of_nonneg_right
    (by positivity : 0 ≤ V*H*U)).trans (le_add_of_nonneg_right (by positivity))
  have hD : H*q+p*W ≤ D := by dsimp only [D]; exact (le_add_of_nonneg_right
    (by positivity : 0 ≤ H*(V+T)*W)).trans (le_add_of_nonneg_right (by positivity))
  have hD' : H*(V+T)*W + V*h*U ≤ D :=
    add_le_add (le_add_of_nonneg_left (by positivity)) le_rfl
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · calc
      _ ≤ 6*(p*H)*((K*a)*(K*a)) := by
        linarith only [mul_le_mul_of_nonneg_left hHU (show 0 ≤ p*H by positivity)]
      _ = a^2 * (6*K^2*(p*H)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h₂ hG (by positivity) hM) (sq_nonneg _)
  · refine le_trans ?_ (mul_le_mul_of_nonneg_right h₀
      (show 0 ≤ G by dsimp only [G]; positivity))
    dsimp only [G]
    linarith only [show 0 ≤ H^2*T by positivity, show 0 ≤ p*H by positivity]
  · have hHU' := mul_le_mul hSq hUa hU (by positivity)
    calc
      _ ≤ 6*(a*q*H)*((K*a)*(K*a)) + 6*(p*W)*((K*a)^2*(K*a)) := by
        linarith only [mul_le_mul_of_nonneg_left hHU (show 0 ≤ a*q*H by positivity),
          mul_le_mul_of_nonneg_left hHU' (show 0 ≤ p*W by positivity)]
      _ = a^3 * (6*K^2*(H*q) + 6*K^3*(p*W)) := by ring
      _ ≤ a^3 * (M*(H*q) + M*(p*W)) := by
        have h₃' : 6*K^3 ≤ M := by linarith only [h₃,pow_nonneg hK 3]
        gcongr
      _ ≤ _ := by rw [← mul_add]; gcongr
  · calc
      _ ≤ p * (6*(2*(K*W)*(K*a)*(K*a) + (K*a)^2*(K*W))) := by gcongr
      _ = a^2 * (18*K^3*(p*W)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h₃
        ((le_add_of_nonneg_left (by positivity)).trans hD) (by positivity) hM) (sq_nonneg _)
  · calc
      _ ≤ W * (6*(2*V*H*(K*a) + H*(K*a)*T)) := by
        rw [sq H]
        gcongr
      _ ≤ a * (12*K*(H*(V+T)*W)) := by linarith only [show 0 ≤ a*K*H*T*W by positivity]
      _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul h₁
        ((le_add_of_nonneg_right (by positivity)).trans hD') (by positivity) hM) ha
  · calc
      _ ≤ 6 * (V*h*U + H*(K*W)*T + V*H*(K*W)) := by gcongr
      _ = 6*K * (H*(V+T)*W) + 6 * (V*h*U) := by ring
      _ ≤ M * (H*(V+T)*W) + M * (V*h*U) := by
        have h₁' : 6*K ≤ M := by linarith only [h₁,hK]
        have h₀' : 6 ≤ M := by linarith only [h₀]
        gcongr
      _ ≤ _ := by rw [← mul_add]; gcongr

end QG.Scalar.Dynamics.Einstein
