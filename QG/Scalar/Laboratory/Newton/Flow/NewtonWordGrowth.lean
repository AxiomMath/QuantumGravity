import QG.Scalar.Laboratory.Newton.Flow.NewtonWordCancellation
import QG.Scalar.Laboratory.Newton.Flow.NewtonWordEnergy
import QG.Scalar.Laboratory.Newton.Flow.NewtonWordEstimate
import QG.Scalar.Laboratory.Newton.Flow.NewtonTameRemainder
import QG.Scalar.Laboratory.Newton.Flow.NewtonStrongSpeed
import QG.Scalar.Geometry.Flow.ReadingJetWords
import QG.Scalar.Geometry.Flow.WordDynamics

/-! The word energy derivative on a solved trajectory with a lower-order bound. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Scattering Geometry.Dirichlet
open QG.Scalar.Geometry (lower_X xNorm_nonneg)
open private weakNorm weakNorm_nonneg weakNorm_physical
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- On the interaction ball and with the previous energy order bounded,
the absolute derivative of each word energy through order `m` is
controlled by the square of the order-`m` norm. -/
theorem newton_word_growth {m : ℕ} (hm : 6 ≤ m) {D R : ℝ} (hD : 0 ≤ D) (hR : 0 ≤ R) :
    ∃ C > (0 : ℝ), ∀ {f : E → ℝ} {r : ℝ}, NewtonInteraction f r D m →
      ∀ {ρ T : ℝ} {y : ℝ → Amp} {z : Amp} {grad : Amp → Amp}, solves ρ grad z y T →
      ∀ {t}, t ∈ Set.Icc (-T) T → ‖newtonPoint (y t)‖ ≤ r → xNorm (m - 1) (y t) ≤ R →
      X 2 (grad (y t)) → newtonPoint (grad (y t)) =
        newtonPoint (y t) + newtonGradient f (newtonPoint (y t)) →
      ∀ {n : ℕ}, n ≤ m → ∀ a : Fin n → Axis,
        ∃ d, HasDerivAt (fun s => newtonWordEnergy f a (y s)) d t ∧
          |d| ≤ C * xNorm m (y t) ^ 2 := by
  obtain ⟨K, hK, hTame⟩ := newton_tame_remainder hm
  obtain ⟨S, hS, hSpeed⟩ := newton_strong_speed
  let KV := S * (1 + D) * R
  let KR := K * D * (max 1 R) ^ (m + 1) * R
  let C := 1 + D * KV + 6 * KR
  have hKV : 0 ≤ KV := by dsimp only [KV]; positivity
  have hKR : 0 ≤ KR := by dsimp only [KR]; positivity
  refine ⟨C, by dsimp only [C]; positivity, ?_⟩
  intro f r hF ρ T y z grad hSol t ht hBall hPrev hGradX hGrad n hn a
  have hy : SmoothEnergy (y t) := (hSol.2 t ht).2.1
  obtain ⟨h0, hM⟩ := hF.jets _ hBall
  have h1 := hM.lower (show 1 ≤ m by omega)
  have hMStrong : NewtonKernelJets m (trialStrongPoint (hy 2)) f D D D := by
    simpa only [newton_point_eq (hy 2)] using hM
  let g := grad (y t) - y t
  have hg₂ : X 2 g := x_sub hGradX (hy 2)
  have hgRep : trialStrongPoint hg₂ = newtonGradient f (trialStrongPoint (hy 2)) := by
    rw [← newton_point_eq hg₂]
    change newtonPoint (grad (y t) - y t) = _
    rw [newton_point_sub hGradX (hy 2), hGrad, add_sub_cancel_left, newton_point_eq (hy 2)]
  have hg : SmoothEnergy g :=
    newton_gradient_smooth_energy hF.pair hM.gradient.smooth hF.translate hy hg₂ hgRep
  have hGradEq : y t + g = grad (y t) := by dsimp only [g]; abel
  let w := spatialWord a (y t)
  let u := spatialWord a g
  have hw : SmoothEnergy w := smooth_spatialWord hy a
  have hu : SmoothEnergy u := smooth_spatialWord hg a
  obtain ⟨l, hl, hlRep⟩ :=
    newton_linearization_smooth_rep hF.pair hM.gradient.smooth hF.translate hy hw
  have hlPoint : newtonPoint l =
      fderiv ℝ (newtonGradient f) (newtonPoint (y t)) (newtonPoint w) := by
    rw [newton_point_eq (hl 2), newton_point_eq (hy 2), newton_point_eq (hw 2)]
    exact hlRep
  have hWordGrad : spatialWord a (grad (y t)) = w + u := by
    rw [← hGradEq, spatialWord_add]
  have hxDeriv : HasDerivAt (fun s => newtonPoint (y s))
      (newtonPoint (vectorField (y t + g))) t := by
    apply newton_point_derivative
    rw [hGradEq]
    exact solves_coordinates_hasDerivAt hSol 2 t ht
  have hwDeriv : HasDerivAt (fun s => newtonPoint (spatialWord a (y s)))
      (newtonPoint (vectorField (w + u))) t := by
    apply newton_point_derivative
    rw [← hWordGrad, ← spatialWord_vectorField]
    exact solves_spatialWord_hasDerivAt hSol ht a 2
  have hCancel := newton_word_cancellation hw hu hl
  rw [hlPoint] at hCancel
  obtain ⟨d, hd, hBound⟩ := newton_word_derivative hxDeriv hwDeriv hF.pair h0 h1 hCancel
  refine ⟨d, hd, ?_⟩
  have hLower := xNorm_nonneg (m - 1) (y t)
  have hHigh := xNorm_nonneg m (y t)
  have hV : ‖newtonPoint (vectorField (y t + g))‖ ≤ KV :=
    (hSpeed hF.pair hF.translate hy (hMStrong.lower (by omega)) hg₂ hgRep).2.trans
      (mul_le_mul_of_nonneg_left
        ((lower_X (by omega : 3 ≤ m - 1) (hy (m - 1))).2.trans hPrev) (by positivity))
  have hW : weakNorm (newtonPoint w) ≤ xNorm m (y t) := by
    rw [newton_point_eq (hw 2), weakNorm_physical]
    exact spatialWord_norm_le hy hn a
  have hRem : weakNorm (newtonPoint (vectorField (u - l))) ≤ KR * xNorm m (y t) := by
    have hDiff : SmoothEnergy (u - l) := fun k => x_sub (hu k) (hl k)
    rw [newton_point_eq ((newton_vector_smooth hDiff) 2), weakNorm_physical]
    refine (hTame hF.pair hF.translate hy hMStrong hg hl hgRep hn a hlRep).trans ?_
    have hPow := pow_le_pow_left₀ (le_trans zero_le_one (le_max_left 1 _))
      (max_le_max le_rfl hPrev) (m + 1)
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul (mul_le_mul_of_nonneg_left hPow (mul_nonneg hK.le hD))
        hPrev hLower (by positivity)) hHigh
  calc
    |d| ≤ _ := hBound
    _ ≤ D * KV * xNorm m (y t) ^ 2 + 6 * xNorm m (y t) * (KR * xNorm m (y t)) :=
      add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left hV hD) (pow_le_pow_left₀ (weakNorm_nonneg _) hW 2)
          (sq_nonneg _) (mul_nonneg hD hKV))
        (mul_le_mul (mul_le_mul_of_nonneg_left hW (by norm_num)) hRem
          (weakNorm_nonneg _) (by positivity))
    _ = (D * KV + 6 * KR) * xNorm m (y t) ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp only [C]; linarith) (sq_nonneg _)

end QG.Scalar.Laboratory
