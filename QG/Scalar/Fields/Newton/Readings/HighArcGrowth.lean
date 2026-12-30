import QG.Scalar.Fields.Newton.Angular.HighRowAddition
import QG.Scalar.Fields.Newton.Readings.HighRowVelocity
import QG.Scalar.Fields.Newton.Readings.HighSignedGrowth
import QG.Scalar.Fields.Newton.Angular.HighSobolevGrowth

/-! A signed interval on which the band solution stays in the unclipped region. -/

noncomputable section

open Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Scalar.Laboratory Geometry.Dirichlet
open QG.Scalar.Geometry (lower_X xNorm_nonneg)
open private weakNorm_nonneg from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinWeakShear

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1600000

private abbrev E := ↥freeSpace

/-- Uniform pointwise word estimates keep the finite-band solution within
the unclipped ball on the full signed interval. The data and interval enter
the smallness threshold only through `(1 + τ) * d`. -/
theorem high_arc_growth {m : ℕ} (hm : 6 ≤ m) {D r : ℝ} (hD : 0 < D) (hr : 0 < r) :
    ∃ C ≥ (1 : ℝ), ∃ δ > (0 : ℝ), ∀ {f : E → ℝ},
      NewtonKernelPair f → ContDiff ℝ ∞ (newtonGradient f) →
      (∀ y, SmoothEnergy y → xNorm m y ≤ r →
        ∃ R, 1 ≤ R ∧ xNorm 0 y * R ^ m = xNorm m y ∧
          HighRowEstimate m y R D (newtonGradient f)) →
      ∀ {τ d : ℝ}, 0 ≤ τ → 0 < d → (1 + τ) * d ≤ δ →
      ∀ {z : Amp} {y : ℝ → Amp} {grad : Amp → Amp}, xNorm m z ≤ d →
      y 0 = z →
      (∀ t, SmoothEnergy (y t)) →
      (∀ j, ContinuousOn (fun s => xNorm j (y s)) (Icc (-τ) τ)) →
      (∀ t, SmoothEnergy (grad (y t)) ∧
        newtonPoint (grad (y t)) = newtonPoint (y t) + newtonGradient f (newtonPoint (y t))) →
      (∀ T, 0 ≤ T → T ≤ τ →
        (∀ s, |s| ≤ T → xNorm 2 (y s) ≤ r) → solves (r + 1) grad z y T) →
      solves (r + 1) grad z y τ ∧
        ∀ s, |s| ≤ τ → xNorm m (y s) ≤ C * d ∧ xNorm m (y s) ≤ r ∧
          6 * D * xNorm m (y s) ≤ 1/4 := by
  obtain ⟨A, hA, hCoercive⟩ := high_sobolev_coercive m
  have hD₆ : 0 < 6 * D := by positivity
  obtain ⟨K, hK, hGrowth⟩ := high_sobolev_growth m hD₆
  obtain ⟨δTime, hδTime, hSigned⟩ := high_signed_growth hA hK
  let C := 2 * A
  have hC : 1 ≤ C := by dsimp only [C]; linarith only [hA]
  have hC₀ : 0 < C := zero_lt_one.trans_le hC
  let δ := min δTime (min (r / C) ((1/4) / ((6 * D) * C)))
  refine ⟨C, hC, δ, lt_min hδTime (lt_min (div_pos hr hC₀)
    (div_pos (by norm_num) (mul_pos hD₆ hC₀))), ?_⟩
  intro f hp hSmooth hRows τ d hτ hd hδ z y grad hz hy₀ hy hyContinuous hGrad hBand
  have hData : d ≤ δ :=
    (le_mul_of_one_le_left hd.le (by linarith only [hτ])).trans hδ
  have hTime : τ * d ≤ δTime :=
    ((mul_le_mul_of_nonneg_right (by linarith : τ ≤ 1 + τ) hd.le).trans hδ).trans
      (min_le_left _ _)
  have hCapR : C * d ≤ r :=
    (le_div_iff₀' hC₀).mp (hData.trans (le_trans (min_le_right _ _) (min_le_left _ _)))
  have hCapD : 6 * D * (C * d) ≤ 1/4 := by
    rw [← mul_assoc]
    exact (le_div_iff₀' (mul_pos hD₆ hC₀)).mp
      (hData.trans (le_trans (min_le_right _ _) (min_le_right _ _)))
  let p (s : ℝ) := xNorm m (y s)
  let energy (s : ℝ) := newtonSobolevEnergy f m (y s)
  have hStart : p 0 ≤ d := by simpa only [p, hy₀] using hz
  have hSolve (T : ℝ) (hT : 0 ≤ T) (hTτ : T ≤ τ)
      (hClosed : ∀ s, |s| ≤ T → p s ≤ C * d) : solves (r + 1) grad z y T := by
    apply hBand T hT hTτ
    intro s hs
    exact ((lower_X (by omega : 2 ≤ m) (hy s m)).2.trans (hClosed s hs)).trans hCapR
  have hStep (T : ℝ) (hT : 0 < T) (hTτ : T ≤ τ)
      (hClosed : ∀ s, |s| ≤ T → p s ≤ 2 * A * d) :
      ∀ s, |s| ≤ T → 0 ≤ p s ∧ p s ^ 2 ≤ A * energy s ∧ energy s ≤ A * p s ^ 2 ∧
        ∃ w, HasDerivAt energy w s ∧ |w| ≤ K * p s ^ 3 := by
    have hSol := hSolve T hT.le hTτ hClosed
    intro s hs
    have hSmallR : p s ≤ r := (hClosed s hs).trans hCapR
    have hSmallD : 6 * D * p s ≤ 1/4 :=
      (mul_le_mul_of_nonneg_left (hClosed s hs) hD₆.le).trans hCapD
    have hHalf : D * p s ≤ 1/2 := by nlinarith only [hSmallD]
    obtain ⟨R, hR, hScale, hRow⟩ := hRows (y s) (hy s) hSmallR
    have hNear (v : E) := (hRow.2.1 v).trans (mul_le_mul_of_nonneg_right hHalf (weakNorm_nonneg v))
    have hJet :=
      (hRow.velocity hm (hy s) (hGrad s).1 hD.le (hGrad s).2 (hHalf.trans (by norm_num)) hR hScale).2
    have hWords := (hRow.mono (by linarith only [hD] : D ≤ 6 * D)).1
    obtain ⟨hLower, hUpper⟩ := hCoercive (hy s) hp hSmooth hNear
    exact ⟨xNorm_nonneg _ _, hLower, hUpper,
      hGrowth hp hSmooth hSol (abs_le.mp hs) ((hGrad s).1 2) (hGrad s).2 hWords hNear hJet⟩
  have hArc (s : ℝ) (hs : |s| ≤ τ) : p s ≤ C * d :=
    (hSigned hτ hd hTime (hyContinuous m) hStart hStep s hs).le
  refine ⟨hSolve τ hτ le_rfl hArc, fun s hs => ⟨hArc s hs, (hArc s hs).trans hCapR, ?_⟩⟩
  exact (mul_le_mul_of_nonneg_left (hArc s hs) hD₆.le).trans hCapD

end QG.Scalar.Fields
