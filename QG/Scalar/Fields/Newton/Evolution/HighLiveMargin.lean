import QG.Scalar.Fields.Newton.Evolution.HighLiveShell
import QG.Scalar.Fields.Newton.Evolution.HighPlanckMargin
import QG.Scalar.Fields.Newton.Evolution.HighPlanckSum
import QG.Scalar.Geometry.Flow.EinsteinFlow

/-! A quantitative signed cone margin on the live dyads. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Dynamics.Radiation
open Canonical.CellRegion (scale)
open Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Laboratory (newtonSignedValue)
open private X_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

/-- On the moving near list, the Planck margin and the free defect
pay twice the radial threshold after compression to the live list. -/
theorem high_live_margin {c : Constants} {A : CollisionData}
    (S : RadialRegistration.Selection c A) {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ}
    (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (hW : TrialOnsets S.design.windows) (ha : S.blocks.a ≤ 1)
    (hb : Tendsto bits atTop atTop) (hslow : ∀ᶠ j in atTop, bits j ≤ j)
    {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∀ᶠ L : ℝ in atTop, ∀ {y : Amp},
      let f := toAmp c y
      let e := xNorm 0 y^2
      let d := L*e
      SmoothEnergy y → Amplitude f →
        (∀ p, Amplitude (weightAmp (labelWeight p) f)) →
        xNorm 2 y ≤ Real.sqrt (c.mass*S.blocks.a)/4 →
        e ≤ 2 → c₀*(broadShareStage S.design.windows L)^(-6:ℝ) ≤ e →
        L^(99/100:ℝ)/4 ≤ d → L^(94/100:ℝ) ≤ d - ‖L • flux y‖ →
        ∀ {d₀ : ℝ} {B : Finset ℕ}, 0 < d₀ → d ∈ Icc (31/32*d₀) (33/32*d₀) →
          HighLive (c.mass*S.blocks.a) d₀ B →
          (e/2 < ‖flux y‖ → ∀ i, HighNearScale S.design.windows L i →
            d/4 ≤ c.mass*S.blocks.a*scale i → c.mass*S.blocks.a*scale i ≤ 4*d →
            newtonGramValue S.design S.fit.region f L i ≠ 0 →
            let z := trialOrderedShellAmplitude (scale i/L) (toEnergy c f)
            (-((normAmp z ^ 2)^2 * trialOrderedPhysicalDefect z)) ≤
              (newtonDyadWick S.design S.blocks.a (fun j => bits j) ℓ f L i 1).1) →
          ‖L • flux y‖ + 2*L^(9/10:ℝ) ≤
            d + L * (∑ i ∈ B, newtonSignedValue S.design trial.stages f L i) := by
  have hMass := mul_pos (planck_pos c) S.blocks.a_pos
  have hPlanck := high_planck_sum S.design trial.stages trial.controls trial.positive ha
    trial.margin hb hslow trial.width completedSectors rfl
  filter_upwards [eventually_gt_atTop (0 : ℝ), hPlanck,
    high_near_scale hW hMass hc₀ 0 0,
    high_planck_margin hW (by norm_num : 0 < (2/100 : ℝ)),
    (tendsto_rpow_atTop (by norm_num : 0 < (2/100 : ℝ))).eventually_ge_atTop 2]
    with L hL hPlanck hNear hFloor hGain
  intro y f e d hy hf hfW hSmall he hShare hClock hDefect d₀ B hd₀ hd hLive hEdge
  have hyAE : toEnergy c f =ᵐ[volume] y := toEnergy_toAmp c y
  have hEnergy : normAmp (toEnergy c f)^2 = e := by
    rw [← xNorm_zero_eq_normAmp, Geometry.xNorm_eq_of_ae 0 hyAE]
  have hFlux : flux (toEnergy c f) = flux y := by
    unfold flux
    apply integral_congr_ae
    filter_upwards [hyAE] with k hk
    unfold ScalarModel.sq
    rw [hk]
  have hEnergySmall : xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*S.blocks.a)/4 :=
    (Geometry.xNorm_eq_of_ae 2 hyAE).trans_le hSmall
  have hdPos : 0 < d := (div_pos (Real.rpow_pos_of_pos hL _) (by norm_num)).trans_le hClock
  obtain ⟨I, _, hI, _⟩ := newton_far_shell trial.bounds hdPos
  have hNearI (i : ℕ) (hi : i ∈ I) : HighNearScale S.design.windows L i := by
    obtain ⟨hiLow, hiHigh⟩ := (hI i).mp hi
    exact (hNear e he hShare hClock i hiLow hiHigh).2.2
  have hCone := hPlanck (f := f) hf hfW (X_ae (hy 2) hyAE.symm) hEnergySmall
    (by rw [hEnergy]; exact hClock) I (by rw [hEnergy]; exact hI)
    (fun hHigh i hi hGram => by
      rw [hEnergy, hFlux] at hHigh
      exact hEdge hHigh i (hNearI i hi) ((hI i).mp hi).1 ((hI i).mp hi).2 hGram)
  have hSum : (∑ i ∈ B, newtonSignedValue S.design trial.stages f L i) =
      ∑ i ∈ I, newtonSignedValue S.design trial.stages f L i :=
    high_live_value S trial hL.le (y := y) hLive hd₀ hd hI
  let margin := trialOrderedMarginFloor I
    (fun i => trialOrderedStageGamma (S.design.windows.stage (scale i))) / 2
  let signed := ∑ i ∈ B, newtonSignedValue S.design trial.stages f L i
  have hConeLive : margin * (e - ‖flux y‖) ≤ e + signed - ‖flux y‖ := by
    dsimp only [signed]
    rw [hSum]
    simpa only [hEnergy, hFlux, margin] using hCone
  have hFluxScale : ‖L • flux y‖ = L * ‖flux y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL]
  have hGap : L^(94/100:ℝ) ≤ L*(e - ‖flux y‖) := by
    simpa only [mul_sub, ← hFluxScale, d] using hDefect
  have hGap₀ := (Real.rpow_nonneg hL.le (94/100 : ℝ)).trans hGap
  have hPaid : L^(92/100:ℝ) ≤ L * (e + signed - ‖flux y‖) := calc
    _ = L^(-(2/100:ℝ)) * L^(94/100:ℝ) := by rw [← Real.rpow_add hL]; norm_num
    _ ≤ L^(-(2/100:ℝ)) * (L * (e - ‖flux y‖)) :=
      mul_le_mul_of_nonneg_left hGap (Real.rpow_nonneg hL.le _)
    _ ≤ margin * (L * (e - ‖flux y‖)) :=
      mul_le_mul_of_nonneg_right (hFloor I hNearI) hGap₀
    _ = L * (margin * (e - ‖flux y‖)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hConeLive hL.le
  have hThreshold : 2 * L^(9/10:ℝ) ≤ L^(92/100:ℝ) := calc
    _ ≤ L^(2/100:ℝ) * L^(9/10:ℝ) :=
      mul_le_mul_of_nonneg_right hGain (Real.rpow_nonneg hL.le _)
    _ = _ := by rw [← Real.rpow_add hL]; norm_num
  rw [hFluxScale]
  change L * ‖flux y‖ + 2 * L^(9/10:ℝ) ≤ L*e + L*signed
  rw [mul_sub, mul_add] at hPaid
  linarith only [hThreshold, hPaid]

end QG.Scalar.Fields
