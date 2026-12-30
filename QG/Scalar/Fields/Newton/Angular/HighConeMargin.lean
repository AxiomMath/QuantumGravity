import QG.Scalar.Fields.Newton.Angular.HighConeWidth
import QG.Scalar.Fields.Newton.Evolution.HighLiveMargin
import QG.Scalar.Fields.Newton.Angular.HighEdgeMass

/-! The first active edge and the signed maximum for the same registered
widths. The choice of width precedes the choice of block size. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering QG.Scalar.Dynamics.Radiation Canonical.BH.RegularFlow
open Canonical.CellRegion (scale)
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Laboratory (newtonSignedValue)
open private X_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

/-- A single preselection cap and a single width floor give the full
angular margin above the low-defect range. Only the stationary cone
on arbitrarily translated band-limited fields is used. -/
theorem high_cone_margin (c : Constants) :
    ∀ {A : CollisionData} (S : RadialRegistration.Selection c A)
        {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀),
      TrialOnsets S.design.windows → S.blocks.a ≤ highConeCap c →
      (∀ᶠ j in atTop, bits j ≤ j) → (∀ᶠ j in atTop, highConeFloor c j ≤ ℓ j) →
      ∀ {c₀ : ℝ}, 0 < c₀ → ∀ᶠ L : ℝ in atTop, ∀ {y : Amp},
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
            ‖L • flux y‖ + 2*L^(9/10:ℝ) ≤
              d + L * (∑ i ∈ B, newtonSignedValue S.design trial.stages f L i) := by
  have hCentre := (high_cone_width c).choose_spec.2.choose_spec.2
  intro A S bits ℓ C₀ trial hW ha hSlow hWide c₀ hc₀
  have hSize := high_cone_size ha
  have hBits : Tendsto bits atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [trial.unbounded.eventually_ge_atTop (k:ℝ)] with j hj
    exact_mod_cast hj
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((eventually_ge_atTop trial.stages.first).and
    ((trial.width.eventually_ge_atTop 1).and (hWide.and (hCentre S.blocks.a S.blocks.a_pos))))
  filter_upwards [high_live_margin S trial hW (ha.trans (high_cone_cap c).2) hBits hSlow hc₀,
    eventually_gt_atTop (0:ℝ),(broad_share_stage_top S.design.windows).eventually_ge_atTop (N:ℝ)]
    with L hPay hL hStage
  intro y f e d hy hf hWgt hSmall he hShare hClock hDefect d₀ B hd₀ hd hLive
  refine hPay (y := y) hy hf hWgt hSmall he hShare hClock hDefect hd₀ hd hLive ?_
  intro _ i hNear _ _ hGram
  let j := S.design.windows.stage (scale i)
  obtain ⟨hj,hℓ,hWide',hMass⟩ := hN j (by exact_mod_cast hStage.trans hNear.stageLower)
  have hEq : toEnergy c f =ᵐ[volume] y := toEnergy_toAmp c y
  obtain ⟨hz,hzSize,_,hValue⟩ := high_edge_mass S trial hL i hGram hf (X_ae (hy 2) hEq.symm)
    ((xNorm_eq_of_ae 2 hEq).trans_le hSmall) hj hℓ
  rw [hValue]
  exact hMass (trial.stages.start.trans hj) (ℓ j) hℓ (max_le_iff.mp hWide' |>.1) hz (hzSize.trans hSize)

end QG.Scalar.Fields
