import QG.Scalar.Fields.Newton.Evolution.HighLiveMargin
import QG.Scalar.Fields.Newton.Angular.HighEdgeMass
import QG.Scalar.Fields.Newton.Evolution.HighLiveCurve

/-! Separation of the selected temporal centre from the spatial norm. -/

noncomputable section

open Filter Set
open MeasureTheory
open scoped Topology

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering Canonical.CellRegion
open Geometry.Dirichlet (xNorm_zero_eq_normAmp)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open QG.Scalar.Laboratory (newtonSignedValue)
open private X_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private high_live_energy_tendsto from QG.Scalar.Fields.Newton.Evolution.HighLiveCurve
open private amplitude_congr from QG.Scalar.Fields.Returns.Laws.ScalarParity

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    (hW : TrialOnsets S.design.windows) (ha : S.blocks.a ≤ 1)
    (hslow : ∀ᶠ j in atTop, bits j ≤ j)

include hW ha hslow

/-- A fixed relative gap pays the Taylor cap at every active first edge
and leaves a uniform margin for the spectral maximum along the path. -/
theorem high_separated_margin {c₀ : ℝ} (hc₀ : 0 < c₀) :
    ∀ᶠ L : ℝ in atTop, ∀ {y : Amp},
      let f := toAmp c y
      let e := xNorm 0 y^2
      let d := L*e
      SmoothEnergy y → Amplitude f →
        (∀ p, Amplitude (weightAmp (labelWeight p) f)) →
        xNorm 2 y ≤ Real.sqrt (c.mass*S.blocks.a)/4 →
        e ≤ 2 → c₀*(broadShareStage S.design.windows L)^(-6:ℝ) ≤ e →
        L^(99/100:ℝ)/4 ≤ d → e/100000 ≤ e - ‖flux y‖ →
        ∀ {d₀ : ℝ} {B : Finset ℕ}, 0 < d₀ → d ∈ Icc (31/32*d₀) (33/32*d₀) →
          HighLive (c.mass*S.blocks.a) d₀ B →
          ‖L • flux y‖ + 2*L^(9/10:ℝ) ≤
            d + L * (∑ i ∈ B, newtonSignedValue S.design trial.stages f L i) := by
  have hBits : Tendsto bits atTop atTop := by
    refine tendsto_atTop.mpr fun k => ?_
    filter_upwards [trial.unbounded.eventually_ge_atTop (k:ℝ)] with j hj
    exact_mod_cast hj
  obtain ⟨N,hN⟩ := eventually_atTop.mp (trial.width.eventually_ge_atTop 1)
  filter_upwards [high_live_margin S trial hW ha hBits hslow hc₀, eventually_gt_atTop (0:ℝ),
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 5/100)).eventually_ge_atTop 400000,
    (broad_share_stage_top S.design.windows).eventually_ge_atTop (N:ℝ)]
    with L hPay hL hGrow hStage
  intro y f e d hy hf hWgt hSmall he hShare hClock hDefect d₀ B hd₀ hd hLive
  have hGap : L^(94/100:ℝ) ≤ d - ‖L • flux y‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hL]
    have hGain : 400000*L^(94/100:ℝ) ≤ L^(99/100:ℝ) := by
      refine (mul_le_mul_of_nonneg_right hGrow (Real.rpow_nonneg hL.le _)).trans_eq ?_
      rw [← Real.rpow_add hL]
      norm_num
    dsimp only [d] at hClock ⊢
    linarith only [hGain,hClock,mul_le_mul_of_nonneg_left hDefect hL.le]
  refine hPay (y := y) hy hf hWgt hSmall he hShare hClock hGap hd₀ hd hLive ?_
  intro _ i hNear _ _ hGram
  have hWidth := hN (S.design.windows.stage (scale i)) (by exact_mod_cast hStage.trans hNear.stageLower)
  have hEq : toEnergy c f =ᵐ[volume] y := toEnergy_toAmp c y
  have hE : normAmp (toEnergy c f)^2 = e := by
    rw [← xNorm_zero_eq_normAmp, Geometry.xNorm_eq_of_ae 0 hEq]
  have hFlux : flux (toEnergy c f) = flux y := by
    unfold flux
    apply integral_congr_ae
    filter_upwards [hEq] with k hk
    unfold ScalarModel.sq
    rw [hk]
  refine high_edge_lower S trial hL i hGram hf (X_ae (hy 2) hEq.symm)
    ((Geometry.xNorm_eq_of_ae 2 hEq).trans_le hSmall) ?_ hWidth
  rwa [trialOrderedPhysicalDefect,hE,hFlux]

variable {L b : ℕ → ℝ} {x : ℕ → Amp} {B : ℕ → Finset ℕ}
    (hL : Tendsto L atTop atTop) (hb : Tendsto b atTop (𝓝 0)) (hx : BroadEntry c L b x)
    (hFloor : ∀ᶠ n in atTop, let e := xNorm 0 (toEnergy c (x n))^2
      (broadShareStage S.design.windows (L n))^(-6:ℝ) < e ∧ L n^(99/100:ℝ) ≤ L n*e)
    (hLive : ∀ᶠ n in atTop, HighLive (c.mass*S.blocks.a)
      (L n*xNorm 0 (toEnergy c (x n))^2) (B n))
    (hDefect : ∀ᶠ n in atTop, let y := toEnergy c (x n)
      xNorm 0 y^2/100000 ≤ xNorm 0 y^2 - ‖flux y‖)

include hL hb hx hFloor hLive hDefect

/-- The two incident floors and the actual entry supply all smallness
and domain conditions in the separated range. -/
theorem high_incident_margin :
    ∀ᶠ n in atTop, let y := toEnergy c (x n)
      ‖L n • flux y‖ + 2*(L n)^(9/10:ℝ) ≤ L n*xNorm 0 y^2 +
        L n * (∑ i ∈ B n, newtonSignedValue S.design trial.stages (toAmp c y) (L n) i) := by
  have hRadius : 0 < Real.sqrt (c.mass*S.blocks.a)/4 :=
    div_pos (Real.sqrt_pos.mpr trial.bounds.scale_pos) (by norm_num)
  filter_upwards [hL.eventually (high_separated_margin S trial hW ha hslow zero_lt_one),
    hFloor,hLive,hDefect,hL.eventually_gt_atTop 0,(hx.labels hL hb S.design.windows).1.smooth,
    (high_live_energy_tendsto c hx.input hb 2).eventually_le_const hRadius,
    (high_live_energy_tendsto c hx.input hb 0).eventually_le_const zero_lt_one]
    with n hPay hf hList hDef hl hs hSmall he
  intro y
  let d := L n*xNorm 0 y^2
  have hd : 0 < d := (Real.rpow_pos_of_pos hl _).trans_le hf.2
  have hSize := (pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2).trans (by norm_num : (1:ℝ)^2 ≤ 2)
  refine hPay (y := y) hs.1 hs.2 ?_ hSmall hSize (by rw [one_mul]; exact hf.1.le)
    ((div_le_self (Real.rpow_nonneg hl.le _) (by norm_num : (1:ℝ) ≤ 4)).trans hf.2)
    hDef hd ⟨by linarith,by linarith⟩ hList
  intro p
  apply (amplitude_congr _).mpr (hx.input.weighted n p)
  exact (toAmp_toEnergy c (x n)).mono fun k hk => by simp only [weightAmp,y,hk]

end QG.Scalar.Fields
