import QG.Scalar.Laboratory.Newton.Probes.NewtonHitFitted
import QG.Scalar.Laboratory.Newton.Probes.NewtonHitTerminal
import QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
import QG.Scalar.Geometry.Spacetime.Restart
import QG.Scalar.Geometry.Normalization.WeakSlope

/-! The fitted exit position estimate on the terminal energy neighbourhood. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Laboratory

open ScalarModel ScalarModel.BH Boson Fields Recognition
open QG.Scalar.Geometry (lower_X)
open QG.Scalar.Geometry.Dirichlet (x_sub)
open private toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private amplitude_congr xWeight_congr xNorm_congr from QG.Scalar.Geometry.Spacetime.Restart

set_option autoImplicit false
set_option synthInstance.maxSize 4096

/-- The fitted position estimate applies to the terminal reverse colour
pair on an order-six neighbourhood chosen before the higher norm budget. -/
theorem NewtonHitFitted.exit {c : Constants} {s : Schedule} {visible first : ℕ}
    {stage : ℕ → ℕ} {K : Bool → ℕ → ℕ → Op completedHilbert} {near : ℕ → Op completedHilbert}
    {D : Bool → NewtonLocalGroup c} {A : Shear c}
    (h : NewtonHitFitted s visible first stage K near D A)
    {target : Amp} (ht : SmoothEnergy target) (hp : 0 < normAmp target) :
    ∃ η > (0:ℝ), ∀ {Q V b : ℝ}, 0 ≤ Q → 0 ≤ V → 0 < b →
      ∀ᶠ L : ℝ in atTop, ∀ (hL : 0 < L) {Y : Amp}, X 67 Y → Amplitude (toAmp c Y) →
        xNorm 6 (Y - target) ≤ η → xNorm 67 Y ≤ Q → normAmp (toAmp c Y) ≤ Q →
        let y := responseLargeKickCenterLabel A hL (toAmp c Y)
        ∀ {H p B R x}, NewtonColourPair c s visible stage K H near true b L p B R x y →
          normAmp (toEnergy c x)^2 ≤ V →
          let E := completedSectors.jointEnergy c.hbar 1
          ∀ v, E.P (Iic (L^(1/8:ℝ))) v = v → ‖v‖ ≤ 1 →
            E.graphBound 16 v (L^(1/4:ℝ)) →
            NewtonRayPosition c s visible first stage K near D L y v := by
  obtain ⟨η, hη, fitted⟩ := h target (ht 2) hp
  refine ⟨η, hη, ?_⟩
  intro Q V b hQ hV hb
  obtain ⟨U, hU, R, hR, terminal⟩ := newton_hit_terminal A hQ hV
  filter_upwards [fitted hU hb hR, terminal] with L hFitted hTerminal
  intro hL Y hY hf hClose hSize hNorm y H p B R' x hPair hx E v hCut hv hGraph
  have hY₂ : X 2 Y := (lower_X (by decide : 2 ≤ 67) hY).1
  have he := toEnergy_toAmp c Y
  have hf₂ : X 2 (toEnergy c (toAmp c Y)) := (amplitude_congr (xWeight_congr he)).mpr hY₂
  have hDiff : toEnergy c (toAmp c Y) - target =ᵐ[volume] Y - target :=
    he.mono fun k hk => by simp only [Pi.sub_apply, hk]
  have hClose₂ : xNorm 2 (toEnergy c (toAmp c Y) - target) ≤ η :=
    (xNorm_congr hDiff).trans_le
      ((lower_X (by decide : 2 ≤ 6) (x_sub (lower_X (by decide : 6 ≤ 67) hY).1 (ht 6))).2.trans
        hClose)
  obtain ⟨hy, hyW, hyE, hy65, hMean, hFloor, hUpper⟩ :=
    hTerminal hL hY hf hSize hNorm hPair hx
  exact hFitted hL hf hf₂ hClose₂ hy hyW hyE hy65 hMean hFloor hUpper v hCut hv hGraph

end QG.Scalar.Laboratory
