import QG.Scalar.Dynamics.Radiation.ThinShells.BroadThinEdge
import QG.Scalar.Dynamics.Radiation.ThinShells.SharpBroadThinGate
import QG.Scalar.Dynamics.Radiation.ThinShells.ClosingListBroadThinCopy
import QG.Scalar.Fields.Newton.Activation.NewtonOrderedCopy

/-! The derivative of one physical copy with the real quadratic readings fixed. -/

noncomputable section

open Filter MeasureTheory Set

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering
open Canonical.CellRegion
open private trialOrderedHeight trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialOrderedAbsSubtraction from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- One height factor suffices for all the scalar derivatives on the
actual saturation interval, including the fitted slack polynomial. -/
theorem broad_thin_ordered (c : Constants) {a b₀ C₀ : ℝ} (ha : 0 < a) (hC₀ : 0 < C₀) (B : ℝ) :
    ∃ D > (0:ℝ), ∀ {j : ℕ} {b ℓ : ℝ} {x : Realized c} {F : Profiles} {ε : ℝ}
      {hj : 3 ≤ j} {hb : 0 < b} {hbj : b ≤ (j:ℝ)^18} {hℓ : 0 < ℓ} {ps : List TrialRealTaylorTerm}
      (W : TrialOrderedGramStageData x F ha C₀ b₀ ε hj hb hbj hℓ ps), W.controls →
    ∀ {z : ℝ × ℝ × ℝ} {w : ℝ → ℝ × ℝ × ℝ} {P : ℝ},
      ‖z‖ ≤ 16*a → |(w 0).1| ≤ b₀*a^3 → BroadThinRaw B P w →
      BroadThinSlope (D * trialOrderedHeight b * P)
        (fun t => newtonOrderedCopyValue c a j b W.saturation W.slack z (w t)) := by
  obtain ⟨G,hG,hGate⟩ := broad_thin_gate c (b₀ := b₀) ha hC₀
  obtain ⟨K,hK,hStage⟩ := newton_stage_bounds a
  let R := max K (max 2 B)
  have hKR : K ≤ R := le_max_left _ _
  have hR : 2 ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hBR : B ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C,hC,hCopy⟩ := broad_thin_copy (hK.trans hKR)
  have hm : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  refine ⟨c.mass⁻¹ ^ 2 * C * G, by positivity, ?_⟩
  intro j b ℓ x F ε hj hb hbj hℓ ps W hW z w P hz ht hw
  obtain ⟨p,hp,hP⟩ := hw.mass
  obtain ⟨u,hu,huP⟩ := hw.unitSlope
  obtain ⟨v,hv,hvP⟩ := hw.reserveSlope
  obtain ⟨hm₀,hg₀,dm,dg,hdm,hdg,h₁,h₂⟩ := hGate W hW hz ht hp
  obtain ⟨hBias,hDamp,hGuard⟩ := hStage hj
  have hh : 1 ≤ trialOrderedHeight b := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  have hScale := one_le_mul_of_one_le_of_one_le hG hh
  have hPrice := mul_le_mul_of_nonneg_left hP (zero_le_one.trans hScale)
  have hPrev := le_mul_of_one_le_left ((abs_nonneg _).trans hP) hScale
  obtain ⟨d,hd,hBound⟩ := hCopy (hBias.trans hKR) (hDamp.trans hKR) (hGuard.trans hKR)
    (trialOrderedAbsSubtraction a z) hdm hdg hu hv (hm₀.trans hR) hg₀
    (hw.unit.trans hBR) (hw.reserve.trans hBR)
    (h₁.trans hPrice) (h₂.trans hPrice) (huP.trans hPrev) (hvP.trans hPrev)
  refine ⟨_,hd.const_mul (c.mass⁻¹ ^ 2),?_⟩
  rw [abs_mul,abs_of_nonneg (sq_nonneg _)]
  exact (mul_le_mul_of_nonneg_left hBound (sq_nonneg _)).trans_eq (by ring)

end QG.Scalar.Dynamics.Radiation
