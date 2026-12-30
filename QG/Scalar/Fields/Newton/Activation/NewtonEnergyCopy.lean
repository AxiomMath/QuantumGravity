import QG.Scalar.Fields.Newton.Activation.NewtonCopyColumn
import QG.Scalar.Fields.Newton.Activation.NewtonScaledGate
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedEnergy
import QG.Scalar.Fields.Newton.Activation.NewtonSaturationColumn
import QG.Scalar.Fields.Newton.Activation.NewtonSlackSlope
import QG.Scalar.Fields.Newton.Activation.NewtonStageBounds
import QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramSelection
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinRoundedWitness

/-! Physical energy output for the corrected slack in `sp:II:qu:slack`. -/

noncomputable section

open Set
open scoped Polynomial

namespace QG.Scalar.Fields

open ScalarModel Recognition Scattering Canonical.CellRegion
open private trialOrderedHeight trialOrderedBiasCorrection trialOrderedDamping trialOrderedGuard
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedWick
open private trialOrderedOneGram trialOrderedReserveGram
  from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedGramWord
open private trialOrderedAbsSubtraction from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialOrderedSoft

set_option autoImplicit false
set_option maxRecDepth 4096

/-- The three raw values in w are the Taylor mass, unit Gram and reserve
Gram. The gate sees a cubic Planck mass. This value has physical cubic
units until multiplication by the exterior conversion factor. -/
def newtonBiasedCopyValue (c : Constants) (a : ℝ) (j : ℕ) (b : ℝ) (p H : ℝ[X]) (z w : ℝ × ℝ × ℝ) : ℝ :=
  let m := (1 - 3 * Real.exp (-(j : ℝ))) * p.eval w.1
  let g := newtonGateValue a (trialOrderedHeight b) H z (c.mass⁻¹ ^ 3 * m)
  newtonCopyValue (trialOrderedBiasCorrection j) (trialOrderedDamping j)
    (trialOrderedGuard a j) m g (trialOrderedSubtractionSymbol a z) w.2.1 w.2.2

set_option maxHeartbeats 1600000 in
/-- The two constants are chosen before the stage, physical radius and
polynomials. One factor of the height pays for the slack gate. -/
theorem newton_energy_copy {c : Constants} (x : Realized c) {a b₀ C₀ : ℝ}
    (ha : 0 < a) (hb₀ : 0 < b₀) (hSize : b₀*a^3 ≤ 1)
    (hMargin : c.mass⁻¹ ^ 3 * (2*(b₀*a^3)) + (16*a)^2*(33*a) ≤ C₀) :
    ∃ C ≥ (1:ℝ), ∃ D ≥ (1:ℝ), ∀ (F : Profiles) (j : ℕ) (hj : 3 ≤ j)
      {b ℓ r q : ℝ} (hb : 0 < b) (hbj : b ≤ (j:ℝ)^18), 1 ≤ b →
      ∀ (hℓ : 0 < ℓ) (ps : List TrialRealTaylorTerm)
        (W : TrialOrderedGramStageData x F ha C₀ b₀ (c.mass/4800) hj hb hbj hℓ ps)
        (hr : 1 ≤ r) (hq : 1 ≤ q),
        let h := trialOrderedHeight b
        let T := trialStagePhysicalTaylorWick x F j hj ha hq hr ℓ hℓ (trialOrderedGuard a j) ps
        let E₀ := trialOrderedOneGram x F j hj ha hr ℓ hℓ hq
        let Eν := trialOrderedReserveGram x F j hj ha hr hb hbj ℓ hℓ hq
        (∃ B ≥ b₀*a^3, ‖T‖ ≤ B ∧ ∀ s ∈ Icc (-B) B, |W.saturation.eval s| ≤ 2*(b₀*a^3)) →
        (∀ s ∈ Icc (-C₀) C₀, W.slack.eval s ∈ Icc (0:ℝ) 1) →
        ∀ (z w : ℝ × ℝ × ℝ) (u : x.H.E) (δ : ℝ), ‖z‖ ≤ 16*a → |w.1| ≤ (b₀*a^3)/2 →
          ‖T u - w.1 • u‖ ≤ δ → ‖E₀ u - w.2.1 • u‖ ≤ δ → ‖Eν u - w.2.2 • u‖ ≤ δ →
          let test := fun (g : ℝ × ℝ × ℝ → ℝ) (B : ℝ) =>
            ‖trialOrderedRead x F j q r h g B u - g z • u‖ ≤ δ
          test (trialOrderedSineSymbol a) 1 → test (trialOrderedCosineSymbol a) 1 →
          test (trialOrderedDefectSymbol a h) 1 → test (trialOrderedSubtractionSymbol a) 1 →
          test (trialOrderedLengthSymbol a h) (trialOrderedLengthBound h a) →
          let Y := trialOrderedEnergyCopy x F j q r h a W.slack
            (trialOrderedBiasCorrection j) (trialOrderedDamping j) (trialOrderedGuard a j)
            (trialOrderedPhysicalMass x F j hj ha hq hr W.saturation ℓ hℓ (trialOrderedGuard a j) ps)
            E₀ Eν
          let t := c.mass⁻¹ ^ 2 * newtonBiasedCopyValue c a j b W.saturation W.slack z w
          ‖Y‖ ≤ C ∧ ‖Y u - t • u‖ ≤ C * ((6 + D*h*11)*δ) := by
  obtain ⟨B,hB,hCoeffs⟩ := newton_stage_bounds a
  let price := max B (max (2*(b₀*a^3)) ((4*c.mass*a)^3))
  have hBP : B ≤ price := le_max_left _ _
  have hMP : 2*(b₀*a^3) ≤ price := (le_max_left _ _).trans (le_max_right _ _)
  have hGP : (4*c.mass*a)^3 ≤ price := (le_max_right _ _).trans (le_max_right _ _)
  obtain ⟨C,hC,hCopy⟩ := newton_copy_column (H := x.H) (hB.trans hBP)
  obtain ⟨D,hD,hSlope⟩ := newton_slack_slope ha
  have hmass : 0 < c.mass := Real.sqrt_pos.mpr (div_pos c.quantum c.gravity)
  let K := max 1 (c.mass⁻¹ ^ 3)
  let U := max 1 (c.mass⁻¹ ^ 2)
  have hK : 1 ≤ K := le_max_left _ _
  have hU : 1 ≤ U := le_max_left _ _
  have hUC := one_le_mul_of_one_le_of_one_le hU hC
  refine ⟨U*C*K,one_le_mul_of_one_le_of_one_le hUC hK,D,hD,?_⟩
  intro F j hj b ℓ r q hb hbj hbOne hℓ ps W hr hq h T E₀ Eν hSat hSlack
    z w u δ hz hw hwT hw₀ hwν test hJ hCos hDefect hA hLength Y t
  obtain ⟨R,hR,hTR,hp⟩ := hSat
  have hSmall : Real.exp (-8*(j:ℝ)^4) * (b₀*a^3) ≤ 1 :=
    (mul_le_of_le_one_left (by positivity : 0 ≤ b₀*a^3)
      (Real.exp_le_one_iff.mpr (by nlinarith only [show 0 ≤ (j:ℝ)^4 by positivity]))).trans hSize
  obtain ⟨hM,hMN,hm,hMu⟩ := newton_saturation_column x F j hj ha hq hr W.saturation
    W.saturation_zero ℓ hℓ (trialOrderedGuard a j) ps (trialPhysicalLogCutoff c)
    hb₀ hR hTR hp (W.saturation_jets 1 (by omega)) hSmall hw hwT
  have hh : 1 ≤ h := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  have hLen := newton_length_bound ha hh hz
  let m := (1 - 3 * Real.exp (-(j : ℝ))) * W.saturation.eval w.1
  have h₃ : 0 ≤ c.mass⁻¹ ^ 3 := by positivity
  have hCentre : |c.mass⁻¹ ^ 3 * m + trialOrderedLengthSymbol a h z| ≤ C₀ := by
    refine (abs_add_le _ _).trans ((add_le_add ?_ hLen.2).trans hMargin)
    rw [abs_mul, abs_of_nonneg h₃]
    exact mul_le_mul_of_nonneg_left hm h₃
  obtain ⟨hW,hW',hg,hWu⟩ := newton_scaled_gate x F j q r h a ha W.slack hM hMN
    ((add_le_add le_rfl hLen.1).trans hMargin) hSlack hCentre (by positivity : 0 ≤ D*h)
    (hSlope W.slack j hh (W.slack_jets 1 (by omega)) _ hCentre) hMu hJ hCos hDefect hLength
  have hCoef := hCoeffs hj
  obtain ⟨hG₀,hGν⟩ := trialStagePhysicalWeightedGram_pair_bound x F j hj ha hq hr ℓ hℓ hb hbj
  have hGν' : ‖Eν‖ ≤ (4*c.mass*a)^3 := hGν.trans
    (mul_le_of_le_one_left ((norm_nonneg E₀).trans hG₀) (inv_le_one_of_one_le₀ hbOne))
  have hδ : 0 ≤ δ := (norm_nonneg _).trans hwT
  have h10 : 10 * δ ≤ (6 + D*h*11)*(K*δ) :=
    mul_le_mul (by linarith only [one_le_mul_of_one_le_of_one_le hD hh])
      (le_mul_of_one_le_left hδ hK) hδ (by positivity)
  have h1 := (by linarith only [hδ] : δ ≤ 10*δ).trans h10
  obtain ⟨hNorm,hCol⟩ := hCopy (hCoef.1.trans hBP) (hCoef.2.1.trans hBP) (hCoef.2.2.trans hBP)
    (hMN.trans hMP) (hG₀.trans hGP) (hGν'.trans hGP) hW hW'
    (trialOrderedRead_norm x F j q r h (trialOrderedSubtractionSymbol_measurable a) zero_le_one)
    hg (trialOrderedAbsSubtraction a z) (hMu.trans h10) hWu (hA.trans h1)
    (hw₀.trans h1) (hwν.trans h1)
  have h₂ : 0 ≤ c.mass⁻¹ ^ 2 := sq_nonneg _
  dsimp only [Y,t]
  rw [trialOrderedEnergyCopy_eq, norm_smul, smul_apply, mul_smul, ← smul_sub,
    norm_smul, Real.norm_of_nonneg h₂]
  refine ⟨(mul_le_mul (le_max_right _ _) hNorm (norm_nonneg _) (zero_le_one.trans hU)).trans
    (le_mul_of_one_le_right (zero_le_one.trans hUC) hK), ?_⟩
  refine (mul_le_mul (le_max_right _ _) hCol (norm_nonneg _) (zero_le_one.trans hU)).trans_eq ?_
  change U * (C * ((6 + D*h*11)*(K*δ))) = U*C*K * ((6 + D*h*11)*δ)
  ring

end QG.Scalar.Fields
