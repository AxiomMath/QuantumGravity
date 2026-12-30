import QG.Scalar.Fields.Newton.Spin.NewtonWickDyad
import QG.Scalar.Integration.Propagation.RegisteredChosenTrial
import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialPlanckLower

/-! The first raw mass at its physical shell centre and the Taylor-cap lower bound. -/

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition Scattering
open Canonical.CellRegion (scale trialProfiles)
open Geometry.Dirichlet (amplitude_norm_of_X)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial)
open private opening_radii from QG.Scalar.Fields.Newton.Spin.NewtonWickLimit
open private pathExport_label_energy from QG.Scalar.Laboratory.Paths.PathExportInverse

set_option autoImplicit false
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)

/-- The first raw mass is the order-two centre integral at the same
shell amplitude that appears in the cone bound. -/
theorem high_edge_mass {L : ℝ} (hL : 0 < L) (i : ℕ) {f : Amp}
    (hactive : newtonGramValue S.design S.fit.region f L i ≠ 0)
    (hf : Amplitude f) (hy : X 2 (toEnergy c f))
    (hY : xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*S.blocks.a)/4)
    (hj : trial.stages.first ≤ S.design.windows.stage (scale i))
    (hℓ : 1 ≤ ℓ (S.design.windows.stage (scale i))) :
    let j := S.design.windows.stage (scale i)
    let z := trialOrderedShellAmplitude (scale i/L) (toEnergy c f)
    ∃ hz : X 2 z, xNorm 2 z ≤ 3*Real.sqrt (c.mass*S.blocks.a) ∧
      (5/8*(c.mass*S.blocks.a) < normAmp z^2 ∧ normAmp z^2 < 7/4*(c.mass*S.blocks.a)) ∧
      (newtonDyadWick S.design S.blocks.a (fun k => bits k) ℓ f L i 1).1 =
        trialEinsteinCenterMass (newtonEdgeOperators c trialProfiles j (trial.stages.start.trans hj)
          (q := 1) le_rfl (ℓ j) (zero_lt_one.trans_le hℓ)) c (j^4-2)
          (trialOrderedStageBeta S.blocks.a j) (trialStrongPoint hz) := by
  intro j z
  have hr : 0 < scale i := by unfold scale; positivity
  have hMass : movingOrderedWaitTaylorMassProfile c S.blocks.a
      (L/scale i * normAmp (toEnergy c f)^2) ≠ 0 := left_ne_zero_of_mul hactive
  obtain ⟨hzShell, hStrong⟩ := newton_shell_strong S.blocks.a_pos hL hr hf hy hY hMass
  obtain ⟨hfShell, _, hShellSq⟩ := newton_shell_label_spec hL hr hf (amplitude_norm_of_X hy).1
  have hEnergy : toEnergy c (newtonShellLabel f L (scale i)) = z := by
    change toEnergy c (newtonShellLabel f L (scale i)) =
      (Real.sqrt (scale i/L))⁻¹ • dilate (scale i/L)⁻¹ (toEnergy c f)
    rw [← Real.sqrt_inv, inv_div]
    simpa only [newtonShellLabel, one_mul] using pathExport_label_energy c f (div_pos hL hr) 1
  have hz : X 2 z := hEnergy ▸ hzShell
  refine ⟨hz, hEnergy ▸ hStrong, ?_, ?_⟩
  · rw [← hEnergy, hShellSq]
    exact movingOrderedWaitTaylorMassProfile_support c S.blocks.a_pos hMass
  · have hPoint : trialStrongPoint hzShell = trialStrongPoint hz :=
      Subtype.ext (congrArg (Canonical.BH.RegularFlow.coordinates 2) hEnergy)
    have hWick := newton_wick_mass c S.blocks.a (fun k => (bits k : ℝ)) ℓ
      (trial.stages.start.trans hj) (trial.stages.lower j hj) (trial.stages.upper j hj)
      hℓ (q := 1) le_rfl hfShell hzShell
    simpa only [newtonDyadWick, hPoint] using hWick

include trial in
/-- A relative free defect of one part in one hundred thousand pays the
entire first-edge Taylor cap on the nonzero exterior. -/
theorem high_edge_lower {L : ℝ} (hL : 0 < L) (i : ℕ) {f : Amp}
    (hactive : newtonGramValue S.design S.fit.region f L i ≠ 0)
    (hf : Amplitude f) (hy : X 2 (toEnergy c f))
    (hY : xNorm 2 (toEnergy c f) ≤ Real.sqrt (c.mass*S.blocks.a)/4)
    (hD : normAmp (toEnergy c f)^2 / 100000 ≤ trialOrderedPhysicalDefect (toEnergy c f))
    (hℓ : 1 ≤ ℓ (S.design.windows.stage (scale i))) :
    let z := trialOrderedShellAmplitude (scale i/L) (toEnergy c f)
    (-((normAmp z ^ 2)^2 * trialOrderedPhysicalDefect z)) ≤
      (newtonDyadWick S.design S.blocks.a (fun k => bits k) ℓ f L i 1).1 := by
  intro z
  let a := S.blocks.a
  let j := S.design.windows.stage (scale i)
  have hr : 0 < scale i := by unfold scale; positivity
  have hs := div_pos hr hL
  have hMass : movingOrderedWaitTaylorMassProfile c a
      (L/scale i * normAmp (toEnergy c f)^2) ≠ 0 := left_ne_zero_of_mul hactive
  have hCap := newton_wick_margin S.blocks.a_pos (opening_radii trial.margin).1
    (fun k => (bits k : ℝ)) ℓ j hℓ hL hr hf hy hY hMass 1
  rw [trial.saturation] at hCap
  obtain ⟨hEnergy, hDefect⟩ := trialOrderedShellAmplitude_scaling hs (amplitude_norm_of_X hy).1
  have hShellDefect : normAmp z^2 / 100000 ≤ trialOrderedPhysicalDefect z := by
    apply le_of_mul_le_mul_left _ hs
    rw [← mul_div_assoc, hEnergy, hDefect]
    exact hD
  have hShellEnergy : 5/8*(c.mass*a) < normAmp z^2 := by
    have hSq : normAmp z^2 = L/scale i * normAmp (toEnergy c f)^2 := by
      rw [← inv_div, ← hEnergy, inv_mul_cancel_left₀ hs.ne']
    rw [hSq]
    exact (movingOrderedWaitTaylorMassProfile_support c S.blocks.a_pos hMass).1
  have hMassPos := mul_pos (planck_pos c) S.blocks.a_pos
  have hPrice : c.mass^3/230400*a^3/2 ≤ (normAmp z^2)^2 * trialOrderedPhysicalDefect z := calc
    _ = (1/460800:ℝ) * (c.mass*a)^3 := by ring
    _ ≤ ((1/100000:ℝ)*(5/8)^3) * (c.mass*a)^3 :=
      mul_le_mul_of_nonneg_right (by norm_num) (pow_nonneg hMassPos.le 3)
    _ = (5/8*(c.mass*a))^3 / 100000 := by ring
    _ ≤ (normAmp z^2)^3 / 100000 :=
      div_le_div_of_nonneg_right (pow_le_pow_left₀
        (mul_nonneg (by norm_num) hMassPos.le) hShellEnergy.le 3) (by norm_num)
    _ = (normAmp z^2)^2 * (normAmp z^2 / 100000) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hShellDefect (sq_nonneg _)
  exact (abs_le.mp (hCap.trans hPrice)).1

end QG.Scalar.Fields
