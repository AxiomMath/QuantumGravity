import QG.Scalar.Fields.Newton.Evolution.HighMassMiss
import QG.Scalar.Geometry.Flow.EinsteinFlow
import QG.Scalar.Dynamics.Radiation.Trials.SharpBroadTrialLambda

/-! The signed dyad vanishes below the activation threshold. -/

noncomputable section

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Recognition Fields Scattering Canonical.RadialDelay
open Canonical.CellRegion (scale)
open private X_ae toEnergy_toAmp from QG.Scalar.Fields.Returns.Laws.ReturnWaveAssembly
open private softLambda from QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultiplier

set_option autoImplicit false

theorem broad_trial_zero {c : Constants} {x : Realized c} {M : UpperMesh}
    {a C₀ : ℝ} {m : ℕ} {b : ℕ → ℕ} {ℓ : ℕ → ℝ}
    (d : Design c M) {A : Canonical.CellRegion.Data x d.windows a m}
    (P : EinsteinStages A (fun j => b j) ℓ C₀) {l : ℝ} (hl : 0 < l)
    {y : Amp} (hy : X 1 y) (i : ℕ)
    (h : 2 * (d.windows.stage (Canonical.CellRegion.scale i) : ℝ) *
      c.length / c.mass * xNorm 1 y ^ 2 ≤ a / 8) :
    QG.Scalar.Laboratory.newtonSignedValue d P (toAmp c y) l i = 0 := by
  unfold QG.Scalar.Laboratory.newtonSignedValue newtonDyadValue
  split
  · rename_i hi
    let j := d.windows.stage (scale i)
    let ζ := trialOrderedExteriorTaper d.windows i
    let u := newtonReading (toAmp c y) l (scale i) (newtonActivationLeg c A.profiles j (scale i) ζ 1)
    have hj : 3 ≤ j := P.start.trans (P.onset i hi).choose
    have hr : 0 < scale i := by unfold scale; positivity
    have he := toEnergy_toAmp c y
    have hReading : u ≤ a / 8 := by
      have hBound := broad_trial_lambda A.profiles hj hl hr ζ (X_ae hy he.symm)
      rw [QG.Scalar.Geometry.xNorm_eq_of_ae 1 he] at hBound
      exact hBound.trans h
    have hSoft : softLambda a u = 0 := by
      unfold softLambda
      apply Real.smoothTransition.zero_of_nonpos
      rw [sub_nonpos, div_le_iff₀ A.a_pos, one_mul]
      linarith only [hReading]
    have hActivation : newtonActivationValue d A.profiles a i ζ (toAmp c y) l = 0 := by
      change _ * softLambda a u * _ * _ = 0
      rw [hSoft, mul_zero, zero_mul, zero_mul]
    have hGram : newtonGramValue d A (toAmp c y) l i = 0 := by
      rw [newtonGramValue, hActivation, mul_zero]
    rw [newtonGramTerm, hGram]
    simp
  · rfl

end QG.Scalar.Dynamics.Radiation
