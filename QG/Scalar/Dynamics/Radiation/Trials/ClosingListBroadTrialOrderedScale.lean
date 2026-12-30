import QG.Scalar.Dynamics.Radiation.Trials.ClosingListBroadTrialSoftScale
import QG.Scalar.Fields.Newton.Activation.NewtonOrderedValue
import QG.Scalar.Fields.Newton.Spin.NewtonWickLimit
import QG.Scalar.Laboratory.Newton.Flow.NewtonEnergyMultiplier
import QG.Scalar.Laboratory.Newton.Flow.NewtonPhaseDilation

/-! Ordered energy, momentum and reserve readings in the physical shell frame. -/

noncomputable section

open scoped ComplexConjugate

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson Fields Scattering QG.Canonical.BH.RegularFlow
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory
open QG.Scalar.Geometry.NativeCoefficientPlacedCover (dilatedEnergy_X_of_pos)
open Canonical.CellRegion (Profiles omega)
open Canonical.RadialDelay (legEnergy)
open private shell_energy from QG.Scalar.Fields.Newton.Spin.NewtonWickLimit

set_option autoImplicit false

private abbrev E := ↥freeSpace

/-- The five ordered readings at unit radius in the strong free phase. -/
def broadTrialOrderedReads (c : Constants) (F : Profiles) (j : ℕ) (q h : ℝ) (z : E)
    (i : Fin 5) : ℝ :=
  newtonStrongReading zero_lt_one zero_lt_one
    (show 0 ≤ 1 / c.mass from div_nonneg zero_le_one (Real.sqrt_nonneg _))
    (newtonOrderedLeg_measurable c F j q 1 h i) (abs_newtonOrderedLeg_le c F j q 1 h i) z

private theorem trial_ordered_leg_scale (c : Constants) (F : Profiles) (j : ℕ) (q h : ℝ)
    {r : ℝ} (hr : 0 < r) (i : Fin 5) (k : Space3) :
    newtonOrderedLeg c F j q r h i (r⁻¹ • k) = r⁻¹ * newtonOrderedLeg c F j q 1 h i k := by
  have hNorm : ‖r⁻¹ • k‖ = r⁻¹ * ‖k‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hr).le]
  have hFrequency : omega c r (r⁻¹ • k) = omega c 1 k := by
    simp only [omega, hNorm, one_mul]
    field_simp
  have hEnergy : legEnergy c (r⁻¹ • k) = r⁻¹ * legEnergy c k := by
    simp only [legEnergy, hNorm]
    ring
  have hDirection : unitDirection (r⁻¹ • k) = unitDirection k := by
    unfold unitDirection
    rw [hNorm, mul_inv, smul_smul]
    congr 1
    rw [mul_comm _ ‖k‖⁻¹, mul_assoc, inv_inv, mul_inv_cancel₀ hr.ne', mul_one]
  simp only [newtonOrderedLeg, hFrequency, hEnergy, hDirection, mul_assoc]

/-- The five strong-phase readings at the dilated incident point recover
the original ordered center. -/
theorem broad_trial_ordered_scale (c : Constants) (F : Profiles) (j : ℕ) (q h : ℝ)
    {l r : ℝ} (hl : 0 < l) (hr : 0 < r) {f : Amp} (hy : X 2 (toEnergy c f)) :
    newtonOrderedPoint (broadTrialOrderedReads c F j q h
      (newtonPhaseDilation (div_pos hl hr) (trialStrongPoint hy))) =
        newtonOrderedCenter c F j q r h f l := by
  have hEnergy := shell_energy c f hl hr
  have hShell : X 2 (toEnergy c (newtonShellLabel f l r)) := by
    rw [hEnergy]
    exact (dilatedEnergy_X_of_pos (div_pos hl hr) hy).1
  have hPoint : newtonPhaseDilation (div_pos hl hr) (trialStrongPoint hy) =
      trialStrongPoint hShell := by
    rw [newtonPhaseDilation_apply]
    exact Subtype.ext (congrArg (coordinates 2) hEnergy.symm)
  rw [hPoint, newtonOrderedCenter]
  congr 1
  funext i
  unfold broadTrialOrderedReads
  rw [newtonStrongReading_physical _ _ _ _ _ hShell]
  exact broad_trial_reading_pull hl hr f (trial_ordered_leg_scale c F j q h hr i)

end QG.Scalar.Dynamics.Radiation
