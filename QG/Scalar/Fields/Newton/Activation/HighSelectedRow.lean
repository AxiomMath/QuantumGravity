import QG.Scalar.Fields.Newton.Activation.HighSelectedSoft
import QG.Scalar.Fields.Newton.Activation.HighSelectedStrong
import QG.Scalar.Fields.Newton.Activation.NewtonGramExterior
import QG.Scalar.Laboratory.Newton.Shear.NewtonSignedSum

/-! The whole normalized interaction, with the two installed strong exteriors. -/

noncomputable section

open Filter Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Dynamics.Radiation
open Scattering Canonical.CellRegion
open Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredContinuation (ChosenTrial WindowTests)
open QG.Scalar.Laboratory (newtonWindowCost)
open QG.Scalar.Laboratory (newtonSignedValue)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

variable {c : Constants} {A : CollisionData} (S : RadialRegistration.Selection c A)
    {bits : ℕ → ℕ} {ℓ : ℕ → ℝ} {C₀ : ℝ} (trial : ChosenTrial S.fit completedSectors bits ℓ C₀)
    {E : QG.Scalar.Integration.ScheduleInputs} {cost rate old : ℕ → ℝ} {first : ℕ}
    {I : Set ℝ} {L : ℕ → ℝ} {i : ℕ → ℕ} {y : ℕ → ℝ → Amp}

/-- The expansion of the literal row of the signed trial, including
the exterior scale. The same two coefficients work on every date
and at every precision. -/
theorem high_selected_row
    (windows : WindowTests E (newtonWindowCost cost rate) S.design.windows first)
    (hRate : ∀ᶠ j in atTop, highSignedRate c C₀ ℓ S.blocks.a bits old j ≤ |rate j|)
    (hL : Tendsto L atTop atTop)
    (hNear : ∀ᶠ n in atTop, HighNearScale S.design.windows (L n) (i n))
    (hI : IsCompact I) (hNonempty : I.Nonempty)
    (curve : HighShellCurve c S.design.windows S.blocks.a I L (fun n => scale (i n)) y)
    (hFloor : ∀ᶠ n in atTop, ∀ s ∈ I, L n^(99/100:ℝ)/4 ≤ L n*xNorm 0 (y n s)^2)
    (hInterval : ∀ φ : ℕ → ℕ, Tendsto φ atTop atTop → ∀ s : ℕ → ℝ,
      (∀ᶠ n in atTop, s n ∈ I) →
      BroadIntervals c S.design.windows (L ∘ φ) (fun n => y (φ n) (s n))) :
    HighJet c I L y (fun n => (L n)⁻¹ • trial.stages.rows S.design (i n))
      (fun n f => newtonSignedValue S.design trial.stages f (L n) (i n)) := by
  have ext := high_selected_strong S trial windows
    (hRate.mono fun _ h => high_signed_rate_exterior h) hL hNear hI curve hFloor hInterval
  have mid := high_selected_soft S trial windows hRate hL hNear hI hNonempty curve
  have ratio := (high_signed_prices windows hRate hL hNear).2.2.2.2.1
  apply ((ext.sandwich mid hL hI).smul hL hI ratio).congr
  filter_upwards [high_selected_late S hL hNear] with n hi
  constructor
  · erw [EinsteinStages.rows,ite_eq_left hi,
      newton_gram_exterior S.fit.region (i n) _ (c.mass*S.blocks.a/16),
      smul_smul,mul_comm (L n)⁻¹,← div_eq_mul_inv]
    rfl
  · intro f
    erw [newtonSignedValue,newtonDyadValue,dite_eq_left hi]
    simp only [highSelectedSoftValue,dite_eq_left hi,newtonGramTerm,
      Pi.smul_apply,smul_eq_mul,mul_assoc]
    rfl

end QG.Scalar.Fields
