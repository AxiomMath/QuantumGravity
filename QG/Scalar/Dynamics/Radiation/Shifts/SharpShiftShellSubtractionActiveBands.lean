import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtractionHidden
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftShellSubtraction
import QG.Scalar.Integration.LocalTests.RegisteredNearbyOuter
import QG.Scalar.Dynamics.Radiation.Shifts.SharpShiftPosition

/-! Exterior event comparisons for the hidden and nearby bands of the
actual outer subtraction. -/

noncomputable section

open MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.BH QG.Boson
open QG.Scalar.Fields QG.Scalar.Scattering
open QG.Scalar.Scattering.RadialRegistration (base)
open QG.Scalar.Integration.RegisteredSplitting QG.Scalar.Integration.RegisteredSplitting.ColourSeries
open QG.Scalar.Integration.RegisteredNearby (nearTest)
open QG.Canonical.RadialDelay (Bump)

namespace QG.Scalar.Dynamics.Radiation

set_option autoImplicit false
set_option synthInstance.maxSize 4096

open private impulseMaxTT_ignoresActive from QG.Scalar.Dynamics.Radiation.Shifts.SharpImpulseTT

theorem shell_subtraction_hidden_frequency (c : Constants) (j : ℕ) :
    {k : Space3 | frequency c k < (r j ^ 4)⁻¹} ⊆ {k | frequency c k ≤ 1} := by
  intro k hk
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have h : 1 ≤ r j ^ 4 := one_le_pow₀ hr
  exact (show frequency c k < (r j ^ 4)⁻¹ from hk).le.trans
    ((inv_le_one₀ (zero_lt_one.trans_le h)).2 h)

theorem shell_subtraction_near_frequency (c : Constants) (j : ℕ) :
    nearBand c j ⊆ {k | frequency c k ≤ 1} := by
  intro k hk
  have hr : 1 ≤ r j := one_le_pow₀ (by norm_num)
  have h : 1 ≤ Real.sqrt (r j) := Real.one_le_sqrt.mpr hr
  exact (show frequency c k ≤ (Real.sqrt (r j))⁻¹ from hk.2).trans
    ((inv_le_one₀ (zero_lt_one.trans_le h)).2 h)

theorem shell_subtraction_near_event {c : Constants} {Y : Type} [MeasurableSpace Y]
    (g : Bump) (D : ℕ → ℝ) (j : ℕ) (O : SpinShellObservable Y)
    (hO : O.ignoresActive (nearBand c j))
    {F : Set Y} (hF : MeasurableSet F) :
    Commute ((O.spectral completedSectors).P F) (nearTest c g D j) :=
  sharp_position_band_event (nearBand_measurable c j)
    (QG.Scalar.Integration.RegisteredNearby.nearbyBand c (nearBand c j) g (D j)) O hO hF

theorem shell_subtraction_near_tt_event {c : Constants}
    (g : Bump) (D : ℕ → ℝ) (j : ℕ) {I : Set ℝ} (hI : MeasurableSet I)
    (hAbove : I ⊆ Ioi (1 : ℝ)) {F : Set Prop} (hF : MeasurableSet F) :
    Commute (((impulseMaxTTObservable c I hI).spectral completedSectors).P F)
      (nearTest c g D j) :=
  shell_subtraction_near_event g D j _ (impulseMaxTT_ignoresActive hI
    (fun _ hk _ he => (shell_subtraction_near_frequency c j hk).trans_lt (hAbove he))) hF

end QG.Scalar.Dynamics.Radiation
