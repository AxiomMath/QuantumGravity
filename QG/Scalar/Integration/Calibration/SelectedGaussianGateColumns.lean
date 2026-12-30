import QG.Scalar.Integration.Calibration.SelectedOrderedGate
import QG.Scalar.Integration.Calibration.CalibrationCountPower
import QG.Scalar.Integration.Calibration.OrdinaryEnergyPolynomial
import QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy
import QG.Scalar.Geometry.Normalization.PriorGaussianPreparedCarrierPowerGraphs
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

/-! The original Gaussian columns and ordinary occupation projection
for the ordered spectral expansion. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Recognition QG.Spectral
open QG.Scalar.Fields QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian Canonical.BH.Calibration
open private calibrationReferenceLabel calibrationMoveLabel
  from QG.Scalar.Integration.Calibration.RegisteredCalibrationEnergy
open private dilate_add_amp dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

variable {H : Hilbert} {ħ : ℝ} (S : Sectors H)
    {prior : Prior} {n : ℕ} {U : Tangent} (D : Difference prior n U)
    (κ : Density (fockCarrier (S.fock ħ) (carrier D)))

set_option maxHeartbeats 1100000 in
/-- Every count-projected column of the original Gaussian belongs to
the common free-energy domain used in the moving-gate proof. -/
theorem selectedGaussianCount_mem_movingCore (hħ : 0 ≤ ħ)
    (hκ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      κ.read (carrierWeyl (S.fock ħ) (carrier D) f) =
        Complex.exp (-(gaussian prior n U f / 2 : ℝ) : ℂ))
    {I : Set ℝ} (hI : MeasurableSet I) (j : ℕ) :
    (S.fock ħ).number.P I (κ.vec j : H.E) ∈ movingEnergyCore (S.fock ħ).energy := by
  refine (Submodule.mem_iInf _).mpr fun m => ?_
  obtain ⟨w, hw, _⟩ := installedCarrier_power_columns (S.fock ħ) hħ D κ hκ
    (L := 1) zero_lt_one m (Nat.cast_nonneg _)
  have hv := hw j
  change Graph ((S.fock ħ).energy.power m) (S.scaling 1 (κ.vec j : H.E)) (w j) at hv
  rw [S.scaling_one] at hv
  exact (fockNumber_project_energyPowerGraph _ hI hv).choose

/-- The ordered-gate input is the original physical displacement on
the count projection of the installed density, with its actual scale. -/
theorem selectedGaussianCount_displacement {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) {I : Set ℝ} (hI : MeasurableSet I) (j : ℕ) :
    S.scaling L (S.displacement (L • f) ((S.fock ħ).number.P I (κ.vec j : H.E))) =
      S.displacement (dilate L (L • f))
        ((S.fock ħ).number.P I ((installCarrierDensity (S.fock ħ) (carrier D) κ L).vec j)) := by
  rw [S.scaling_displacement hL (line_valid hf L)]
  congr 1
  exact (fock_number_scaling (S.fock ħ) hL hI _).symm


/-- The original phase-space shift preserves the input domain after
number projection and before the macroscopic displacement. -/
theorem selectedGaussianCount_recenteredCore (hħ : 0 < ħ)
    (hκ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      κ.read (carrierWeyl (S.fock ħ) (carrier D) f) =
        Complex.exp (-(gaussian prior n U f / 2 : ℝ) : ℂ))
    {shift : Amp} (hShift : Amplitude shift)
    (hWeight : ∀ m : ℕ, Amplitude (weightAmp (labelWeight m) shift))
    {I : Set ℝ} (hI : MeasurableSet I) (j : ℕ) :
    S.displacement shift ((S.fock ħ).number.P I (κ.vec j : H.E)) ∈
      movingEnergyCore (S.fock ħ).energy := by
  let u : movingEnergyCore (S.fock ħ).energy := ⟨_,
    selectedGaussianCount_mem_movingCore S D κ hħ.le hκ hI j⟩
  refine (Submodule.mem_iInf _).mpr fun m => ?_
  obtain ⟨_, _, hGraph⟩ := ordinaryDisplacement_powerPolynomial hħ S m
  obtain ⟨_, hz, _⟩ := hGraph hShift (hWeight (m+2)) (movingCorePower_graph _ m u)
  exact hz.choose

/-- The same physical recentering and the same occupation projection
precede the ordinary version of the macroscopic cut-Weyl reading. -/
theorem selectedGaussianCount_recenteredDisplacement {L : ℝ} (hL : 0 < L)
    {f shift : Amp} (hf : Amplitude f) (hShift : Amplitude shift)
    {I : Set ℝ} (hI : MeasurableSet I) (j : ℕ) :
    S.scaling L
        (S.displacement (L • f) (S.displacement shift ((S.fock ħ).number.P I (κ.vec j : H.E)))) =
      S.displacement (dilate L (L • f)) (S.displacement (dilate L shift)
        ((S.fock ħ).number.P I ((installCarrierDensity (S.fock ħ) (carrier D) κ L).vec j))) := by
  rw [S.scaling_displacement hL (line_valid hf L), S.scaling_displacement hL hShift]
  congr 2
  exact (fock_number_scaling (S.fock ħ) hL hI _).symm

/-- The normalized moving center gives the literal two labels of the
fitted frame after the common ordinary dilation. -/
theorem calibrationMovedLabel_dilated {c : Constants} {x : Realized c}
    {w : Field x} {J : ℝ} {p : Prior} {P : ScalarModel.BH.Shape} {δ : ℝ}
    {g : ScalarModel.BH.Geometry P δ} {A : Canonical.BH.Continuation g J} {a : ℝ}
    (T : Control p w A a n) {R : ℝ} (hL : 0 < length c R) :
    let L := length c R
    let b := multiplier T.diff T.mass • T.velocity
    dilate L (L • ((R / L) • toAmp units (A.y a) + (R⁻¹ / L) • b)) =
      calibrationReferenceLabel (c := c) R (A.y a) + calibrationMoveLabel T R := by
  intro L b
  rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ hL.ne', mul_div_cancel₀ _ hL.ne',
    dilate_add_amp]
  change dilate L ((R : ℂ) • toAmp units (A.y a)) + dilate L ((R⁻¹ : ℝ) • b) = _
  rw [dilate_smul_amp]
  rfl

end QG.Scalar.Integration
