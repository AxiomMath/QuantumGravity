import QG.Scalar.Fields.Newton.Cubic.NewtonParticleEntry
import QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
import QG.Scalar.Geometry.Normalization.LabelHessian
import QG.Scalar.Integration.Calibration.SelectedCutScalarCenter

/-! The bare energy and exact ordinary displacement at a commuting Newton entry. -/

noncomputable section

namespace QG.Scalar.Laboratory

open ScalarModel Boson
open QG.Scalar.Geometry.Dirichlet (freeEnergy_eq_normAmp_sq)
open private energyData_amplitude from QG.Scalar.Geometry.Normalization.LabelHessian
open private shift_dilate_eq_zero from QG.Scalar.Fields.Returns.Sharp.SharpReturnFirstKick
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private free_energy_center_pair from QG.Scalar.Integration.Calibration.OrdinaryEnergyConjugation
open private ordinaryFreeEnergyCenter_eq_normAmp_sq from QG.Scalar.Integration.Calibration.SelectedCutScalarCenter

set_option autoImplicit false

/-- The ordinary displacement energy of a label is its quadratic free energy. -/
theorem newton_bare_energy (c : Constants) (z : Label) :
    let f := amplitude c.hbar z
    (pairAmp f (weightAmp (fun k => c.hbar * ‖k‖) f)).re = QG.Geometry.freeEnergy z := by
  intro f
  change (pairAmp f (weightAmp (QG.Scalar.Integration.freeEnergyFrequency c.hbar) f)).re = _
  rw [free_energy_center_pair, Complex.ofReal_re,
    ordinaryFreeEnergyCenter_eq_normAmp_sq c (energyData_amplitude c z),
    freeEnergy_eq_normAmp_sq c z]
  rfl

/-- The commuting pulse is exactly the ordinary displacement before the
input dilation, followed by the same regular factor. -/
theorem newton_bare_entry {c : Constants} {x : Realized c} (F : Factors x) (A : Shear c)
    (S : Sectors x.H) (B : WhiteBasis) {z : Label} (hz : commutingShift z = 0)
    {L : ℝ} (hL : 0 < L) (v : x.H.E) :
    Fields.newtonParticleEntry F A S B L z v =
      F.regular (S.scaling L (S.displacement (L • amplitude c.hbar z) v)) := by
  let f := amplitude c.hbar z
  have hf : Amplitude f := amplitude_valid c.quantum z
  have hd := dilate_valid hL hf
  have hShift : shift (L • dilate L f) = 0 := by
    change shift ((L : ℂ) • dilate L f) = 0
    rw [shift_smul L hd, shift_dilate_eq_zero hL hf (shift_zero_of_commuting c.quantum hz),
      smul_zero]
  have hDilation : dilate L (L • f) = L • dilate L f := dilate_smul_amp L (L : ℂ) f
  change F.regular (A.W S B (L • dilate L f) (S.scaling L v)) =
    F.regular (S.scaling L (S.displacement (L • f) v))
  rw [A.W_apply, hShift, A.twist_zero, S.scaling_displacement hL (Fields.line_valid hf L),
    hDilation]

end QG.Scalar.Laboratory
