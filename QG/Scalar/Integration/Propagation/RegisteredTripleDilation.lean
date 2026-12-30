import QG.Scalar.Integration.Propagation.RegisteredTripleProduct
import QG.Scalar.Integration.Calibration.CalibrationOccupationScaling
import QG.Scalar.Integration.Calibration.SelectedCutScalarCenter
import QG.Spectral.Powers

/-! Number graphs, ordinary Weyl displacements and scalar triple centres under dilation. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel ScalarModel.BH Boson Fields Recognition QG.Spectral
open private dilate_smul_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation

set_option autoImplicit false

variable {H : Hilbert}

/-- Dilation commutes with the full shifted number graph. -/
theorem triple_scaled_number (c : Constants) (S : Sectors H) {L : ℝ} (hL : 0 < L)
    (m : ℕ) {v w : H.E} (h : Graph ((S.fock c.hbar).number.power m) v w) :
    Graph ((S.fock c.hbar).number.power m) (S.scaling L v) (S.scaling L w) := by
  let N := (S.fock c.hbar).number
  have hTransport : Transported N N (S.scaling L) := by
    intro I hI u
    exact (fock_number_scaling (S.fock c.hbar) hL hI u).symm
  exact (transportGraph hTransport (powerMeas m) v w).mp h

/-- Transport an ordinary displacement into the physical dilation coordinates. -/
theorem triple_scaled_word (c : Constants) (S : Sectors H) {R : ℝ}
    (hL : 0 < R * c.length) {z : Amp} (hz : Amplitude z) (v : H.E) :
    S.scaling (R * c.length) (S.displacement ((R * c.length) • z) v) =
      S.displacement ((R : ℂ) • dilate (R * c.length) (c.length • z))
        (S.scaling (R * c.length) v) := by
  rw [S.scaling_displacement hL (Fields.line_valid hz (R * c.length))]
  have hAmp : dilate (R * c.length) ((R * c.length) • z) =
      (R : ℂ) • dilate (R * c.length) (c.length • z) := by
    change dilate (R * c.length) (((R * c.length : ℝ) : ℂ) • z) =
      (R : ℂ) • dilate (R * c.length) ((c.length : ℂ) • z)
    rw [Complex.ofReal_mul, mul_smul, dilate_smul_amp]
  rw [hAmp]

/-- The scalar triple of the dilated centre is exactly that of the original scalar label. -/
theorem triple_scaled_centre {c : Constants} (E : Shear c) {L : ℝ} (hL : 0 < L)
    {f : Amp} (hf : Amplitude f) (hs : ScalarOnly f) :
    let z := selectedCutCenter E L (dilate L (L • f))
    ∀ hz : Amplitude z,
      tripleVector (dilate_valid hL (Fields.line_valid hz c.length)) =
        tripleVector (dilate_valid hL (Fields.line_valid hf c.length)) := by
  intro z hz
  let a : Amp :=
    L⁻¹ • dilate L⁻¹ (configuration ((E.form (shift (dilate L (L • f)))).drift (-1 / c.hbar)))
  obtain ⟨hZ, hTensor⟩ := selectedCutCenter_scalar_split E hL hf hs
  change z = f + a at hZ
  change TensorOnly a at hTensor
  have hScalar :
      (fun k => dilate L (c.length • z) k sc) =ᵐ[volume]
        fun k => dilate L (c.length • f) k sc := by
    filter_upwards [(Measure.quasiMeasurePreserving_smul (volume : Measure Space3) hL.ne').ae
      hTensor] with k hk
    change a (L • k) sc = 0 at hk
    simp only [dilate, hZ, Pi.add_apply, Pi.smul_apply, hk, add_zero]
  have hLegs : ∀ᵐ k : Shell 3 ∂volume, ∀ i : Fin 3,
      dilate L (c.length • z) (k i) sc = dilate L (c.length • f) (k i) sc :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin 3 => (volume : Measure Space3)) i).ae hScalar
  apply Lp.ext
  filter_upwards [tripleVector_ae (dilate_valid hL (Fields.line_valid hz c.length)),
    tripleVector_ae (dilate_valid hL (Fields.line_valid hf c.length)), hLegs] with k h₁ h₂ hk
  rw [h₁, h₂]
  exact Finset.prod_congr rfl fun i _ => hk i

end QG.Scalar.Integration.RegisteredQuiet
