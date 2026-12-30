import QG.Scalar.Fields.Flight.Instruments.FlightBoostWeyl
import QG.Scalar.Fields.Flight.Instruments.FlightRotationWait
import QG.Scalar.Fields.Flight.Instruments.FlightRotationSeed
import QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
import QG.Scalar.Fields.Operators.Extension
import QG.Scalar.Measurements.NullFaces.Operators.FaceEquivalence

/-! Exact rotation symmetry of the uncompensated vacuum matrix element.
The displacement, wait and returned operator all use the actual cut. -/

noncomputable section

open Filter MeasureTheory
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Recognition QG.Scalar.Laboratory Witness
open private dilate_congr_amp from QG.Scalar.Fields.Returns.Closing.RareReturnWickDilation
open private flightUnitary from QG.Scalar.Measurements.NullFaces.Operators.FaceEquivalence

set_option autoImplicit false
set_option maxHeartbeats 1000000

theorem flight_transform_real (R : Lorentz) (s : ℝ) (f : Amp) :
    transformAmp R (s • f) = s • transformAmp R f := by
  funext k
  exact transform_multiplier R (fun _ => (s:ℂ)) f k

/-- On the exact vacuum column the raw scalar is unchanged at every
dilation, including on a negative date. -/
theorem flight_vacuum_rotation {c : Constants} {x : Realized c} (w : Field x)
    {A : Shear c} {S : Sectors x.H} {B : WhiteBasis}
    (hx : x.θ.boundary = A.boundary S B) (hF : x.F = S.fock c.hbar)
    {factors : Factors x} (hAssign : Assigned x factors)
    {χ : Test} (hχ : Completion χ) {p : Param} {z : Label} (hz : Seed c χ p z)
    {l : ℝ} (hl : 0 < l) (t : ℝ) (R : Lorentz) (hR : R.L (1,0) = (1,0))
    {f : Amp} (hf : Amplitude f) :
    ⟪S.vac, (faceFlight w z l t).pull
      (unitaryOp (w.W (dilate l (transformAmp R f)))) S.vac⟫_ℂ =
    ⟪S.vac, (faceFlight w z l t).pull
      (unitaryOp (w.W (dilate l f))) S.vac⟫_ℂ := by
  let g := l • dilate l (amplitude c.hbar z)
  have hg : Amplitude g := line_valid (dilate_valid hl (amplitude_valid c.quantum z)) _
  have hRot : transformAmp R g =ᵐ[volume] g := by
    unfold g
    rw [flight_transform_real,transform_dilate R hl]
    filter_upwards [dilate_congr_amp hl (flight_rotation_seed hχ hz R hR)] with k hk
    simp only [Pi.smul_apply,hk]
  have hKick : S.boost R (A.W S B g S.vac) = A.W S B g S.vac := by
    have hZero : transformAmp R 0 = 0 := by
      funext k i
      rcases i with ⟨i,j⟩ | ⟨⟩ <;> simp [transformAmp]
    have hVac : S.boost R S.vac = S.vac := by
      rw [Sectors.vac,S.helicity R 0 zero_amplitude,hZero]
    rw [flight_boost_weyl A S B R hR hg,hVac,A.W_apply,A.W_apply,
      shift_congr (transform_valid R hg) hg hRot,
      S.displacement_congr (transform_valid R hg) hg hRot]
  let u := x.J.symm (x.wait (l*t) (x.J (A.W S B g S.vac)))
  have hu : S.boost R u = u := by
    unfold u
    rw [flight_rotation_wait S hF hAssign R hR,hKick]
  let U := flightUnitary w z l t
  have hU : U S.vac = x.J u := by
    change x.wait (l*t) (w.W g (x.J (x.F.scaling l S.vac))) = _
    unfold u
    have hScale : x.F.scaling l S.vac = S.vac := by
      rw [hF]
      exact S.scaling_vac hl
    rw [hScale,field_action x A S B hx w hg,x.J.apply_symm_apply]
  have hRead (a : Amp) (ha : Amplitude a) :
      ⟪S.vac, (faceFlight w z l t).pull (unitaryOp (w.W (dilate l a))) S.vac⟫_ℂ =
      ⟪u,A.W S B (dilate l a) u⟫_ℂ := by
    rw [faceFlight,rotationPull]
    change ⟪S.vac,U.symm (w.W (dilate l a) (U S.vac))⟫_ℂ = _
    rw [← U.inner_map_map,U.apply_symm_apply,hU,field_action x A S B hx w (dilate_valid hl ha),
      x.J.inner_map_map]
  rw [hRead f hf,hRead _ (transform_valid R hf),← (S.boost R).inner_map_map u
    (A.W S B (dilate l f) u),flight_boost_weyl A S B R hR (dilate_valid hl hf),
    transform_dilate R hl,hu]

end QG.Scalar.Fields
