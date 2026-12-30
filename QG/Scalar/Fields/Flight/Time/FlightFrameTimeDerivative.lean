import QG.Scalar.Fields.Flight.Time.FlightFrameTimeBand
import QG.Scalar.Geometry.Flow.EinsteinTransport

/-! The imaginary amplitude pairing differentiates through the fixed
band. The two Hamiltonian terms cancel at the physical Hessian. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet
open private toAmp_sub_eq from QG.Scalar.Geometry.Flow.TangentAmplitude
open private initial_amplitude from QG.Scalar.Geometry.Flow.EinsteinTransport

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000

local notation "Band" => amplitudeSpace →L[ℝ] RealFrameAmbient

def flightFrameTimeForm {c : Constants} (F : EinsteinFlow c) (x v : Amp)
    (A : Band) (t : ℝ) : amplitudeSpace →L[ℝ] ℝ :=
  let a := ampLp (toAmp c (F.tangent x v t))
  Complex.imCLM.comp (((innerSL ℂ a).restrictScalars ℝ).comp A)

theorem flight_frame_time_derivative {c : Constants} {F : EinsteinFlow c}
    {K T l s r : ℝ} {x v : Amp} {A : Band} {t : ℝ → ℝ}
    {z : ℝ → amplitudeSpace} {w h : amplitudeSpace}
    (hF : F.TangentInterval K x T) (hv : AmpCore c v)
    (ht : |t s| < T) (ht' : HasDerivAt t r s) (hl : 1 ≤ l)
    (hA : ∀ u, let f := toAmp c (flightFrameRestore c l u)
      Amplitude f ∧ A u = ampLp f)
    (hz : HasDerivAt z (r • w + h) s) :
    let y := F.flow x (t s)
    let d := flightFrameRestore c l w -
      vectorField (F.gradient.linearization y (flightFrameRestore c l (z s)))
    let a := ampLp (toAmp c (F.tangent x v (t s)))
    let f := flightFrameTimeForm F x v A
    HasDerivAt (fun b => f (t b) (z b))
      (f (t s) h + r * (⟪a,ampLp (toAmp c d)⟫_ℂ).im) s := by
  intro y d a f
  let u := F.tangent x v (t s)
  let q := flightFrameRestore c l (z s)
  let J := fun b => vectorField (F.gradient.linearization y b)
  have he := hF.equation v hv.1
  obtain ⟨ha,_,hd⟩ :=
    F.gradient.tangent_amplitude F.subset hF.solved he (initial_amplitude hF hv)
  have hy := (hF.solved.2 (t s) (abs_le.mp ht.le)).1
  have hy' : inBall F.gradient.radius y := ⟨hy.1,hy.2.trans_le F.subset⟩
  have hu : Amplitude (toAmp c u) := ha (t s) ht.le
  have hJ (b) : Amplitude (toAmp c (J b)) :=
    amplitude_velocity c (F.gradient.linearization_X y b)
  have hsym := F.gradient.symmetric hy' ((he (t s) ht.le).1 2)
    ((flight_frame_restore c hl).1 (z s) 2)
  have hc : (⟪ampLp (toAmp c (J u)),A (z s)⟫_ℂ).im =
      -(⟪a,ampLp (toAmp c (J q))⟫_ℂ).im := by
    change (⟪ampLp (toAmp c (J u)),A (z s)⟫_ℂ).im =
      -(⟪ampLp (toAmp c u),ampLp (toAmp c (J q))⟫_ℂ).im
    rw [(hA _).2,ampLp_inner (hJ _) (hA _).1,ampLp_inner hu (hJ _)]
    unfold J
    rw [toAmp_vectorField_pair_im,toAmp_pair_vectorField_im,neg_neg,hsym]
  have hdiff : ampLp (toAmp c d) = A w - ampLp (toAmp c (J q)) := by
    rw [(hA _).2]
    exact (congrArg ampLp (toAmp_sub_eq c _ _)).trans (ampLp_sub (hA _).1 (hJ _))
  have hD := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s
    (HasDerivAt.inner ℂ ((hd _ (abs_lt.mp ht)).scomp s ht')
      (A.hasFDerivAt.comp_hasDerivAt s hz))
  change HasDerivAt (fun b => f (t b) (z b))
    ((⟪a,A (r • w + h)⟫_ℂ + ⟪r • ampLp (toAmp c (J u)),A (z s)⟫_ℂ).im) s at hD
  change HasDerivAt _ ((⟪a,A h⟫_ℂ).im + _) _
  rw [hdiff,inner_sub_right,Complex.sub_im]
  rw [map_add,map_smul,inner_add_right,inner_smul_right_eq_smul,inner_smul_left_eq_smul,
    Complex.add_im,Complex.add_im,Complex.smul_im,Complex.smul_im,smul_eq_mul,smul_eq_mul,hc] at hD
  convert hD using 1
  ring

end QG.Scalar.Fields
