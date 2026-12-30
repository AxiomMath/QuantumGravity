import QG.Scalar.Measurements.Survey.Estimation.StationSurveyLaw
import QG.Scalar.Measurements.Survey.Estimation.StationSurveyScore

/-! The physical energy and signed pointer laws of the survey dials. -/

noncomputable section

open MeasureTheory

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel

set_option autoImplicit false

local notation "Phase" => Option (Bool × Bool × Bool)
local notation "Dial" => Option ((Option (Bool × Bool × Bool)) × Bool)

variable {c : Constants} {x : Realized c}

/-- Choose the tensor pulse, the two scalar pulses, or the outer pulse alone. -/
def stationSurveyPulses (p q f : Test) (e : TT) (a : ℝ) : Phase → Label × Label
  | none => (a • configPulse f, ((-e,0),0))
  | some (i,j,both) =>
    let z := (a*fairSign i) • momentumPulse p
    let y := (a*fairSign j) • momentumPulse q
    (if both then z+y else y, momentumPulse q)

/-- The energy dial uses the actual launch law. The phase dials record
signed scores for the real and imaginary parts of each probe. -/
def stationSurveyDials (w : Field x) (p q f : Test) (e : TT) (a t L : ℝ) :
    Dial → Measure ℝ
  | none => x.D.energy.law (launch w (a • momentumPulse p) L)
  | some (i,imag) =>
    let u := stationSurveyPulses p q f e a i
    let z := phaseProbe w L t u.1 u.2
    stationSurveyScore (if imag then z.im else z.re)

/-- The first moments recover the raw energy and both components of every
phase probe at the same design. -/
theorem stationSurveyDials_law (w : Field x) (p q f : Test) (e : TT) (a t L : ℝ)
    (hd : launch w (a • momentumPulse p) L ∈ x.D.energy.operator.domain)
    (margin : ∀ i, let u := stationSurveyPulses p q f e a i
      phaseMargin w L t u.1 u.2) :
    let μ := stationSurveyDials w p q f e a t L
    let m := fun i => ∫ y, y ∂μ i
    (∀ i, IsProbabilityMeasure (μ i)) ∧ (∀ i, Integrable id (μ i)) ∧
    m none = rawMean x.D.energy (launch w (a • momentumPulse p) L) ∧
    ∀ i, let u := stationSurveyPulses p q f e a i
      let z := phaseProbe w L t u.1 u.2
      Complex.mk (m (some (i,false))) (m (some (i,true))) = z ∧ ContinuousAt Complex.arg z := by
  intro μ m
  have hRead (i : Phase) (imag : Bool) :
      let u := stationSurveyPulses p q f e a i
      let z := phaseProbe w L t u.1 u.2
      IsProbabilityMeasure (μ (some (i,imag))) ∧ Integrable id (μ (some (i,imag))) ∧
        m (some (i,imag)) = (if imag then z.im else z.re) := by
    intro u z
    have hNorm : ‖z‖ ≤ 1 := (stationSurveyProbe w (margin i)).1
    exact stationSurveyScore_law (by
      cases imag
      · exact (Complex.abs_re_le_norm z).trans hNorm
      · exact (Complex.abs_im_le_norm z).trans hNorm)
  have hLaw (d : Dial) : IsProbabilityMeasure (μ d) ∧ Integrable id (μ d) := by
    rcases d with _ | ⟨i, imag⟩
    · exact stationSurveyEnergyLaw w (a • momentumPulse p) L hd
    · exact ⟨(hRead i imag).1, (hRead i imag).2.1⟩
  refine ⟨fun d => (hLaw d).1, fun d => (hLaw d).2, rfl, ?_⟩
  intro i
  refine ⟨?_, (stationSurveyProbe w (margin i)).2⟩
  exact Complex.ext (hRead i false).2.2 (hRead i true).2.2

end QG.Scalar.Measurements.Stations
