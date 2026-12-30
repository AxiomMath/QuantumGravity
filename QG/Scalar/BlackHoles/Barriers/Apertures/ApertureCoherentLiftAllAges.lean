import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftCanonical
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftPositive

/-! The positive aperture coordinate supplies the canonical flight through the opening. -/

noncomputable section

open Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Boson
open QG.Canonical.ReleasedColumn
open scoped Classical

namespace QG.Scalar.Barriers.ApertureCoherentLift

variable {c : Constants} {x : Realized c} {P N : Hilbert}
  {F : Barrier} {E : QG.Canonical.Aperture.Family F} {l : Tag}
  {s : Schedule} {b : QG.Canonical.Aperture.Travel E s}
  {arms : Fin 5 → Channel x.H x.H} {spare : Channel x.H P}
  (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
  {e : ℝ} {U : FourCurrents x e (centre l)} (I : BandIdentification H L U)
  {D T : Set ℝ}
  (S : Split (IncidentComplement x.F (Tested H l E D)) I.other P)
  (J : Split x.H P N) (B : PhysicalSplit arms spare)
  (y : QG.Canonical.Aperture.Optics b l) (hM : 0 < M l)
  (hD : MeasurableSet D) (hT : MeasurableSet T) (hpos : T ⊆ Ioi (0 : ℝ))
  (hp : ∀ U v, 0 < deriv (y.coordinate U) v)

/-- The age-indexed optical isometries from the same positive aperture coordinate. -/
def allAgeOpticalFlight (u : ℝ) : Tested H l E D →ₗᵢ[ℂ] FiveArms :=
  flightAtPositive (c := c) H L y hM hD hT hpos (hp (u/M l))

/-- The physical flight derived using one positive aperture coordinate at all ages. -/
def canonicalAllAgeFlight (u : ℝ) : Iso I.carrier x.H :=
  canonicalFlight H L I S J B y hM hD hT hpos
    (aperture_lossless_of_positive y fun U _ => hp U)
    (allAgeOpticalFlight (c := c) H L y hM hD hT hpos hp) u

/-- The exact canonical horizontal field through the opening. Positivity at
all normalized ages is supplied for the explicit optics by `aperture_travel_explicit_timing`. -/
def canonicalAllAgeHorizontal :
    QG.Canonical.Horizontal.Lift (QG.Canonical.Horizontal.ages l)
      (canonicalAllAgeFlight H L I S J B y hM hD hT hpos hp)
      (inputWeyl H I) (outputWeyl H L y D T arms) (incidentPackets l E D) :=
  canonicalHorizontal H L I S J B y hM hD hT hpos
    (aperture_lossless_of_positive y fun U _ => hp U)
    (allAgeOpticalFlight (c := c) H L y hM hD hT hpos hp)
    (fun u _ _ p => (flightAtPositive_outputWeyl (x := x) (arms := arms)
      H L y hM hD hT hpos (hp (u/M l)) p).symm)

end QG.Scalar.Barriers.ApertureCoherentLift
