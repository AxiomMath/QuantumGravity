import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftIncidentMaps
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftHorizontal
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftPacketScaling
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftCyclic

/-! The canonical flight consumer. Extra opening ages retain their explicit optical supplier. -/

noncomputable section

open Filter MeasureTheory Set
open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.BH QG.Boson
open QG.Canonical.ReleasedColumn
open scoped Classical InnerProductSpace

namespace QG.Scalar.Barriers.ApertureCoherentLift

open private fock_displacement_congr from QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftHorizontal

set_option maxHeartbeats 200000
set_option synthInstance.maxHeartbeats 100000

variable {c : Constants} {x : Realized c} {P N : Hilbert}
  {F : Barrier} {E : QG.Canonical.Aperture.Family F} {l : Tag}
  {s : Schedule} {b : QG.Canonical.Aperture.Travel E s}
  {arms : Fin 5 → Channel x.H x.H} {spare : Channel x.H P}
  (H : Harmonics) (L : QG.Canonical.BH.Labelled E l)
  {e : ℝ} {U : FourCurrents x e (centre l)} (I : BandIdentification H L U)
  {D T : Set ℝ}

variable (S : Split (IncidentComplement x.F (Tested H l E D)) I.other P)
  (J : Split x.H P N) (B : PhysicalSplit arms spare)
  (y : QG.Canonical.Aperture.Optics b l) (hM : 0 < M l)
  (hD : MeasurableSet D) (hT : MeasurableSet T) (hpos : T ⊆ Ioi (0 : ℝ))
  (hy : QG.Canonical.Aperture.lossless y)

/-- Use the checked optical isometry on the working interval and a supplied extension at other ages. -/
def flightAt (extra : ℝ → Tested H l E D →ₗᵢ[ℂ] FiveArms) (u : ℝ) :
    Tested H l E D →ₗᵢ[ℂ] FiveArms :=
  if hu : workingAge l u then flight (c := c) H L y hM hD hT hpos hy hu else extra u

/-- The physical five-arm flight on the whole original incident carrier. -/
def canonicalFlight (extra : ℝ → Tested H l E D →ₗᵢ[ℂ] FiveArms) (u : ℝ) : Iso I.carrier x.H :=
  physicalFlight x.F B J (incidentEquiv x.F (Tested H l E D) I.split S J)
    (flightAt (c := c) H L y hM hD hT hpos hy extra u)

private theorem canonical_inputWeyl (p : ModeIndex × Wave) (hp : p ∈ incidentPackets l E D)
    (v : I.carrier.E) :
    incidentEquiv x.F (Tested H l E D) I.split S J (inputWeyl H I p v) =
      sectorWeyl x.F J (incidentLabel H p)
        (incidentEquiv x.F (Tested H l E D) I.split S J v) := by
  let q : Packet E l D := ⟨p, hp⟩
  let f : Tested H l E D := column (incidentPoint H) q
  have hf := aperture_mode_valid H p.1
    ((hp.2.1.1 0).continuous.memLp_of_hasCompactSupport hp.2.1.2.1)
  have hD' : x.F.D (frameRep (f : OneParticle)) = x.F.D (mode H p.1 p.2) :=
    fock_displacement_congr x.F (rep_valid (f : OneParticle)) hf (frameRep_ampLp hf)
  simp only [incidentLabel, dite_eq_left hp, inputWeyl]
  rw [← hD']
  exact incidentEquiv_weyl x.F (Tested H l E D) I.split S J f v

/-- The physical spectator channel retains the original unused multiplicity when
its pull is the original factor action in the enlarged spectator. -/
theorem canonical_retainsSpare (multiplicity : Channel x.H I.other)
    (hm : ∀ C, multiplicity.pull C = spare.pull (S.right.pull C))
    (extra : ℝ → Tested H l E D →ₗᵢ[ℂ] FiveArms) (u : ℝ) (C : Op I.other) (v : I.carrier.E) :
    multiplicity.pull C (canonicalFlight H L I S J B y hM hD hT hpos hy extra u v) =
      canonicalFlight H L I S J B y hM hD hT hpos hy extra u (I.split.right.pull C v) := by
  rw [hm]
  exact physical_retainsSpare x.F B J (incidentEquiv x.F (Tested H l E D) I.split S J)
    (flightAt (c := c) H L y hM hD hT hpos hy extra u) (S.right.pull C) (I.split.right.pull C)
    (incidentEquiv_spare x.F (Tested H l E D) I.split S J C) v

/-- The canonical horizontal field on all prescribed ages. Outside the working
interval, the one-particle flight must realize the literal optical Weyl operators. -/
def canonicalHorizontal (extra : ℝ → Tested H l E D →ₗᵢ[ℂ] FiveArms)
    (hExtra : ∀ u ∈ QG.Canonical.Horizontal.ages l, ¬ workingAge l u →
      ∀ p : Packet E l D,
      outputWeyl H L y D T arms u p.val =
        (List.ofFn fun a => (arms a).pull (unitaryOp (x.F.D (frameRep
          (extra u (column (incidentPoint H) p) a))))).prod) :
    QG.Canonical.Horizontal.Lift (QG.Canonical.Horizontal.ages l)
      (canonicalFlight H L I S J B y hM hD hT hpos hy extra)
      (inputWeyl H I) (outputWeyl H L y D T arms) (incidentPackets l E D) := by
  apply horizontal x.F B J (QG.Canonical.Horizontal.ages l) (incidentPackets l E D)
    (incidentLabel H) (incidentEquiv x.F (Tested H l E D) I.split S J)
    (flightAt (c := c) H L y hM hD hT hpos hy extra) (inputWeyl H I) (outputWeyl H L y D T arms)
    (canonical_inputWeyl H L I S J) ?_ ?_
  · intro u hu p hp
    let q : Packet E l D := ⟨p, hp⟩
    simp only [incidentLabel, dite_eq_left hp, flightAt]
    by_cases hw : workingAge l u
    · simp only [dite_eq_left hw]
      exact (flight_outputWeyl (x := x) (arms := arms) H L y hM hD hT hpos hy hw q).symm
    · simp only [dite_eq_right hw]
      exact hExtra u hu hw q
  · simpa only [sectorSeed_eq_column] using
      physicalCyclic x.F J (incidentLabel H) (incidentEquiv x.F (Tested H l E D) I.split S J)
        (inputWeyl H I) (canonical_inputWeyl H L I S J)
        (incidentLabel_total (E := E) (l := l) (D := D) H)
        (incidentLabel_saturation H)

/-- The physical flight has the canonical passive-vacuum matrix entries
on the whole original input carrier at every checked working age. -/
theorem canonical_passiveVacuum (extra : ℝ → Tested H l E D →ₗᵢ[ℂ] FiveArms)
    {u : ℝ} (hu : workingAge l u) (h : Fin 5 → Amp) (hh : ∀ a, Amplitude (h a))
    (ho : ∀ j g, spin j ∈ (E.design (total l)).list → positiveBand g → tsupport g ⊆ D →
      (∑ a, pairAmp (armMode (c := c) H j l (flightWaves L y D T u g) a) (h a)) = 0)
    (v w : I.carrier.E) :
    ⟪canonicalFlight H L I S J B y hM hD hT hpos hy extra u v,
      (List.ofFn fun a => (arms a).pull (unitaryOp (x.F.D (h a)))).prod
        (canonicalFlight H L I S J B y hM hD hT hpos hy extra u w)⟫_ℂ =
      (Real.exp (-(∑ a, normAmp (h a)^2)/2) : ℂ) * ⟪v,w⟫_ℂ := by
  let enter := incidentEquiv x.F (Tested H l E D) I.split S J
  have hp := flight_passiveVacuum B J H L y hM hD hT hpos hy hu h hh ho (enter v) (enter w)
  rw [enter.inner_map_map] at hp
  simpa only [canonicalFlight, flightAt, dite_eq_left hu, physicalFlight, LinearIsometry.coe_comp, Function.comp_apply,
    LinearIsometryEquiv.coe_toLinearIsometry] using hp

end QG.Scalar.Barriers.ApertureCoherentLift
