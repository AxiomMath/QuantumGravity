import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftChannels
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftVacuum
import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureFlightTiming

/-! Assemble the canonical five-arm flight, with the actual native travelling chart. -/

noncomputable section

open Filter MeasureTheory Set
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
  (S : Split (IncidentComplement x.F (Tested H l E (apertureFlightBand l))) I.other P)
  (J : Split x.H P N) (B : PhysicalSplit arms spare)
  (y : QG.Canonical.Aperture.Optics b l) (hM : 0 < M l)
  (G : ApertureFlightBounds y) (hp : ∀ U v, 0 < deriv (y.coordinate U) v)
  {residual : Split x.H x.H x.H} (T : TravelSplit x l.1 residual) (R : ℝ)
  (respects : T.respects R arms (originalMultiplicity spare S))

include hM in
private theorem radialMode_chart (j : ModeIndex) (g : Wave)
    (hs : Function.support g ⊆ {k | QG.Canonical.Aperture.chartBand l k}) :
    ∀ᵐ k ∂volume, k ∉ travelChart c l.1 → radialMode (c := c) H (M l) j g k = 0 := by
  have hL : 0 < length c (M l) := mul_pos hM (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))
  apply ae_of_all
  intro k hk
  have hnorm : ‖length c (M l) • k‖ = M l * frequency c k := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hL]
    unfold length frequency
    ring
  have hzero : g ‖length c (M l) • k‖ = 0 := by
    by_contra hn
    apply hk
    have hband := hs (show ‖length c (M l) • k‖ ∈ Function.support g from hn)
    change r l.1 * (‖length c (M l) • k‖ / M l) ∈ plateau (r l.1) 16 at hband
    rwa [hnorm, mul_comm (M l) (frequency c k), mul_div_cancel_right₀ _ hM.ne'] at hband
  funext i
  simp [radialMode, dilate, mode, hzero]

include hM in
private theorem travellingWeyl (j : ModeIndex) (g : Wave) (hg : MemLp g 2 volume)
    (hs : Function.support g ⊆ {k | QG.Canonical.Aperture.chartBand l k})
    (hChart : ∀ f : Amp, Amplitude f → (∀ᵐ k ∂volume, k ∉ travelChart c l.1 → f k = 0) →
      (arms 0).pull (unitaryOp (x.F.D f)) = unitaryOp (x.F.D f)) :
    (arms 0).pull (unitaryOp (x.F.D (radialMode (c := c) H (M l) j g))) =
      unitaryOp (x.F.D (radialMode (c := c) H (M l) j g)) :=
  hChart _
    (dilate_valid (mul_pos hM (Real.sqrt_pos.mpr (mul_pos c.gravity c.quantum))) (aperture_mode_valid H j hg))
    (radialMode_chart (c := c) H hM j g hs)

include T respects in
/-- The released flight on the fixed aperture bands. The native
travelling identification refers to the same physical arms and multiplicity. -/
def releasedFlight : Flight H L I y R := by
  let hD := G.measurableBands.1
  let hT := G.measurableBands.2
  let hpos := G.bands.2
  let loss := aperture_lossless_of_positive y (fun U _ => hp U)
  let extra := allAgeOpticalFlight (c := c) H L y hM hD hT hpos hp
  have literalWeyl : ∀ u ∈ QG.Canonical.Horizontal.ages l, ¬ workingAge l u →
      ∀ p : Packet E l (apertureFlightBand l),
      outputWeyl H L y (apertureFlightBand l) {k | QG.Canonical.Aperture.chartBand l k} arms u p.val =
        (List.ofFn fun a => (arms a).pull (unitaryOp (x.F.D (frameRep
          (extra u (column (incidentPoint H) p) a))))).prod :=
    fun u _ _ p => (flightAtPositive_outputWeyl (x := x) (arms := arms) H L y hM
      hD hT hpos (hp (u/M l)) p).symm
  exact {
  releaseBand := apertureFlightBand l
  travelBand := {k | QG.Canonical.Aperture.chartBand l k}
  chart := rfl
  bands := G.bands
  bandMeasurable := G.measurableBands
  opticalThroughOpening := fun u _ => G.fourierDomain u
  releaseGap := apertureFlightGap l
  opticalGap := apertureFlightGap l
  positiveGaps := ⟨G.gapPositive, G.gapPositive⟩
  releaseMargin := fun i _ => G.releaseMargin i
  opticalMargin := G.opticalMargin
  opticalPhaseMargin := fun u _ => G.phaseMargin u
  inputBand := fun i _ => G.inputBand i
  fly := canonicalAllAgeFlight H L I S J B y hM G.measurableBands.1 G.measurableBands.2 G.bands.2 hp
  promptAt := promptWaves y {k | QG.Canonical.Aperture.chartBand l k}
  promptThroughOpening := fun _ _ _ => rfl
  arms := arms
  multiplicity := originalMultiplicity spare S
  disjoint := B.disjoint
  travels := fun j g hg hs => travellingWeyl (x := x) H hM j g hg hs respects.1
  horizontal := canonicalAllAgeHorizontal H L I S J B y hM G.measurableBands.1 G.measurableBands.2 G.bands.2 hp
  inputVacuum := fun p h => canonical_inputVacuum H L I S J B y hM
    G.measurableBands.1 G.measurableBands.2 G.bands.2 loss extra literalWeyl ⟨p,h⟩
  includesVacuum := fun z => ⟨spectatorColumn x.F (Tested H l E (apertureFlightBand l)) S (0,z),
    canonical_includesVacuum H L I S J B y hM G.measurableBands.1 G.measurableBands.2 G.bands.2
      loss extra literalWeyl z⟩
  outputVacuum := canonical_outputVacuum H L I S J B y hM
    G.measurableBands.1 G.measurableBands.2 G.bands.2 loss extra literalWeyl
  passiveVacuum := fun _ hu h hh ho => canonical_passiveVacuum H L I S J B y hM
    G.measurableBands.1 G.measurableBands.2 G.bands.2 loss extra hu h hh ho
  retainsSpare := canonicalAllAge_retainsSpare H L I S J B y hM
    G.measurableBands.1 G.measurableBands.2 G.bands.2 hp
  separate := B.separate S }

end QG.Scalar.Barriers.ApertureCoherentLift
