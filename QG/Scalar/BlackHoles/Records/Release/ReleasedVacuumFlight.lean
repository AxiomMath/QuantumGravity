import QG.Scalar.BlackHoles.Barriers.Apertures.ApertureCoherentLiftFrozen

/-! Comparing the installed and proposed flights before optical activation. -/

noncomputable section

open QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null
open QG.Canonical.ReleasedColumn
open scoped Classical

namespace QG.Scalar.Records

variable {c : Constants} {x : Realized c}
  {F : Barrier} {E : QG.Canonical.Aperture.Family F} {l : Tag}
  {s : Schedule} {b : QG.Canonical.Aperture.Travel E s}
  {y y' : QG.Canonical.Aperture.Optics b l}
  {H : Harmonics} {L : QG.Canonical.BH.Labelled E l} {R e : ℝ}
  {U : FourCurrents x e (centre l)} {I : BandIdentification H L U}

/-- Before the aperture step activates, the full time wave is transmitted and
the loss arm is zero for every choice of aperture optics. -/
theorem releasedOptics_beforeActivation (y : QG.Canonical.Aperture.Optics b l)
    {t : ℝ} (ht : t / (M l) ^ (3 / 2 : ℝ) ≤ 1) (g : Wave) (v : ℝ) :
    QG.Canonical.Aperture.optics y t g v = (g v, 0) := by
  have hη := y.smooth.2.2.2.2.1 _ ht
  have hCoord : y.coordinate t = id := by
    funext q
    simp [QG.Canonical.Aperture.Optics.coordinate, hη]
  simp [QG.Canonical.Aperture.optics, hη, hCoord]

private theorem optics_eq_beforeActivation {u : ℝ}
    (hu : (u / M l) / (M l) ^ (3 / 2 : ℝ) ≤ 1) (g : Wave) :
    QG.Canonical.Aperture.optics y (u / M l) g =
      QG.Canonical.Aperture.optics y' (u / M l) g :=
  funext fun v => (releasedOptics_beforeActivation y hu g v).trans
    (releasedOptics_beforeActivation y' hu g v).symm

/-- The two prompt wave families agree on their common canonical travelling
chart throughout the registered ages before the aperture step activates. -/
theorem releasedFlight_promptAt_eq_beforeActivation (G : Flight H L I y R)
    (G' : Flight H L I y' R) {u : ℝ} (hu : u ∈ QG.Canonical.Horizontal.ages l)
    (hEarly : (u / M l) / (M l) ^ (3 / 2 : ℝ) ≤ 1) (g : Wave) :
    G.promptAt u g = G'.promptAt u g := by
  rw [G.promptThroughOpening u hu, G'.promptThroughOpening u hu, G.chart, G'.chart]
  unfold promptWaves
  rw [optics_eq_beforeActivation hEarly (QG.Canonical.OpticalFourier.synthesis g)]

/-- The installed cyclic Weyl packet family determines the passive map once
the proposed map sends its seed to the installed anchor. -/
theorem releasedFlight_fly_eq_of_packetAgreement (G : Flight H L I y R)
    (G' : Flight H L I y' R) {u : ℝ} (hu : u ∈ QG.Canonical.Horizontal.ages l)
    (hBand : G.releaseBand = G'.releaseBand)
    (hAnchor : ∀ v, G'.fly u (G.horizontal.seed v) = G.horizontal.anchor v)
    (hWeyl : ∀ p ∈ incidentPackets l E G.releaseBand,
      outputWeyl H L y G.releaseBand G.travelBand G.arms u p =
        outputWeyl H L y' G'.releaseBand G'.travelBand G'.arms u p) :
    G.fly u = G'.fly u := by
  apply G.horizontal.unique hu hAnchor
  intro p hp v
  have hp' : p ∈ incidentPackets l E G'.releaseBand := hBand ▸ hp
  rw [hWeyl p hp]
  exact G'.horizontal.transport u hu p hp' v

/-- Shared release band and arm channels give identical passive packet
transport before the aperture step activates. -/
theorem releasedFlight_outputWeyl_eq_beforeActivation (G : Flight H L I y R)
    (G' : Flight H L I y' R) {u : ℝ} (hEarly : (u / M l) / (M l) ^ (3 / 2 : ℝ) ≤ 1)
    (hBand : G.releaseBand = G'.releaseBand) (hArms : G.arms = G'.arms)
    (p : ModeIndex × Wave) :
    outputWeyl H L y G.releaseBand G.travelBand G.arms u p =
      outputWeyl H L y' G'.releaseBand G'.travelBand G'.arms u p := by
  unfold outputWeyl
  rw [hBand, hArms, G.chart, G'.chart]
  have hOpt : QG.Canonical.Aperture.optics y (u / M l)
      (QG.Canonical.OpticalFourier.synthesis (frequencyCut G'.releaseBand (releaseWave L u p.2))) =
      QG.Canonical.Aperture.optics y' (u / M l)
        (QG.Canonical.OpticalFourier.synthesis (frequencyCut G'.releaseBand (releaseWave L u p.2))) :=
    optics_eq_beforeActivation hEarly _
  simp only [flightWaves, hOpt]

variable {g : Wave} {r : Recoil x R l}

/-- A comparison of the two pre-prompt outputs on the actual analysed input
suffices if the arms and the inserted prompt waves agree. -/
theorem releasedRow_vacuum_of_promptAgreement (A : Row H L U y g r)
    (G : Flight H L A.band y' R) (u : ℝ)
    (hArms : A.flight.arms = G.arms)
    (hPrompt : A.flight.promptAt u ((Real.sqrt (M l * total l * prompt l)) • g) =
      G.promptAt u ((Real.sqrt (M l * total l * prompt l)) • g))
    (hFlight : A.flight.fly u (A.band.enter (U.analyse x.o)) =
      G.fly u (A.band.enter (U.analyse x.o))) :
    r.Φ u = A.phase u • G.applyPrompt g u x.o := by
  rw [A.vacuumColumn u]
  unfold Flight.applyPrompt Flight.applyConverted
  dsimp only
  rw [hArms, hPrompt, hFlight]

/-- For the installed recoil the only column comparison needed before
activation is the passive flight on the same actual analysed incident vector. -/
theorem releasedRow_vacuum_beforeActivation (A : Row H L U y g r)
    (G : Flight H L A.band y' R) {u : ℝ} (hu : u ∈ QG.Canonical.Horizontal.ages l)
    (hEarly : (u / M l) / (M l) ^ (3 / 2 : ℝ) ≤ 1)
    (hArms : A.flight.arms = G.arms)
    (hFlight : A.flight.fly u (A.band.enter (U.analyse x.o)) =
      G.fly u (A.band.enter (U.analyse x.o))) :
    r.Φ u = A.phase u • G.applyPrompt g u x.o :=
  releasedRow_vacuum_of_promptAgreement A G u hArms
    (releasedFlight_promptAt_eq_beforeActivation A.flight G hu hEarly _) hFlight

/-- On the registered early ages the two flights' actual input columns
agree if the new flight fixes the installed seed-to-anchor map and both
flights use the same incident band and physical arm channels. -/
theorem releasedRow_vacuum_beforeActivation_of_anchor (A : Row H L U y g r)
    (G : Flight H L A.band y' R) {u : ℝ} (hu : u ∈ QG.Canonical.Horizontal.ages l)
    (hEarly : (u / M l) / (M l) ^ (3 / 2 : ℝ) ≤ 1)
    (hBand : A.flight.releaseBand = G.releaseBand) (hArms : A.flight.arms = G.arms)
    (hAnchor : ∀ v, G.fly u (A.flight.horizontal.seed v) = A.flight.horizontal.anchor v) :
    r.Φ u = A.phase u • G.applyPrompt g u x.o := by
  have hFly := releasedFlight_fly_eq_of_packetAgreement A.flight G hu hBand hAnchor
    (fun p _ => releasedFlight_outputWeyl_eq_beforeActivation A.flight G hEarly hBand hArms p)
  exact releasedRow_vacuum_beforeActivation A G hu hEarly hArms
    (congrArg (fun f : Iso A.band.carrier x.H => f (A.band.enter (U.analyse x.o))) hFly)

/-- In particular age zero lies in the registered domain, without any
assumption on the sign of the opening date. -/
theorem releasedRow_vacuum_atZero (A : Row H L U y g r)
    (G : Flight H L A.band y' R) (hArms : A.flight.arms = G.arms)
    (hFlight : A.flight.fly 0 (A.band.enter (U.analyse x.o)) =
      G.fly 0 (A.band.enter (U.analyse x.o))) :
    r.Φ 0 = A.phase 0 • G.applyPrompt g 0 x.o :=
  releasedRow_vacuum_beforeActivation A G (Or.inr Set.left_mem_uIcc)
    (by simp) hArms hFlight

end QG.Scalar.Records
