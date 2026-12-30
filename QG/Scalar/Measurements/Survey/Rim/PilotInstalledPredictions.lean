import QG.Scalar.Measurements.Survey.Rim.PilotChosenPlan
import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingForcedPath
import QG.Scalar.Measurements.Stations.StationPilotPackets

/-! Endpoint packets and rates at the predictions of the installed table. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Metric Set QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Boson.Labels QG.Canonical
open Canonical.Stations Canonical.StationSources Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingFlightInsertions QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Scalar.Barriers (modes)
open ScalarModel.Stations (Record frequency levels)
open scoped Classical

set_option autoImplicit false

set_option maxHeartbeats 4000000

/-- The forced path used by the grid row supplies both endpoint rates at
every record of the chosen plan. -/
theorem pilotInstalledPredictions {c : Constants} {x : Realized c}
    {e : Canonical.Background x} {F : Geometry.EinsteinFlow c} {S : History → Tangent}
    (hF : QG.Scalar.Integration.PilotBounds F e S) {τ : ℝ} (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param} (B : SeedBox e hχ b τ center),
    (∀ θ ∈ closedBall center B.r, xNorm 6 (energyData c (B.z θ)) < cap) →
    ∀ {C₀ : ℝ} (V : ∀ θ ∈ closedBall center B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
      {I : Band} (hI : I.B ≤ 7*b/8),
    let P := B.prior hτ V I hI
    let seed := fun q => energyData c (seedLabel c χ q)
    ∀ (cost : Fin 6 → PilotGrazingInstalledCosts) {M : ℝ}, 1 ≤ M →
    ∃ A ≥ M, ∀ {w : Field x} {N : ℕ} {L C R err ξ t₀ low high H : ℝ}
      {κ : Fin 6 → ℝ} {D : PilotSettings.Design} {disk : Fin 5}
      {dates : PilotChosenSchedule D κ N t₀ C}
      {Z : PilotChosenBands N C low high 2 (fun i => κ i * frequency N i) H}
      (rim : P.box) (rows : (i : Fin 6) → (u : ↥(pilotGrid N rim)) →
        PilotChosenGridArm w L dates Z disk ξ i u.val)
      (ht : t₀ < P.time) (hξ : 0 ≤ ξ),
    0 < L → 0 < N → R ≤ C → err ≤ ξ →
    let K := fun i => κ i * frequency N i
    (∀ i, 1 ≤ K i) →
    ∀ (y p : P.box → ℝ → Space3),
    ∀ (f : Fin 6 → P.box → Amp) (v force : Fin 6 → P.box → ℝ → Amp),
    (∀ i : Fin 6, i.val < 2 → ∀ u : ↥(pilotGrid N rim), ∃ a Y q, (rows i u).site = .rim a Y q) →
    (∀ i : Fin 6, 2 ≤ i.val → ∀ u : ↥(pilotGrid N rim),
      let θ := u.val
      let Y := y θ
      let q := fun t => K i • p θ t
      let pulse := D.endBump N i
      let date := pilotChosenGrazingDate t₀ i
      PilotGrazingForcedPath F (seed θ.val) N b t₀ R M (f i θ) (v i θ) (force i θ) ∧
      ∃ (E : Bool → BumpFrame w) (dilation width : ℝ) (rawBand : Annulus),
        (rows i u).site = .grazing Y q pulse date E ∧
        (∀ side, ∃ (ι : Type) (G : ι → TT),
          PilotGrazingInstalledBank (cost i) N C L (K i) dilation
            (C*levels N i (K i)) width err (Y (date side)) (q (date side)) rawBand (Z.bands i) G (E side) ∧
          (E side).coefficients = pilotGrazingFlightCoefficients S θ (E side) (K i) (f i θ)) ∧
        (∀ side t, t ∈ bumpDates pulse (date side) →
          ∃ a : Fin (E side).n → Bool → ℝ,
            normAmp (v i θ t - grazingEnergySynthesis (E side) (K i) a) ≤ M*pilotDecay N 6)) →
    let T := (pilotChosenPlanTable S rim rows ht hξ).plan
    StationPilotPackets S T cost R A ∧ (∀ i r, pairedFlight S T i r) ∧
    ∀ i : Fin 6, 2 ≤ i.val → ∀ r : Record,
      let θ := T.predict i r
      let pulse := D.endBump N i
      let date := pilotChosenGrazingDate t₀ i
      SmoothEnergy (f i θ) ∧ normAmp (f i θ) ≤ A*pilotDecay N (-(9/8)) ∧
      ∃ E : Bool → BumpFrame w,
        T.sites i r = .grazing (y θ) (fun t => K i • p θ t) pulse date E ∧
        ∀ side t, t ∈ bumpDates pulse (date side) →
          let a := grazingEnergySynthesis (E side) (K i) ((E side).coefficients t)
          normAmp a ≤ A*pilotDecay N (-(9/8)) ∧
          normAmp (a - energyFlight F (seed θ.val) 0 t (f i θ)) ≤ A*pilotDecay N 6 := by
  obtain ⟨cap, hCap, installed⟩ := pilotGrazingInstalledRates hF hτ
  refine ⟨cap, hCap, ?_⟩
  intro χ hχ b center B hSmall C₀ V I hI P seed cost M hM
  obtain ⟨A, hA, rates⟩ := installed B hSmall V hI cost hM
  refine ⟨A, hA, ?_⟩
  intro w N L C R err ξ t₀ low high H κ D disk dates Z rim rows ht hξ hL hN hRC hErr
    K hK y p f v force rimRows grazingRows T
  let table := pilotChosenPlanTable S rim rows ht hξ
  let predicted (i : Fin 6) (r : Record) : ↥(pilotGrid N rim) :=
    (pilotChosenPrediction S rim rows).predictedGridPoint i r
  let pulse (i : Fin 6) := D.endBump N i
  let date (i : Fin 6) := pilotChosenGrazingDate t₀ i
  have hRim (i : Fin 6) (hi : i.val < 2) (r : Record) :
      ∃ a Y q, T.sites i r = .rim a Y q :=
    rimRows i hi (predicted i r)
  have path (i : Fin 6) (hi : 2 ≤ i.val) (r : Record) :=
    (grazingRows i hi (predicted i r)).1
  have endpoints (i : Fin 6) (hi : 2 ≤ i.val) (r : Record) :=
    (grazingRows i hi (predicted i r)).2
  choose E dilation width rawBand gridSite endpointBanks approx using endpoints
  have site (i : Fin 6) (hi : 2 ≤ i.val) (r : Record) :
      T.sites i r = .grazing (y (T.predict i r)) (fun t => K i • p (T.predict i r) t)
        (pulse i) (date i) (E i hi r) :=
    gridSite i hi r
  have supplied (i : Fin 6) (hi : 2 ≤ i.val) (r : Record) (side : Bool) :=
    endpointBanks i hi r side
  choose ι G bank coeff using supplied
  have hTime : t₀ ≤ τ := ht.le.trans (B.pilotGrazing_priorTime hτ V hI)
  have recordRates (i : Fin 6) (hi : 2 ≤ i.val) (r : Record) :=
    rates T i r hL hN (hK i) (site i hi r)
      (dilation := dilation i hi r) (width := width i hi r) (rawBand := rawBand i hi r)
      (ι := ι i hi r) (G := G i hi r) hErr (fun side => by
        have hLevels : (T.arms i r).P = levels N i (K i) := table.plan_arm_levels i r
        rw [hLevels]
        exact bank i hi r side)
      hRC (path i hi r).core (path i hi r).energy (path i hi r).amplitude
      (path i hi r).inverse (path i hi r).inverseBound (path i hi r).weighted
      (path i hi r).weightedBound (fun side t _ => congrFun (coeff i hi r side) t)
      dates.finish_lt hTime (path i hi r).smooth (path i hi r).forceSmooth
      (path i hi r).continuous (path i hi r).equation (path i hi r).initial (path i hi r).residual
      (approx i hi r)
  refine ⟨?_, ?_, ?_⟩
  · intro i r Y q u d frame hSite
    by_cases hi : 2 ≤ i.val
    · have hSame := (site i hi r).symm.trans hSite
      injection hSame with hY hq hu hd hFrame
      subst Y q u d frame
      exact (recordRates i hi r).2.2
    · obtain ⟨a, Y₀, q₀, hSiteRim⟩ := hRim i (Nat.lt_of_not_ge hi) r
      cases hSiteRim.symm.trans hSite
  · intro i r
    by_cases hi : 2 ≤ i.val
    · exact (recordRates i hi r).1
    · obtain ⟨a, Y, q, hSite⟩ := hRim i (Nat.lt_of_not_ge hi) r
      simp only [pairedFlight, hSite]
  · intro i hi r θ u d
    have hEnergy := (path i hi r).energy.trans
      (mul_le_mul_of_nonneg_right hA (pilotDecay_pos hN _).le)
    exact ⟨(path i hi r).core.1, hEnergy, E i hi r, site i hi r, (recordRates i hi r).2.1⟩

end QG.Scalar.Measurements.Stations
