import QG.Scalar.Measurements.Survey.Rim.PilotInstalledGrids
import QG.Scalar.Measurements.Survey.Rim.PilotScheduledCalibration
import QG.Scalar.Measurements.Stations.StationPilotPackets
import QG.Scalar.Fields.Flight.Instruments.FlightPilotReference

/-! Six grid rows on each disk, with their geometric, spectral and statistical estimates. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Metric Set MeasureTheory ScalarModel ScalarModel.Null ScalarModel.Shares Boson Canonical
open Canonical.Stations Canonical.PilotSettings Canonical.StationSources
open QG.Scalar.Laboratory.NativePilotAdmission Fields
open Barriers (modes)
open ScalarModel.Stations (frequency)
open scoped Classical InnerProductSpace Interval Topology

set_option autoImplicit false
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}

/-- The data aperture is already fixed. The choice of carriers, offsets and
fit constants precedes the common installation cap. The compact set of
physical axes precedes both the dilation and the choice of disk. -/
def StationLaunchPilots (w : Field x) (S : History → Tangent) (P : Prior e χ b modes)
    (J : SeedPilotAnnulus B) (K l U : ℝ) : Prop :=
  let χrim : ContDiffBump (0 : Space3) :=
    ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
  ∃ (D : Design) (κ O : Fin 6 → ℝ) (hO : ∀ i, 0 ≤ O i), (∀ i, 0 < κ i) ∧
  ∃ (cost : Fin 6 → PilotGrazingInstalledCosts) (R R₁ a H m sR sG : ℝ),
    0 ≤ R ∧ 0 ≤ R₁ ∧ 0 < a ∧ 1 ≤ H ∧ 0 ≤ m ∧ 0 < sR ∧ 0 < sG ∧
    (∀ t, |D.saturation t| ≤ D.saturationRadius+1) ∧
    2*(K*R)^2*(∫ t in (0:ℝ)..1, |pilotChosenPulse t|) ≤ D.saturationRadius-1 ∧
  ∃ C₀ ≥ (1:ℝ), ∀ C ≥ C₀, ∃ ε ζ : ℕ → ℝ,
    Tendsto ε atTop (𝓝 0) ∧ ∃ hζ : ∀ N, 0 < ζ N, rapid atTop (fun N : ℕ => (N:ℝ)) ζ ∧
    ∀ᶠ N : ℕ in atTop,
    ∃ (t₀ : ℝ) (ht : t₀ < P.time) (low high : ℝ), low ≤ l ∧ U ≤ high ∧
    ∃ (A : PilotChosenSchedule (stationPilotDesign D O hO C) κ N t₀ C)
      (Z : PilotChosenBands N C low high 2 (fun i => κ i * frequency N i) H),
      A.finish ≤ b/24 ∧ (∀ k : Scale N, Adequate k C → 3*(stationWriterWidth k b/2) ≤ A.ready) ∧
    ∃ axes : Set Amp, IsCompact (ampLp '' axes) ∧ (∀ g ∈ axes, Amplitude g) ∧
    ∀ L > (0:ℝ), ∀ disk : Fin 5, ∃ (rim : P.box)
      (rows : (i : Fin 6) → (u : ↥(pilotGrid N rim)) → PilotChosenGridArm w L A Z disk (ζ N) i u.val),
      (∀ i : Fin 6, i.val < 2 → ∀ u β, Flight P disk (rows i u).arm N C β (rows i u).site) ∧
      (∀ i : Fin 6, 2 ≤ i.val → ∀ (u : ↥(pilotGrid N rim)) (β : P.box), dist β.val u.val.val ≤ a/N →
        Flight P disk (rows i u).arm N C β (rows i u).site) ∧
      let T := (pilotChosenPlanTable S rim rows ht (hζ N).le).plan
      (∀ i r, FlightPilotAxes T axes i r) ∧
      (∀ i r, ∀ {f y p}, T.sites i r = .rim f y p →
        normAmp ((T.arms i r).axis (T.arms i r).start) ≤ R) ∧
      (∀ i : Fin 6, i.val < 2 → ∀ r,
        ∃ y p : Space3, J.lo ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ ‖p‖ = T.K i ∧ ⟪y,p⟫_ℝ = 0 ∧
          ∃ (hr : 0 < D.depth/(8*(N:ℝ)))
            (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y (D.depth/(8*(N:ℝ))),
              χrim.rOut < ‖q‖),
            T.sites i r = .rim (pilotRimNormalize (pilotRimTensor χrim y p hr (T.K i) hAnn)) y p) ∧
      StationPilotPackets S T cost R R₁ ∧
      Calibrated S T (ε N) ∧
      ∃ sec : PilotFitSecants S T, (∀ i, (sec.upper i+1)/sec.lower i ≤ m) ∧
        sR ≤ sec.lower 0 ∧ ∀ i : Fin 3, 0 < i.val → sG * pilotDecay N (-(9/4)) ≤ sec.lower i

end QG.Scalar.Measurements.Stations
