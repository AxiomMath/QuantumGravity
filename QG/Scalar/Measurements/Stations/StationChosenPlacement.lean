import QG.Scalar.Measurements.Survey.Rim.PilotChosenAccuracy
import QG.Scalar.Measurements.Survey.Estimation.StationOccupiedPlacement
import QG.Scalar.Measurements.Stations.StationPilotSupport

/-! Accuracy and placement for the registered pilot on the same ideal law. -/

noncomputable section

open Filter
open scoped Classical BigOperators

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Boson QG.Canonical QG.Canonical.Stations
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H} {S : History → Tangent}

/-- One choice of cap, second-moment coefficient and rapid error works for
the terminal accuracy and placement conclusions on the registered field. -/
theorem stationChosenPlacement (D : PilotSettings.Design) {a : ℝ} (ha : 0 < a)
    {M m sR sG kR kG : ℝ} (hM : 1 ≤ M) (hm : 0 ≤ m) (hsR : 0 < sR)
    (hsG : 0 < sG) (hkR : 0 ≤ kR) (hkG : 0 ≤ kG) :
    ∃ C₀ ≥ (1:ℝ), ∃ R₀ ≥ (0:ℝ), ∃ δ : ℕ → ℝ,
    (∀ N, 0 < δ N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) δ ∧
    ∀ C ≥ C₀, ∀ᶠ N : ℕ in atTop, ∀ {L : ℝ} {G : PilotPrediction w P N L C} (A : PilotPlanTable G),
    (∀ i : Fin 6, i.val < 2 → ∀ u : ↥G.grid, ∀ β : P.box,
      Flight P A.disk (G.arms i u.val) N C β (A.sites i u)) →
    (∀ i : Fin 6, 2 ≤ i.val → ∀ u : ↥G.grid, ∀ β : P.box, dist β.val u.val.val ≤ a/N →
      Flight P A.disk (G.arms i u.val) N C β (A.sites i u)) →
    let T := A.plan
    ∀ (β : P.box) (V : Sectors x.H), x.F = V.fock c.hbar →
    ∀ (d : Fin 6 → Record → Amp) (he : ∀ i r, T.authorized i r)
      (Q : PilotFitSecants S T) {ε : ℝ}, Calibrated S T ε →
    T.design.rimX = D.rimX → T.h₀ = pilotChosenPulse →
    ∀ {d₀ D₀ sep : ℝ}, PilotChosenBands N C d₀ D₀ sep T.K M →
    (∀ l, (Q.upper l+1)/Q.lower l ≤ m) →
    sR ≤ Q.lower 0 → (∀ l : Fin 3, 0 < l.val → sG * pilotDecay N (-(9/4)) ≤ Q.lower l) →
    (∀ i r, (T.arms i r).sample = pilotRegisterSample ∧ Amplitude (d i r)) →
    (∀ i : Fin 6, i.val < 2 → ∀ r, normAmp (d i r) ≤ kR * pilotDecay N 2) →
    (∀ l : Fin 3, 0 < l.val → ∀ i : Fin 6, i.val/2 = l.val → ∀ r,
      refinementSuccess T β (1/(2*C*M)) l r → normAmp (d i r) ≤ kG *
        (pilotDecay N (-(9/4)) * refinementError T (previousFit l) β r + pilotDecay N 2)) →
    let weight := pilotCyclicWeight (pilotIdealKernel T S β V d he)
    (∀ σ : State x.H, pilotRecordDistance T (T.probability σ) weight ≤ (pilotDecay N 4)^2 →
      Accuracy T β σ) ∧
    ∀ {k : Scale N} {B : Slots P k} (R : Reader w S B T),
    (∀ r ∈ T.records, ∀ j, R.allow r j = true) →
    (∀ r ∈ T.records, refinementError T 2 β r ≤ pilotDecay N (31/8) → ∀ i, R.rowSupported β r i) →
    let dist := fun r : ↥T.records => ‖(T.estimate r.val).val-β.val‖
    let good := fun r : ↥T.records => dist r ≤ pilotDecay N (31/8) ∧ ¬R.vetoed five r.val
    (∀ r : ↥T.records, 0 ≤ weight r.val) ∧ (∑ r : ↥T.records, weight r.val) = 1 ∧
    (∑ r : ↥T.records, weight r.val * (if good r then 0 else 1)) ≤ δ N ∧
    (∑ r : ↥T.records, weight r.val * (dist r)^2) ≤ R₀*(pilotDecay N 4)^2 ∧
    ∀ M : Mask, ∀ σ : State x.H,
      R.placementLoss β M σ ≤ δ N + pilotRecordDistance T (T.probability σ) weight := by
  obtain ⟨C₀, hC₀, B₀, B₁, B₂, hB, hAccuracy⟩ :=
    pilotChosenAccuracy_rimX (w := w) (P := P) D hM hm hsR hsG hkR hkG
  obtain ⟨δ, hδ, hRapid, hPlacement⟩ :=
    stationOccupiedPlacement (w := w) (P := P) (S := S) B₀ B₁ B₂ hB
  refine ⟨C₀, hC₀, B₂ 2, (hB 2 (by decide)).2.2, δ, hδ, hRapid, ?_⟩
  intro C hC
  filter_upwards [hAccuracy C hC, hPlacement, stationPilotSupport (w := w) (P := P) (S := S) ha]
    with N hAccuracyN hPlacementN hSupportN
  intro L G A hRim hGrazing T β V hF d he Q ε hCal hRimX hPulse d₀ D₀ sep hBands
    hMesh hLowerR hLowerG hSample hRimImpulse hGrazingImpulse weight
  obtain ⟨hMoments, hAcc⟩ := hAccuracyN T S β V hF d he Q hCal hRimX hPulse hBands
    hMesh hLowerR hLowerG hSample hRimImpulse hGrazingImpulse
  refine ⟨hAcc, ?_⟩
  intro k B R hAllow hRows
  exact hPlacementN T R β (pilotIdealKernel T S β V d he) hMoments
    (fun r hr h₀ h₁ _ => hSupportN A hRim hGrazing R hAllow β r hr h₀ h₁) hRows

end QG.Scalar.Measurements.Stations
