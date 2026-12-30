import QG.Scalar.Measurements.Stations.Readout.StationReservedPlacement
import QG.Scalar.Measurements.Survey.Estimation.PilotRefinementFits
import QG.Scalar.Measurements.Survey.Estimation.PilotRiskRates

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.Stations QG.Canonical.StationPlacement Set Metric Filter
open QG.ScalarModel.Stations (Record)
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)
open scoped Topology

set_option autoImplicit false

/-- The terminal refinement rate places every row on the actual member
once the scheduled footprint fits with the reserved clearance. -/
theorem SeedBox.station_readerSupport {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ C₀ : ℝ} {p : Param} {H : Harmonics}
    (B : SeedBox e hχ b τ p) (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) (hτ : 0 < τ)
    (V : ∀ θ ∈ closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true C₀)
    (I : Band) (hI : I.B ≤ 7*b/8) :
    let P := B.prior hτ V I hI
    ∀ {w : Field x} {S : History → Tangent} {C : ℝ},
    ∀ᶠ N : ℕ in atTop, ∀ {k : Scale N} {L a d η : ℝ} {T : PilotPlan w P N L C}
      {A : Slots P k} (D : Reader w S A T),
      StationReservedGeometry T D.cell a d η → a+2 < C/2 →
      6*(k.s:ℝ)^2/(N:ℝ)^2 ≤ min 1 d →
      (∀ r ∈ T.records, ∀ i, ∃ u : ℝ,
        let X := P.D (T.estimate r).val
        StationReservedCentre X (D.cell i.2.2) u ∧
        D.date r i = date X u - C*b/(2*(N:ℝ)) + stationRowOffset (stationReaderWidth k b) i) →
      2*D.σ = stationReaderWidth k b →
      (∀ r ∈ T.records, ∀ i j s,
        let X := P.D (T.estimate r).val
        fits X X.domain (hits X (D.cell i.2.2)) (P.disks i.2.1) (C*b/N-b/N)
          (Icc (D.date r i-D.σ) (D.date r i+D.σ)) (D.sources r i j s).footprint) →
      ∀ β : P.box, ∀ r ∈ T.records, refinementError T 2 β r ≤ pilotDecay N (31/8) →
      ∀ i, D.rowSupported β r i := by
  intro P w S C
  obtain ⟨A₀, hA₀, hPlacement⟩ := B.station_reservedPlacement E hLift hRadius hτ V I hI
  have hLimit : Tendsto (fun N : ℕ => pilotDecay N (23/8)) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 23/8)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop (0:ℕ), hLimit.eventually_le_const hA₀] with N hN hSmall
  intro k L a d η T A D hGeometry hRoom hScale hDates hPulse hFits β r hr hError i
  have hClose : ‖(T.estimate r).val-β.val‖ ≤ A₀/(N:ℝ) := calc
    _ ≤ pilotDecay N (31/8) := hError
    _ = pilotDecay N (23/8)*pilotDecay N 1 := by rw [pilotDecay_mul hN]; norm_num
    _ ≤ A₀*pilotDecay N 1 := mul_le_mul_of_nonneg_right hSmall (pilotDecay_pos hN 1).le
    _ = _ := by
      rw [show pilotDecay N 1 = (N:ℝ)⁻¹ by simp [pilotDecay, Real.rpow_neg (Nat.cast_nonneg N)]]
      exact (div_eq_mul_inv _ _).symm
  obtain ⟨u, hCentre, hDate⟩ := hDates r hr i
  obtain ⟨hWindow, hClearance⟩ := hPlacement T D.cell hGeometry hN hRoom hScale
    r hr i u (D.date r i) D.σ hCentre hDate hPulse β hClose
  exact ⟨hWindow, fun j s => hClearance _ (hFits r hr i j s)⟩

end QG.Scalar.Measurements.Stations
