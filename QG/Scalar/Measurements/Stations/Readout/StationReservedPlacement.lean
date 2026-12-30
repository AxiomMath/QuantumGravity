import QG.Scalar.Measurements.Stations.Readout.StationRowPlacement

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.ScalarModel.Shares QG.Canonical.Stations QG.Canonical.StationPlacement Set Metric
open QG.ScalarModel.Stations (Record)
open QG.Canonical.StationRows (Group)
open QG.Scalar.Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false

/-- The reserved centre, date, and pulse width supply the spare timing
margin needed to fit the reader on a nearby actual member. -/
theorem SeedBox.station_reservedPlacement {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ C₀ : ℝ} {p : Param} {H : Harmonics}
    (B : SeedBox e hχ b τ p) (E : StationaryEnergy c)
    (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius) (hτ : 0 < τ)
    (V : ∀ θ ∈ closedBall p B.r, Canonical.Null.Inverse H (B.D θ) true C₀)
    (I : Band) (hI : I.B ≤ 7*b/8) :
    let P := B.prior hτ V I hI
    ∃ A > (0:ℝ), ∀ {w : Field x} {N m : ℕ} {k : Scale N} {L C a d η : ℝ}
      (T : PilotPlan w P N L C) (cell : Fin m → Cell),
      StationReservedGeometry T cell a d η → 0 < N → a+2 < C/2 →
      6*(k.s:ℝ)^2/(N:ℝ)^2 ≤ min 1 d →
      ∀ (r : Record), r ∈ T.records → ∀ (i : Group k m) (u t σ : ℝ),
      let D := P.D (T.estimate r).val
      StationReservedCentre D (cell i.2.2) u →
      t = date D u - C*b/(2*(N:ℝ)) + stationRowOffset (stationReaderWidth k b) i →
      2*σ = stationReaderWidth k b →
      ∀ β : P.box, ‖(T.estimate r).val-β.val‖ ≤ A/N →
      QG.Canonical.StationPlacement.Window (P.D β.val) (cell i.2.2) (C*b/N) t σ ∧
      ∀ K : Footprint,
        fits D D.domain (hits D (cell i.2.2)) (P.disks i.2.1) (C*b/N-b/N)
          (Icc (t-σ) (t+σ)) K →
        fits (P.D β.val) P.collar (hits (P.D β.val) (cell i.2.2)) (P.disks i.2.1)
          (C*b/N) (Icc (t-σ) (t+σ)) K := by
  intro P
  obtain ⟨A, hA, hPlacement⟩ := B.station_rowPlacement E hLift hRadius hτ V I hI
  refine ⟨A, hA, ?_⟩
  intro w N m k L C a d η T cell G hN hRoom hSmall r hr i u t σ D hCentre hDate hPulse β hAcc
  have hb : 0 < b := B.spans.1
  let Δ := b/(N:ℝ)
  let off := stationRowOffset (stationReaderWidth k b) i
  have hΔ : 0 < Δ := div_pos hb (Nat.cast_pos.mpr hN)
  have hWidthPos := stationReaderWidth_pos k hb hN
  have hσ : 0 ≤ σ := by linarith only [hPulse, hWidthPos]
  have hBudget := (stationRowWidth_budget k hb hN hSmall).1
  have hOff := stationRowOffset_le (stationReaderWidth k b) hWidthPos.le i
  have hOff₀ : 0 ≤ off := hOff.1
  have hOffWidth : off + stationReaderWidth k b ≤ 5*(k.s:ℝ)*stationReaderWidth k b := hOff.2
  have hOffσ : off+σ ≤ Δ := by
    change 5*(k.s:ℝ)*stationReaderWidth k b ≤ Δ at hBudget
    linarith only [hOffWidth, hBudget, hPulse, hσ]
  have hσΔ : σ ≤ Δ := by linarith only [hOff₀, hOffσ]
  have hRoomΔ := mul_le_mul_of_nonneg_right hRoom.le hΔ.le
  have hSchedule : t = date D u - (C/2)*Δ + off := by
    rw [hDate]
    dsimp only [Δ, off]
    ring
  have hLen : (cell i.2.2).upper - (cell i.2.2).lower ≤ C*Δ :=
    (G.length i.2.2).trans (mul_le_mul_of_nonneg_right
      (show a ≤ C by linarith only [G.nonnegative, hRoom]) hΔ.le)
  have hTiming (v : ℝ) (hv : v ∈ hits D (cell i.2.2)) :
      t+σ+Δ ≤ date D v ∧ date D v-(t-σ) ≤ C*Δ-Δ := by
    have hDist := G.distortion r hr i.2.2 u hCentre v hv
    change |date D v - date D u| ≤ a*Δ at hDist
    obtain ⟨hLo, hHi⟩ := abs_le.mp hDist
    rw [hSchedule]
    exact ⟨by linarith only [hLo, hOffσ, hRoomΔ],
      by linarith only [hHi, hσΔ, hOff₀, hRoomΔ]⟩
  obtain ⟨hWindow, hFootprints⟩ := hPlacement (T.estimate r) β (cell i.2.2) (G.inLayer i.2.2)
    (width := C*Δ) hN hAcc hLen hTiming
  simpa only [Δ, mul_div_assoc] using And.intro hWindow (hFootprints i.2.1)

end QG.Scalar.Measurements.Stations
