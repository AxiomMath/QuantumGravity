import QG.Scalar.Measurements.Survey.Rim.StationPilotCap
import QG.Scalar.Measurements.Stations.Readout.StationReservedScale

/-! The registered writer, reader and pilot prices under a single cap. -/

noncomputable section

open scoped ENNReal

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Canonical Canonical.Stations Canonical.StationSources
  Recognition Witness Spectral QG.Scalar.Laboratory.NativePilotAdmission

set_option autoImplicit false
set_option maxHeartbeats 1800000

open private rimWindow_variation_data from QG.Scalar.Measurements.Survey.Apparatus.PilotRimVariation

/-- The fixed widths and actual pulse profiles give the three prices
at any cap past the common threshold for the matched packets. -/
theorem stationPrices_registered {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test} {P : Prior e χ b H}
    {S : History → Tangent} {F : Geometry.EinsteinFlow c}
    (hF : QG.Scalar.Integration.PilotBounds F e S) (hb : 0 < b)
    (Z : PilotSettings.Design) {B : ℝ} (hB : ∀ t, |Z.saturation t| ≤ B)
    (costs : Fin 6 → PilotGrazingInstalledCosts) (O U κ : Fin 6 → ℝ)
    (hO : ∀ i, 0 ≤ O i) (hU : ∀ i, 0 ≤ U i) (hκ₀ : ∀ i, 0 ≤ κ i)
    {R M : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M) :
    ∃ C₀ ≥ (1:ℝ), ∀ C ≥ C₀, ∀ {N : ℕ} {L : ℝ} {k : Scale N} {A : Slots P k}
      {T : PilotPlan w P N L C} {C₅ : Encoder} {E : Code k C₅} {β : P.box}
      (W : Writer w S P A E β L C) (D : Reader w S A T),
    0 < L → 0 < N → W.field.mean x.D.energy ≠ ⊤ →
    (L / C ≤ stateMean W.field x.D.energy ∧ stateMean W.field x.D.energy ≤ C * L) →
    (∃ (ι : Type) (Y : HilbertBasis ι ℂ W.lab.equipment.E) (p : ι → ℝ),
      Countable ι ∧ Diagonal W.lab.A Y p) →
    (∃ (ι : Type) (Y : HilbertBasis ι ℂ D.lab.equipment.E) (p : ι → ℝ),
      Countable ι ∧ Diagonal D.lab.A Y p) →
    (∀ t z, W.flagIncoming.spectrum.bounded (forward c.hbar t) z = z) →
    (∀ t z, D.flagIncoming.spectrum.bounded (forward c.hbar t) z = z) →
    (A.layout.rows : ℝ) ≤ R * N → (k.cols : ℝ) * k.s ≤ R * (N : ℝ) ^ 2 →
    W.σ = stationWriterWidth k b/2 → D.σ = stationReaderWidth k b/2 →
    (∀ j, (W.battery j).incomingEnergy ≤ R * N * k.m / (k.s * b)) →
    (∀ i, (D.battery i).incomingEnergy ≤ R * N * k.cols / b) →
    StationPulseBounds W.h W.σ M → StationPulseBounds D.h D.σ M →
    T.h₀ = pilotChosenPulse → T.design = stationPilotDesign Z O hO C →
    (∀ i, T.K i = κ i * ScalarModel.Stations.frequency N i) →
    (∀ i : Fin 6, i.val < 2 → ∀ r, stationRimOffset (T.arms i r) pilotChosenPulse_train (T.design.offset i)) →
    (∀ i (r : NativePilot.Prefix T i), T.authorized i r.val →
      ∀ {y p : ℝ → Space3} {u : ℝ → ℝ} {date : Bool → ℝ} {E : Bool → BumpFrame w},
      T.sites i r.val = .grazing y p u date E →
      (∀ side, ∃ (d ε : ℝ) (rawBand : Annulus) (ι : Type) (G : ι → TT),
        PilotGrazingInstalledBank (costs i) N C L (T.K i) d (C*(T.arms i r.val).P)
          ε T.localizationError (y (date side)) (p (date side)) rawBand (T.bands i) G (E side)) ∧
      (∃ f : Amp, Amplitude f ∧ normAmp f ≤ U i ∧
        ∀ side t, t ∈ bumpDates u (date side) → (E side).coefficients t =
          grazingTransportedCoefficients S T i r.val (E side) f t)) →
    T.total ∧ W.price ∧ ReceiverCost D W ∧ ∀ ρ, ∃ σ, Reduced (atPilot T W) ρ σ ∧
      PilotPrice T σ (stateMean W.field x.D.energy) := by
  obtain ⟨jetSize,jetRate,_,_,jets⟩ :=
    pilotGrazing_registeredBudgetJets (w := w) hF costs U hU
  obtain ⟨C₀,hC₀,cap⟩ := stationPilotCap (w := w) (P := P) Z O jetSize jetRate U κ hO R M B
  refine ⟨C₀,hC₀,?_⟩
  intro C hC N L k A T C₅ E β W D hL hN hBlankFinite hBlank hWriterBasis hReaderBasis
    hWriterIdle hReaderIdle hRows hCols hWriterWidth hReaderWidth hWriterLevel hReaderLevel
    hWriterPulse hReaderPulse hPulse hDesign hFrequency hRim hPackets
  obtain ⟨writerIndex,writerBasis,writerPrice,hWriterCountable,writerDiagonal⟩ := hWriterBasis
  obtain ⟨readerIndex,readerBasis,readerPrice,hReaderCountable,readerDiagonal⟩ := hReaderBasis
  let _ : Countable writerIndex := hWriterCountable
  let _ : Countable readerIndex := hReaderCountable
  obtain ⟨_,_,writeWidth,readWidth⟩ := stationReserved_price_widths k hb hN hR
  rw [← hWriterWidth] at writeWidth
  rw [← hReaderWidth] at readWidth
  have hSaturation : ∀ t, |T.design.saturation t| ≤ B := by
    simpa only [hDesign, stationPilotDesign] using hB
  have hCarrier (i : Fin 6) (hi : 2 ≤ i.val) : T.K i ≤ κ i * (N:ℝ) ^ (9/4:ℝ) := by
    rw [hFrequency, ScalarModel.Stations.frequency, ite_eq_right (not_lt_of_ge hi)]
  obtain ⟨hOffset,hSlope,hGrazing⟩ := jets T hL
  refine stationPrices_of_allowance W D writerBasis writerDiagonal readerBasis readerDiagonal
    hWriterIdle hReaderIdle hL hb hN hBlankFinite hBlank (zero_lt_one.trans_le hR) hM
    hRows hCols writeWidth readWidth hWriterLevel hReaderLevel hWriterPulse hReaderPulse
    (fun i => pilotChosenPulse_train.offsetProfile (T.design.offset i)) hSaturation
    (fun i => 2 * (jetSize i * U i) * Real.sqrt C)
    (fun i => 2 * (jetRate i * U i) * Real.sqrt C)
    κ hOffset hSlope hκ₀ hCarrier (cap C hC T hPulse hDesign) ?_ (hGrazing hPackets)
  intro i r _ f y p site
  exact stationRimOffset.toProfile hL (hRim i (rimWindow_variation_data i r.val site).1 r.val)

end QG.Scalar.Measurements.Stations
