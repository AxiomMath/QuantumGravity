import QG.Scalar.Measurements.Stations.StationRegisteredPrices
import QG.Scalar.Measurements.Stations.Optics.StationEntrancePrice
import QG.Scalar.Measurements.Stations.Optics.StationLaunchSum
import QG.Scalar.Measurements.Stations.Writing.StationCalibratedWriter
import QG.Scalar.Measurements.Stations.Readout.StationCalibratedReader

/-! Registered prices for the installed calibrated equipment. -/

noncomputable section

open Filter
open scoped Classical ENNReal

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson
open QG.Canonical QG.Canonical.Stations QG.Canonical.StationFlags
open QG.Canonical.StationSources (BumpFrame Annulus bumpDates)
open QG.Witness QG.Spectral QG.Scalar.Laboratory.NativePilotAdmission
open QG.ScalarModel.Stations (groupAt Record)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

/-- The entrance and the registered prices hold at a common cap for the
calibrated writer and reader on the supplied geometry. -/
theorem stationPrices_calibrated {c : Constants} {x : Realized c} {w : Field x}
    {e : Canonical.Background x} {H : Harmonics} {b : ℝ} {χ : Test} {p : Param} {τ : ℝ} {hχ : Completion χ} {G : SeedBox e hχ b τ p}
    {S : History → Tangent} {F : Geometry.EinsteinFlow c}
    (hF : QG.Scalar.Integration.PilotBounds F e S) (hb : 0 < b)
    (Z : PilotSettings.Design) {B : ℝ} (hB : ∀ t, |Z.saturation t| ≤ B)
    (costs : Fin 6 → PilotGrazingInstalledCosts) (O U κ : Fin 6 → ℝ)
    (hO : ∀ i, 0 ≤ O i) (hU : ∀ i, 0 ≤ U i) (hκ₀ : ∀ i, 0 ≤ κ i)
    {R M : ℝ} (hR : 1 ≤ R) (hM : 0 ≤ M)
    {c₀ : ℝ} (ent : G.EntrancePrices w c₀) (hτ : 0 < τ)
    {Cinv : ℝ} (V : ∀ θ ∈ Metric.closedBall p G.r, Canonical.Null.Inverse H (G.D θ) true Cinv)
    (I : Band) (hI : I.B ≤ 7*b/8) (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis) :
    let P := G.prior hτ V I hI
    ∃ C₀ ≥ (1:ℝ), ∀ᶠ L in atTop, ∀ C ≥ C₀, ∀ {N : ℕ} {k : Scale N} {A : Slots P k}
      {T : PilotPlan w P N L C} {C₅ : Encoder} {E : Code k C₅} {β : P.box}
      (W : ∀ θ, Writer w S P A E θ L C) (D₀ : Reader w S A T)
      {σ : ℝ} {h : ℝ → ℝ} {ref : Apparatus x} (hL : 0 < L)
      (F₀ : OscFrame w k.Ports) (hC : 0 < C)
    (hwidth : let r := k.s*b/((N:ℝ)*k.m)
      r/C ≤ 2*σ ∧ 2*σ ≤ C*r ∧ pulse h σ ∧ 3*σ < P.time)
    (sources : A.layout.Ports → Bool →
      StationPlacement.CompactAxis (P.D β.val) S L (2*σ) σ)
    (hclear : ∀ i s, StationLaunchClearance (sources i s)) (η : ℝ)
    (hc : StationSources.corrected b L η
      (fun i => held S P β L (2*σ) (A.sample β i.1 i.2))
      (fun i => A.layout.selected (fun j => (sources j i.2).axis) i.1) (axis F₀))
    (Q : ∀ j, Central (w := w) ref (returnedGroup w S (P.z β.val) L (2*σ) F₀ (groupAt k j none)))
    (hscale : ∀ j,
      let scale := (N:ℝ)*k.m/(b*k.s)
      let gap := stationBeforeMean (Q j) - stationAfterMean (Q j)
      scale/C ≤ gap ∧ gap ≤ C*scale)
    (e₀ : ℝ) (he₀ : 0 ≤ e₀)
    (bound : ∀ M r, r ∈ T.records → ∀ i, stationReferenceReaderGap D₀ W M r i ≤ e₀),
    W β = stationCalibratedWriter A E β hL F₀ sh sectors basis hx hC hwidth sources hclear η hc Q hscale →
    let D := stationCalibratedReader D₀ W sh sectors basis hx hL e₀ he₀ bound
    0 < N → (A.layout.rows : ℝ) ≤ R * N → (k.cols : ℝ) * k.s ≤ R * (N : ℝ) ^ 2 →
    σ = stationWriterWidth k b/2 → D₀.σ = stationReaderWidth k b/2 →
    (∀ i, stationBeforeMean (Q i) - stationAfterMean (Q i) ≤ R*N*k.m/(k.s*b)) →
    e₀ ≤ R*N*k.cols/b →
    StationPulseBounds h σ M → StationPulseBounds D₀.h D₀.σ M →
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
    T.total ∧ (W β).price ∧ ReceiverCost D (W β) ∧ ∀ ρ, ∃ σ, Reduced (atPilot T (W β)) ρ σ ∧
      PilotPrice T σ (stateMean (W β).field x.D.energy) := by
  let P := G.prior hτ V I hI
  obtain ⟨Creg, hCreg, registered⟩ :=
    stationPrices_registered (w := w) (P := P) hF hb Z hB costs O U κ hO hU hκ₀ hR hM
  refine ⟨max Creg c₀, hCreg.trans (le_max_left _ _), ?_⟩
  filter_upwards [ent.writer] with L entrancePrice
  intro C hCap N k A T C₅ E β W D₀ σ h ref hL F₀ hC hwidth sources hclear η hc Q hscale
    e₀ he₀ bound hWriter D hN hRows hCols hWriterWidth hReaderWidth hWriterLevel hReaderLevel
    hWriterPulse hReaderPulse hPulse hDesign hFrequency hRim hPackets
  have hEntrance := entrancePrice β.val β.property C ((le_max_right _ _).trans hCap)
  have hBlank : (W β).field = stationEntranceBlank w (G.z β.val) L := by
    rw [hWriter]
    rfl
  have hFinite : (W β).field.mean x.D.energy ≠ ⊤ := by
    rw [hBlank]
    exact hEntrance.1
  have hPrice : L / C ≤ stateMean (W β).field x.D.energy ∧
      stateMean (W β).field x.D.energy ≤ C * L := by
    rw [hBlank]
    exact hEntrance.2
  have hReaderGeometry :=
    stationCalibratedReader_geometry D₀ W sh sectors basis hx hL e₀ he₀ bound
  have hGap (j : Fin k.s) : 0 ≤ stationBeforeMean (Q j) - stationAfterMean (Q j) :=
    (show 0 ≤ (N : ℝ) * k.m / (b * k.s) / C by positivity).trans (hscale j).1
  let writerCharge := writerBatteryData (fun j => stationBeforeMean (Q j) - stationAfterMean (Q j)) hGap
  let readerCharge := readerBatteryData T.records e₀ he₀ (stationReferenceReaderGap D₀ W) bound
  refine registered C ((le_max_left _ _).trans hCap) (W β) D hL hN hFinite hPrice
    ?_ ?_ ?_ ?_ hRows hCols ?_ ?_ ?_ ?_ ?_ ?_ hPulse hDesign hFrequency hRim hPackets
  · rw [hWriter]
    exact ⟨_, stationEquipmentBasis k.Ports (Key k) (Fin k.s) Unit,
      fun p => c.hbar / L * stationEquipmentLevel writerCharge (stationWriterFlagKey k) p,
      inferInstance, stationBattery_diagonal (ι := k.Ports) x writerCharge (stationWriterFlagKey k) hL⟩
  · exact ⟨_, stationEquipmentBasis A.layout.Ports A.layout.Keys
      (StationRows.Group k A.layout.rows) (StationReaderSlot T.records),
      fun p => c.hbar / L * stationEquipmentLevel readerCharge (stationReaderFlagKey A.layout) p,
      inferInstance,
      stationBattery_diagonal (ι := A.layout.Ports) x readerCharge (stationReaderFlagKey A.layout) hL⟩
  · rw [hWriter]
    exact stationBatteryIncoming_idle (ι := k.Ports) x writerCharge (stationWriterFlagKey k) hL
  · exact stationBatteryIncoming_idle (ι := A.layout.Ports) x readerCharge (stationReaderFlagKey A.layout) hL
  · rw [hWriter]
    exact hWriterWidth
  · exact hReaderGeometry.1.trans hReaderWidth
  · intro j
    rw [hWriter]
    exact hWriterLevel j
  · intro i
    exact (stationCalibratedReader_incoming D₀ W sh sectors basis hx hL e₀ he₀ bound i).trans_le hReaderLevel
  · rw [hWriter]
    exact hWriterPulse
  · rw [show D.σ = D₀.σ from hReaderGeometry.1, show D.h = D₀.h from hReaderGeometry.2.1]
    exact hReaderPulse

end QG.Scalar.Measurements.Stations
