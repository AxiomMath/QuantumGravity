import QG.Scalar.Measurements.Stations.Recovery.StationTerminalCalibration
import QG.Scalar.Measurements.Stations.Recovery.StationTerminalLimit
import QG.Scalar.Measurements.Stations.Recovery.StationTerminalSplits
import QG.Scalar.Measurements.Stations.Readout.StationIdleDriven
import QG.Scalar.Measurements.Stations.Readout.StationOrdinaryProduct
import QG.Scalar.Measurements.Stations.Writing.StationWriterApart
import QG.Scalar.Measurements.Stations.Readout.StationReaderApart

/-! One sharp comparison space for the physical, ordinary and band products. -/

noncomputable section

open Filter Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Witness Boson Recognition QG.Approximation
open Canonical Canonical.StationSources Canonical.StationFlags Canonical.Stations Fields
open ScalarModel.Stations (Record groupAt probeShape)
open QG.Scalar.Laboratory.NativePilotAdmission
open Barriers (modes)

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {w : Field x}
  {S : History → Tangent} {e : Canonical.Background x} {χ : Test} {hχ : Completion χ}
  {b τ : ℝ} {p : Param} {B : SeedBox e hχ b τ p}

/-- The rapid rate precedes the array. At fixed size, choose the dilation
after the two compact label sets and before any installed table, parameter,
pilot paths or data settings. Use the same solutions at the physical stops
and in both band comparisons. -/
theorem stationTerminalRows {Φ : Geometry.EinsteinFlow c} (hΦ : QG.Scalar.Integration.PilotBounds Φ e S)
    (lines : ∀ D : Set Amp, IsCompact (ampLp '' D) → (∀ f ∈ D, Amplitude f) →
      FlightLines w S B D)
    (hτ : 0 < τ) {Cinv : ℝ}
    (V : ∀ θ ∈ Metric.closedBall p B.r, Canonical.Null.Inverse modes (B.D θ) true Cinv)
    (I : Band) (hI : I.B ≤ 7*b/8)
    (sh : Shear c) (sectors : Sectors x.H) (basis : WhiteBasis)
    (hx : x.θ.boundary = sh.boundary sectors basis)
    {ρ M₀ : ℝ} (hb : 0 < b) (hρ : 0 < ρ) (hM₀ : 0 < M₀)
    (design : PilotSettings.Design) {h₀ : ℝ → ℝ} (hh : probeShape h₀)
    {K C R M : ℝ} (hK : 1 ≤ K) (hC : 1 ≤ C) (hR : 0 ≤ R) (hM : 0 < M)
    (costs : PilotGrazingInstalledCosts)
    {η ζ : ℕ → ℝ} (hη : ∀ N, 0 < η N) (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η)
    (hζ : ∀ N, 0 < ζ N) (ht : rapid atTop (fun N : ℕ => (N:ℝ)) ζ) :
    let P := B.prior hτ V I hI
    StationAngularTransport S P K →
    ∃ δ : ℕ → ℝ, (∀ N, 0 < δ N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ {k : Scale N} (A : Slots P k),
    (A.layout.rows:ℝ) ≤ ρ*N → (k.cols:ℝ)*k.s ≤ ρ*(N:ℝ)^2 →
    ∀ {C₅ : Encoder} (E : Code k C₅) (κ : Fin 6 → ℝ) (bound₀ : ℝ)
      {data pilot : Set Amp},
    IsCompact (ampLp '' data) → (∀ f ∈ data, Amplitude f) →
    IsCompact (ampLp '' pilot) → (∀ f ∈ pilot, Amplitude f) →
    ∀ᶠ L in atTop, ∀ (hL : 0 < L) (T : PilotPlan w P N L C)
      (J : StationAzimuthBasis modes) (q : Finset ℕ),
    (∀ i, Disjoint q (T.bands i).band) → ∀ u : ℝ, 0 < u →
    ∀ he : ∀ i r, T.authorized i r,
    (∀ i, T.K i = κ i * ScalarModel.Stations.frequency N i) →
    T.design = design → T.h₀ = h₀ → T.localizationError ≤ ζ N →
    (∀ i r, FlightPilotAxes T pilot i r) → AuthorizedSwitchTraces T →
    (∀ i r, pairedFlight S T i r) →
    (∀ i r, ∀ {f y p}, T.sites i r = .rim f y p →
      normAmp ((T.arms i r).axis (T.arms i r).start) ≤ R) →
    (∀ i r, ∀ {y p v date E}, T.sites i r = .grazing y p v date E →
      ∀ side, GrazingTensorHigh (E side) (T.K i) costs.high ∧
        GrazingTensorInfrared (E side) (T.K i) costs.infrared) →
    ∀ β : P.box, (∀ i r, returnedBand S T i r β) →
    (∀ i r, ∀ {y p v date E}, T.sites i r = .grazing y p v date E →
      ∀ side s, s ∈ bumpDates v (date side) →
        StationBandFrame (J.space (T.bands i).band univ) N M (η N)
          (pilotBandAxes (S [(P.z β.val,s)]) (E side) (T.K i))) →
    ∃ V₀ : ∀ i r, Fin (T.arms i r).P → ℝ → Unitary x.H x.H,
    (∀ i r, StationPilotPath S T β i r (V₀ i r)) ∧
    ∀ (W : ∀ θ, Writer w S P A E θ L C) (D : Reader w S A T)
      {σ : ℝ} {h : ℝ → ℝ} {ref : Apparatus x} (F : OscFrame w k.Ports)
      (hwidth : let r := k.s*b/((N:ℝ)*k.m)
        r/C ≤ 2*σ ∧ 2*σ ≤ C*r ∧ pulse h σ ∧ 3*σ < P.time)
      (sources : A.layout.Ports → Bool →
        StationPlacement.CompactAxis (P.D β.val) S L (2*σ) σ)
      (hclear : ∀ i s, StationLaunchClearance (sources i s)) (err : ℝ)
      (hc : StationSources.corrected b L err
        (fun i => held S P β L (2*σ) (A.sample β i.1 i.2))
        (fun i => A.layout.selected (fun j => (sources j i.2).axis) i.1) (axis F))
      (Q : ∀ j, Central (w := w) ref (returnedGroup w S (P.z β.val) L (2*σ) F (groupAt k j none)))
      (hscale : ∀ j,
        let scale := (N:ℝ)*k.m/(b*k.s)
        let gap := stationBeforeMean (Q j) - stationAfterMean (Q j)
        scale/C ≤ gap ∧ gap ≤ C*scale)
      (e₀ : ℝ) (he₀ : 0 ≤ e₀)
      (bound : ∀ M r, r ∈ T.records → ∀ i, stationReferenceReaderGap D W M r i ≤ e₀),
    W β = stationCalibratedWriter A E β hL F sh sectors basis hx
      (zero_lt_one.trans_le hC) hwidth sources hclear err hc Q hscale →
    (W β).approximationError ≤ bound₀ → D.approximationError ≤ bound₀ →
    (∀ j v, let f := dilate L⁻¹ ((W β).sources j v).axis
      f ∈ data ∧ FlightZeroMean f) →
    (∀ r ∈ T.records, ∀ i j v, let f := dilate L⁻¹ (D.sources r i j v).axis
      f ∈ data ∧ FlightZeroMean f) →
    StationPulseBounds (W β).h (W β).σ M₀ → StationPulseBounds D.h D.σ M₀ →
    (∀ i, ∀ s ∈ Icc (-(W β).σ) (W β).σ, StationBandFrame (J.space q (stationAzimuthWindow N u i))
      N M (η N) (returnedGroup w S (P.z β.val) L (2*(W β).σ) (W β).T (groupAt k i none) s)) →
    (∀ r ∈ T.records, ∀ i : StationRows.Group k A.layout.rows, ∀ s ∈ Icc (-D.σ) D.σ,
      StationBandFrame (J.space q (stationAzimuthWindow N u i.1)) N M (η N)
        (returnedGroup w S (P.z β.val) L (D.date r i) (D.frame r i) (A.layout.group i) s)) →
    ∃ (Y : Hilbert) (Z : StationSharpRows D W β Y) (z : ℕ → Z.idle.E), Orthonormal ℂ z ∧
      Z.calibrated sh sectors basis hx = stationCalibratedReader D W sh sectors basis hx hL e₀ he₀ bound ∧
      (∀ i, Z.drop i = stationBeforeMean ((W β).quadratic i) - stationAfterMean ((W β).quadratic i)) ∧
      ∀ ε ≥ δ N,
      (∀ mask, StationOrdinaryWord Z.R T he V₀
        (Z.writeDrive sh sectors basis hx) (Z.readBand sh sectors basis hx mask) (3*(W β).σ) ε) ∧
      (∀ mask, StationDataTest Z.R T (Z.writeDrive sh sectors basis hx)
        (Z.readBand sh sectors basis hx mask) (3*(W β).σ) ε) ∧
      ∀ (U : ℝ → Unitary Y Y) (V : Mask → ↥T.records → ℝ → Unitary Y Y),
        StationSolution (fun s => ∑ j, Z.writeDrive sh sectors basis hx j s) 0 U →
        (∀ M r, StationSolution (Z.readerDrive sh sectors basis hx M r.val) T.finish (V M r)) →
        ∀ M, T.disk ∈ M →
        let Rcv := Z.calibrated sh sectors basis hx
        let pilot := fun i r j => V₀ i r j (T.arms i r).stop
        let trial := fun r : ↥T.records =>
          stationOrdinaryTrial Z.R T pilot r.val (V M r P.time) (U (3*(W β).σ))
        ∃ B₀ : ↥T.records → Between k.Message Y,
          (∀ X a b, ⟪a,Canonical.Stations.received Rcv (W β) M X b⟫_ℂ =
            ∑ r, ⟪B₀ r a,Z.R.right.pull (Z.terminalRead sh sectors basis hx r X) (B₀ r b)⟫_ℂ) ∧
          ∃ ξ ≥ (0:ℝ), Fintype.card (↥T.records) * (2*ξ) ≤ ε ∧
            ∀ r a, ‖a‖ = 1 → ‖B₀ r a - trial r (Z.R.pair x.o (Z.encoded a (z 0)))‖ ≤ ξ := by
  intro P hTransport
  obtain ⟨δ,hδ,hRapid,ordinary⟩ := stationOrdinaryProduct_kept P w hΦ sh sectors basis hx
    hb hρ hM₀ design hh hK hC hR hM costs hη hr hζ ht hTransport
  refine ⟨δ,hδ,hRapid,?_⟩
  filter_upwards [ordinary,eventually_gt_atTop (0:ℕ)] with N hOrd hN
  intro k A hRows hCols C₅ E κ bound₀ data pilot hData hValid hPilot hValidPilot
  obtain ⟨records,hRecords⟩ := stationTerminalMenu w P N κ
  obtain ⟨Y₀,Idle,Rest,Y,U,R₀,z,write,read,enter,hz,hSplit⟩ :=
    stationTerminalSplits A E records
  let ξ := δ N / (2*((records.card:ℝ)+1))
  have hξ : 0 < ξ := div_pos (hδ N) (by positivity)
  have hCard : (records.card:ℝ) * (2*ξ) ≤ δ N := by
    have h := (div_mul_cancel₀ (δ N) (by positivity : (2*((records.card:ℝ)+1)) ≠ 0))
    change ξ * (2*((records.card:ℝ)+1)) = δ N at h
    linarith
  have hLimit := stationTerminalLimit hΦ lines hτ V I hI sh sectors basis hx hData hValid
    bound₀ hM₀ hb hK design hh costs hPilot hValidPilot hN (U := A) hC (M := E)
    R₀ write read enter hTransport ξ hξ
  filter_upwards [hLimit] with L hPhysical
  intro hL T J q hq u hu he hCarrier hDesign hShape hLoc hAxes hTr hFlight hRim hBanks β hBand hFrame
  have hrec := hRecords T hCarrier he
  obtain ⟨X,hw,hr',hInput⟩ := hSplit T.records hrec
  obtain ⟨V₀,hPaths,hWord⟩ := hOrd A hRows hCols hL T J q hq u hu he hDesign hShape
    hLoc hFlight hRim hBanks β hBand hFrame
  refine ⟨V₀,hPaths,?_⟩
  intro W D σ h ref F hwidth sources hclear err hc Q hscale e₀ he₀ bound hW hErrW hErrD
    hDataW hDataD hPulseW hPulseD hBandsW hBandsD
  have hc₀ : 0 < C := zero_lt_one.trans_le hC
  let W₀ := stationCalibratedWriter A E β hL F sh sectors basis hx hc₀ hwidth
    sources hclear err hc Q hscale
  let D₀ := stationCalibratedReader D W sh sectors basis hx hL e₀ he₀ bound
  have hApartW := stationCalibratedWriter_apart A E β hL F sh sectors basis hx hc₀ hwidth
    sources hclear err hc Q hscale
  have hApartD := stationCalibratedReader_apart D W sh sectors basis hx hL e₀ he₀ bound
  have hz₀ := hz.norm_eq_one 0
  have hpW := hPulseW
  rw [hW] at hpW hBandsW
  obtain ⟨I₀,I₁,J₀,J₁,hf₀,hf₁,heq₀,heq₁,hWords⟩ := hWord W₀ D₀ hApartW hApartD
    hpW hPulseD hBandsW hBandsD X U R₀ (z 0) hz₀
  let Z := stationSharpCalibration β hL F sh sectors basis hx hc₀ hwidth sources hclear
    err hc Q hscale W D e₀ he₀ bound X U R₀ J₀ J₁ hf₀ hf₁ heq₀ heq₁
  have hDrive := stationSharpCalibration_drive β hL F sh sectors basis hx hc₀ hwidth sources hclear
    err hc Q hscale W D e₀ he₀ bound X U R₀ J₀ J₁ hf₀ hf₁ heq₀ heq₁ hW
  refine ⟨Y,Z,z,hz,rfl,?_,?_⟩
  · intro i
    rw [stationSharpCalibration_drop β hL F sh sectors basis hx hc₀ hwidth sources hclear
      err hc Q hscale W D e₀ he₀ bound X U R₀ J₀ J₁ hf₀ hf₁ heq₀ heq₁ hW i, hW]
    rfl
  intro ε hε
  have hσ : (W β).σ = W₀.σ := congrArg Writer.σ hW
  refine ⟨?_,?_,?_⟩
  · intro mask
    rw [hDrive,hσ]
    obtain ⟨G,H,G₁,H₁,hG,hH,hG₁,hH₁,htest⟩ := (hWords mask).1
    exact ⟨G,H,G₁,H₁,hG,hH,hG₁,hH₁,fun d hd t ht E hE => (htest d hd t ht E hE).trans hε⟩
  · intro mask
    rw [hDrive,hσ]
    intro G H G₁ H₁ hG hH hG₁ hH₁ r t ht B hB
    exact ((hWords mask).2 G H G₁ H₁ hG hH hG₁ hH₁ r t ht B hB).trans hε
  intro G H hG hH mask _ Rcv stopped trial
  obtain ⟨hReader,J',hf',hWriter,hDrive',hEntry⟩ :=
    stationTerminalCalibration β hL F sh sectors basis hx hc₀ hwidth sources hclear
      err hc Q hscale W D e₀ he₀ bound X U R₀ J₀ J₁ hf₀ hf₁ heq₀ heq₁ hW
  let actual := stationTerminalBranch Rcv (W β) R₀ J' J₁ mask
  have hEnter : enter = Z.terminalInput (z 0) := ContinuousLinearMap.ext (hInput Z.writer)
  have hStep (r : ↥T.records) : ∃ φ : ℂ, ‖φ‖ = 1 ∧ ∀ v, ‖v‖ = 1 →
      ‖actual r (Z.terminalInput (z 0) v) - φ • trial r (Z.terminalInput (z 0) v)‖ ≤ ξ := by
    rw [← hEnter]
    rw [hDrive'] at hG
    exact hPhysical hL β (W β) T Rcv r mask J' J₁ hf' hf₁ (by rw [funext hw]; exact hWriter)
      (by rw [funext hr']; exact hReader mask r.val) hErrW hErrD hDataW (hDataD r.val r.property)
      hPulseW hPulseD G (H mask r) hG (hH mask r) V₀ hPaths hDesign hShape hAxes hFlight
      hBanks hTr he
  obtain ⟨B₀,hPull,hError⟩ := stationTerminalColumns (Z.terminalInput (z 0))
    (Canonical.Stations.received Rcv (W β) mask)
    (fun r X => R₀.right.pull (Z.terminalRead sh sectors basis hx r X))
    actual trial (hEntry mask (z 0) hz₀) hStep
  refine ⟨B₀,hPull,ξ,hξ.le,?_,hError⟩
  rw [Fintype.card_coe,hrec]
  exact hCard.trans hε

end QG.Scalar.Measurements.Stations
