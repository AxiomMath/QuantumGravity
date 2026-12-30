import QG.Scalar.Measurements.Stations.StationPilotPackets
import QG.Scalar.Measurements.Survey.Estimation.StationForceInstalled
import QG.Scalar.Measurements.Stations.StationChosenPlacement
import QG.Scalar.Measurements.Stations.Recovery.StationRecoveryRate
import QG.Scalar.Measurements.Survey.Rim.PilotRimGridImpulse

/-! The single ordinary record estimate and the exceptional, moment and
placement tests of the actual causal table, at a cap fixed before the scale. -/

noncomputable section

open Filter Set MeasureTheory
open scoped Classical Interval InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null ScalarModel.Shares Boson Canonical Canonical.Stations Canonical.StationSources
open ScalarModel.Stations (Record frequency gridScale)
open QG.Scalar.Laboratory.NativePilotAdmission
open Barriers (modes)
open private station_rapid_add from QG.Scalar.Measurements.Stations.Recovery.StationRecoveryRate

set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false

variable {c : Constants} {x : Realized c} {e : Canonical.Background x} {S : History → Tangent}
    {F : Geometry.EinsteinFlow c}

/-- Choose the geometric smallness before the box, the moment constant
before the common cap and the errors before the installed pilot. -/
theorem stationChosenLaw (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
    (hS : Canonical.Linearizes e S) {τ : ℝ} (hτ : 0 < τ) :
    ∃ d > (0:ℝ), ∀ {χ : Test} {hχ : Completion χ} {p₀ : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p₀), (∀ θ ∈ Metric.closedBall p₀ B.r, xNorm 6 (energyData c (B.z θ)) < d) →
    ∀ {Cinv : ℝ} (V : ∀ θ ∈ Metric.closedBall p₀ B.r, Canonical.Null.Inverse modes (B.D θ) true Cinv)
      (I : Band) (hI : I.B ≤ 7*b/8) (J : SeedPilotAnnulus B)
      (D : PilotSettings.Design) (κ O : Fin 6 → ℝ) (hO : ∀ i, 0 ≤ O i), (∀ i, 0 < κ i) →
    let P := B.prior hτ V I hI
    let χrim : ContDiffBump (0 : Space3) :=
      ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
    ∀ (cost : Fin 6 → PilotGrazingInstalledCosts) {K R M a H m sR sG : ℝ},
      StationAngularTransport S P K → 1 ≤ K → 0 ≤ R → 0 ≤ M → 0 < a →
      1 ≤ H → 0 ≤ m → 0 < sR → 0 < sG →
    2*(K*R)^2*(∫ t in (0:ℝ)..1, |pilotChosenPulse t|) ≤ D.saturationRadius-1 →
    ∃ C₀ ≥ (1:ℝ), ∃ R₀ ≥ (0:ℝ), ∀ C ≥ C₀, ∃ δ : ℕ → ℝ,
    (∀ N, 0 < δ N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) δ ∧
    ∀ᶠ N : ℕ in atTop, ∀ {L : ℝ} {G : PilotPrediction w P N L C} (A : PilotPlanTable G), 0 < L →
    (∀ i : Fin 6, i.val < 2 → ∀ u : ↥G.grid, ∀ β : P.box,
      Flight P A.disk (G.arms i u.val) N C β (A.sites i u)) →
    (∀ i : Fin 6, 2 ≤ i.val → ∀ u : ↥G.grid, ∀ β : P.box, dist β.val u.val.val ≤ a/N →
      Flight P A.disk (G.arms i u.val) N C β (A.sites i u)) →
    let T := A.plan
    T.design = stationPilotDesign D O hO C → T.h₀ = pilotChosenPulse → 0 < T.ready →
    (∀ i, T.K i = κ i * frequency N i) → (∀ i r, (T.arms i r).sample = pilotRegisterSample) →
    ∀ {d₀ D₀ sep : ℝ}, PilotChosenBands N C d₀ D₀ sep T.K H →
    ∀ (Q : PilotFitSecants S T) {ε : ℝ}, Calibrated S T ε →
    (∀ l, (Q.upper l+1)/Q.lower l ≤ m) →
    sR ≤ Q.lower 0 → (∀ l : Fin 3, 0 < l.val → sG * pilotDecay N (-(9/4)) ≤ Q.lower l) →
    (∀ i r, ∀ {f y p}, T.sites i r = .rim f y p →
      normAmp ((T.arms i r).axis (T.arms i r).start) ≤ R) →
    (∀ i : Fin 6, i.val < 2 → ∀ r,
      ∃ y p : Space3, J.lo ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ ‖p‖ = T.K i ∧ ⟪y,p⟫_ℝ = 0 ∧
        ∃ (hr : 0 < D.depth/(8*(N:ℝ)))
          (hAnn : ∀ q ∈ grazingDilatedSupport (Metric.closedBall (0 : Space3) 1) y (D.depth/(8*(N:ℝ))),
            χrim.rOut < ‖q‖),
          T.sites i r = .rim (pilotRimNormalize (pilotRimTensor χrim y p hr (T.K i) hAnn)) y p) →
    StationPilotPackets S T cost R M →
    (∀ i r, pairedFlight S T i r) ∧
    ∀ (β : P.box) (sectors : Sectors x.H), x.F = sectors.fock c.hbar →
    ∀ (V₀ : ∀ i r, Fin (T.arms i r).P → ℝ → Unitary x.H x.H),
    (∀ i r, StationPilotPath S T β i r (V₀ i r)) →
    let pilot := fun i r j => V₀ i r j (T.arms i r).stop
    ∃ prob : Record → ℝ,
    pilotRecordDistance T prob (pilotCyclicWeight (pilotOrdinaryKernel T pilot A.plan_authorized)) ≤ δ N ∧
    (∀ σ : State x.H, pilotRecordDistance T (T.probability σ) prob ≤ (pilotDecay N 4)^2 →
      Accuracy T β σ) ∧
    ∀ {k : Scale N} {B₀ : Slots P k} (D₀ : Reader w S B₀ T),
    (∀ r ∈ T.records, ∀ j, D₀.allow r j = true) →
    (∀ r ∈ T.records, refinementError T 2 β r ≤ pilotDecay N (31/8) → ∀ i, D₀.rowSupported β r i) →
    let dist := fun r : ↥T.records => ‖(T.estimate r.val).val-β.val‖
    let good := fun r : ↥T.records => dist r ≤ pilotDecay N (31/8) ∧ ¬D₀.vetoed five r.val
    (∀ r : ↥T.records, 0 ≤ prob r.val) ∧ (∑ r : ↥T.records, prob r.val) = 1 ∧
    (∑ r : ↥T.records, prob r.val * (if good r then 0 else 1)) ≤ δ N ∧
    (∑ r : ↥T.records, prob r.val * (dist r)^2) ≤ R₀*(pilotDecay N 4)^2 ∧
    ∀ M : Mask, ∀ σ : State x.H,
      D₀.placementLoss β M σ ≤ δ N + pilotRecordDistance T (T.probability σ) prob := by
  obtain ⟨d,hd,rim⟩ := pilotRimGridImpulse_rimX w hF hτ
  refine ⟨min d (stationVaryCap hF hS hτ),lt_min hd (stationVaryCap_pos hF hS hτ),?_⟩
  intro χ hχ p₀ b B hSize Cinv V I hI J D κ O hO hκ P χrim cost K R M a H m sR sG
    transport hK hR hM ha hH hm hsR hsG hSat
  obtain ⟨kR,hkR,hRim⟩ := rim B (fun θ hθ => (lt_min_iff.mp (hSize θ hθ)).1) V I hI J D κ hκ
  obtain ⟨kG,hkG,hGrazing⟩ := pilotGrazingImpulse_rate (w := w) hF hS hτ B
    (fun θ hθ => (lt_min_iff.mp (hSize θ hθ)).2) M hM
  obtain ⟨C₁,hC₁,R₀,hR₀,η,hη,hFast,hPlace⟩ :=
    stationChosenPlacement (w := w) (P := P) (S := S) D ha hH hm hsR hsG (zero_le_one.trans hkR) hkG
  obtain ⟨C₂,_,force⟩ := transport.forceFamily (w := w) hF hK hR (stationPilotSpectra cost)
    (stationPilotDesign D O hO) pilotChosenPulse (fun _ => hSat)
  refine ⟨max (max C₁ C₂) kR,hC₁.trans ((le_max_left ..).trans (le_max_left ..)),R₀,hR₀,?_⟩
  intro C hCap
  obtain ⟨h₁₂,hC⟩ := max_le_iff.mp hCap
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp h₁₂
  obtain ⟨ζ,hζ,hRapid,hForce⟩ := force C h₂
  refine ⟨fun N => η N + ζ N,fun N => add_pos (hη N) (hζ N),
    station_rapid_add (N := id) hFast hRapid,?_⟩
  filter_upwards [hPlace C h₁,hRim C hC,hForce] with N place hRimN hForceN
  intro L G A hL hFlight hFlight' T hDesign hPulse hReady hCarrier hSamples d₀ D₀ sep hBands Q ε
    calibrated hMesh hLo hLo' hNorm hSite packets
  obtain ⟨hPaired,hLaw⟩ := hForceN T hL hDesign hPulse hNorm packets.force
  refine ⟨hPaired,?_⟩
  intro β sectors hFock V₀ hPath pilot
  obtain ⟨hAmp,hDist⟩ := hLaw β sectors hFock A.plan_authorized V₀ hPath
  let f := fun i r => stationForceDisplacement S P β (T.arms i r) (T.arms i r).stop
  have hX : T.design.rimX = D.rimX := by rw [hDesign]; rfl
  have rimBound (i : Fin 6) (hi : i.val < 2) (r : Record) : normAmp (f i r) ≤ kR * pilotDecay N 2 := by
    obtain ⟨y,p,hy,hy',hp,ht,hr,hAnn,hs⟩ := hSite i hi r
    have hImpulse := hRimN T hX hPulse hReady i hi (hCarrier i) r y p hy hy' hp ht hr hAnn hs β
    have hPower : (gridScale N)^48 = pilotDecay N 2 := by
      rw [pilotRimCancellation_gridScale_pow,pilotDecay,Real.rpow_neg (Nat.cast_nonneg N),Real.rpow_two]
    rw [hPower] at hImpulse
    exact (hAmp i r).2 _ hImpulse
  have grazingBound := hGrazing V I hI T G A.plan_matches hPaired (by
    intro i _ r y p u date E hs
    obtain ⟨_,v,hv,_,hw,hSize',hPath'⟩ := packets i r hs
    exact ⟨v,hv,hw,hSize',fun side s ht => (hPath' side s ht).2⟩) β
  obtain ⟨hAccuracy,hWeights⟩ := place A hFlight hFlight' β sectors hFock f A.plan_authorized
    Q calibrated hX hPulse hBands hMesh hLo hLo'
    (fun i r => ⟨hSamples i r,(hAmp i r).1⟩) rimBound
    (fun l hl i hi r _ => grazingBound l hl i hi r)
  refine ⟨pilotCyclicWeight (pilotIdealKernel T S β sectors f A.plan_authorized),
    hDist.trans (le_add_of_nonneg_left (hη N).le),hAccuracy,?_⟩
  intro k B₀ D₀ hAllow hRows
  obtain ⟨hPos,hSum,hBad,hMoment,hPlacement⟩ := hWeights D₀ hAllow hRows
  have hAdd := le_add_of_nonneg_right (a := η N) (hζ N).le
  exact ⟨hPos,hSum,hBad.trans hAdd,hMoment,
    fun mask σ => (hPlacement mask σ).trans (add_le_add_left hAdd _)⟩

end QG.Scalar.Measurements.Stations
