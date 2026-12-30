import QG.Scalar.Measurements.Stations.Recovery.StationBandFrames
import QG.Scalar.Measurements.Stations.StationPilotPackets
import QG.Scalar.Measurements.Stations.Recovery.StationRecoveryRate
import QG.Scalar.Measurements.Stations.AngularModes.StationSphericalBox

/-! Uniform launch projections, installed writer tails, and switch frames. -/

noncomputable section

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Shares QG.ScalarModel.Null QG.Boson
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open Barriers (modes)
open Canonical Canonical.Null Canonical.Stations Canonical.StationFlags Canonical.StationSources
open ScalarModel.Stations (groupAt Record)
open QG.Scalar.Laboratory.NativePilotAdmission
open private station_rapid_add from QG.Scalar.Measurements.Stations.Recovery.StationRecoveryRate

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxSize 4096

variable {c : Constants} {x : Realized c} {w : Field x} {e : Canonical.Background x}
  {S : History → Tangent} {χ : Test} {hχ : Completion χ} {p : Param}
  {b τ C₀ C K ρ d G cap : ℝ} {B : SeedBox e hχ b τ p}

private theorem launchAzimuthList_mono {H : Harmonics} {z : Label}
    {D : Diamond e b z} {J : Inverse H D true C₀}
    {I : Band} {Z : StationAzimuthBasis H} {q : Finset ℕ}
    {ι : Type} [Fintype ι] {U : ι → Set ℝ} {f : ι → Bool → Amp}
    {η δ : ℝ} (h : stationAzimuthList J I Z q U η f) (hηδ : η ≤ δ) :
    stationAzimuthList J I Z q U δ f := by
  obtain ⟨v,g,hv,ho,hg,hList⟩ := h
  refine ⟨v,g,hv,ho,hg,?_⟩
  intro a u hu
  obtain ⟨hEnergy,hAmp,hValid,hNorm,hWeight,hWeightedNorm⟩ := hList a u hu
  have hBound := mul_le_mul_of_nonneg_right hηδ
    (Real.sqrt_nonneg (∑ i, ∑ s, (a i s)^2))
  exact ⟨hEnergy,hAmp,hValid,hNorm.trans hBound,hWeight,hWeightedNorm.trans hBound⟩

private theorem launchBandFrame_mono {ι : Type} [Fintype ι]
    {V : Submodule ℂ RealFrameAmbient} {N : ℕ} {H ε δ : ℝ} {f : AxisIndex ι → Amp}
    (h : StationBandFrame V N H ε f) (hεδ : ε ≤ δ) :
    StationBandFrame V N H δ f := by
  obtain ⟨hCard,hSize,hShift,g,hShift',hNear⟩ := h
  exact ⟨hCard,hSize,hShift,g,hShift',fun j => ⟨(hNear j).1,(hNear j).2.trans hεδ⟩⟩

private theorem launchDoubleRate {η : ℕ → ℝ} (hη : ∀ N, 0 < η N)
    (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η) :
    ∀ᶠ N : ℕ in atTop, 2*η N ≤ pilotDecay N 6 := by
  obtain ⟨A,_,hRate⟩ := hr 7 (by norm_num)
  have hLarge : ∀ᶠ N : ℕ in atTop, 2*A ≤ (N:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_ge_atTop _
  filter_upwards [hRate,hLarge,eventually_gt_atTop 0] with N hN hA hPos
  rw [abs_of_pos (hη N), abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)] at hN
  change η N ≤ A * pilotDecay N 7 at hN
  have hPower : pilotDecay N (-1) = (N:ℝ) := by simp [pilotDecay]
  have hProduct : (N:ℝ) * pilotDecay N 7 = pilotDecay N 6 := by
    rw [← hPower, pilotDecay_mul hPos]
    norm_num
  calc
    2*η N ≤ 2*(A*pilotDecay N 7) := mul_le_mul_of_nonneg_left hN (by norm_num)
    _ = (2*A)*pilotDecay N 7 := by rw [mul_assoc]
    _ ≤ (N:ℝ)*pilotDecay N 7 :=
      mul_le_mul_of_nonneg_right hA (pilotDecay_pos hPos _).le
    _ = pilotDecay N 6 := hProduct

/-- The angular lists at the prior supply the ideal projections, the
installed writer tails, and a common frame size and error for every launch. -/
theorem StationProbeBox.launchFrames (R : StationProbeBox B cap)
    (hτ : 0 < τ) (hs : cap ≤ stationSphericalCap e hτ)
    (V : ∀ θ ∈ closedBall p B.r, Inverse modes (B.D θ) true C₀)
    (hV : ∀ θ hθ, StationWaveReading (V θ hθ) (stationProbeFace (B.D θ)))
    (I : Band) (hI : I.B ≤ 7*b/8)
    (hK : 1 ≤ K) (hρ : 0 < ρ) (hd : 0 < d) (hC : 0 < C) (hG : 0 ≤ G)
    (cost : Fin 6 → PilotGrazingInstalledCosts) {η ζ : ℕ → ℝ}
    (hη : ∀ N, 0 < η N) (hζ : ∀ N, 0 < ζ N)
    (hr : rapid atTop (fun N : ℕ => (N:ℝ)) η)
    (ht : rapid atTop (fun N : ℕ => (N:ℝ)) ζ) :
    let P := B.prior hτ V I hI
    StationAngularTransport S P K →
    ∃ H > (0:ℝ), ∃ ε : ℕ → ℝ, (∀ N, 0 < ε N) ∧ rapid atTop (fun N : ℕ => (N:ℝ)) ε ∧
      ∀ᶠ N : ℕ in atTop, 2*η N ≤ pilotDecay N 6 ∧
        ∀ (k : Scale N), (k.rows:ℝ) ≤ ρ*N → (k.cols:ℝ)*k.s ≤ d*(N:ℝ)^2 →
        ∀ (A : Slots P k) (Z : StationAzimuthBasis modes) (a : ℝ), 0 < a →
        ∀ band : Annulus, (∀ θ : P.box,
          let J := P.right θ.val θ.property
          let y := fun i s => J.f (A.rowSample θ i s)
          let z := fun i s => J.f (A.sample θ i s)
          stationBoundedAxesOn N b G y ∧ ScalarModel.Stations.boundedAxes k b G z ∧
          stationAzimuthList J P.layer Z band.band (fun i => stationAzimuthWindow N a i.2.1) (η N) y ∧
          stationAzimuthList J P.layer Z band.band (fun i => stationAzimuthWindow N a i.2.1) (η N) z ∧
          stationDegreeList J P.layer band.band (η N) z) →
        ∀ L : ℝ, 0 < L →
        let Y := fun i : Fin k.s => Z.space band.band (stationAzimuthWindow N a i)
        (∀ (β : P.box) (i : k.Ports) (s : Bool),
          let z := (P.right β.val β.property).f (A.sample β i s)
          ‖ampLp z - (Y i.2.1).starProjection (ampLp z)‖ ≤ ε N) ∧
        (∀ {C₅ : Encoder} {E : Code k C₅} {θ : P.box} (W : Writer w S P A E θ L C),
          W.approximationError = 2*η N → ∀ {d' : ℝ}, K*d' ≤ η N →
          corrected b L d' W.ideal (fun i => A.layout.selected (fun j => (W.sources j i.2).axis) i.1)
            (axis W.T) →
          (∀ i : k.Ports,
            let F := (S [(P.z θ.val,2*W.σ)]).inverse
            angularTail modes W.approximationError band (F (dilate L⁻¹ (W.T.q i))) ∧
              angularTail modes W.approximationError band (F (dilate L⁻¹ (W.T.p i)))) ∧
          (∀ (i : Fin k.s) (β : P.box), ∀ s ∈ Icc (-W.σ) W.σ,
            StationBandFrame (Y i) N H (ε N)
              (returnedGroup w S (P.z β.val) L (2*W.σ) W.T (groupAt k i none) s))) ∧
        ∀ T : PilotPlan w P N L C, (∀ i, Disjoint band.band (T.bands i).band) →
          (∀ D : Reader w S A T, D.approximationError ≤ 2*η N →
            ∀ r ∈ T.records, ∀ (i : StationRows.Group k A.layout.rows) (β : P.box),
            ∀ s ∈ Icc (-D.σ) D.σ, StationBandFrame (Y i.1) N H (ε N)
              (returnedGroup w S (P.z β.val) L (D.date r i) (D.frame r i) (A.layout.group i) s)) ∧
          (T.localizationError ≤ ζ N → (∀ i r β, returnedBand S T i r β) →
            ∀ {A M : ℝ}, StationPilotPackets S T cost A M →
            ∀ (β : P.box) (i : Fin 6) (r : Record) {y p u date E}, T.sites i r = .grazing y p u date E →
            ∀ side s, s ∈ bumpDates u (date side) →
              StationBandFrame (Z.space (T.bands i).band univ) N H (ε N)
                (pilotBandAxes (S [(P.z β.val,s)]) (E side) (T.K i))) := by
  intro P hTransport
  have hη₂ (N : ℕ) : 0 < 2*η N := mul_pos (by norm_num) (hη N)
  have hr₂ : rapid atTop (fun N : ℕ => (N:ℝ)) (fun N => 2*η N) := by
    simpa only [two_mul, id_eq] using station_rapid_add (N := id) hr hr
  obtain ⟨H,hH,ε₀,hε₀,he₀,hFrames⟩ :=
    R.returnedFrames (w := w) hτ hs V hV I hI hK hρ hd hC hG (stationPilotSpectra cost)
      hη₂ hζ hr₂ ht hTransport
  refine ⟨H,hH,fun N => ε₀ N + η N,fun N => add_pos (hε₀ N) (hη N),
    station_rapid_add (N := id) he₀ hr,?_⟩
  have hId : StationRotationMap (id : Amp → Amp) :=
    ⟨Geometry.tangentId.continuous.1,fun _ _ _ => EventuallyEq.rfl⟩
  filter_upwards [launchDoubleRate hη hr,hFrames] with N hRate hFrame
  refine ⟨hRate,?_⟩
  intro k hRows hCols A Z a ha band hLists L hL Y
  have hDouble : η N ≤ 2*η N := by linarith only [hη N]
  have hLarger : ε₀ N ≤ ε₀ N + η N := le_add_of_nonneg_right (hη N).le
  obtain ⟨hWriter,hPilot⟩ := hFrame k hRows hCols A Z a ha band.band (fun θ => by
    obtain ⟨hy,hz,hyAz,hzAz,_⟩ := hLists θ
    exact ⟨hy,hz,launchAzimuthList_mono hyAz hDouble,launchAzimuthList_mono hzAz hDouble⟩) L hL
  refine ⟨?_,?_,?_⟩
  · intro β i s
    have h := R.project hτ hs β.property (hV _ _) (hI.trans (B.rim_lower (B.covers β.property)).le)
      (hLists β).2.2.2.1 hId zero_le_one (fun f _ => by simp) i s
    calc
      _ ≤ η N := by simpa only [one_mul, id_eq] using h
      _ ≤ ε₀ N + η N := le_add_of_nonneg_left (hε₀ N).le
  · intro C₅ E θ W hApprox d' hd' hCorrect
    refine ⟨?_,fun i β s hs' => launchBandFrame_mono (hWriter W hApprox.le i β s hs') hLarger⟩
    exact R.writer hτ hs V hV I hI W hL (zero_le_one.trans hK)
      (fun f hf => ((hTransport θ _ (Ioo_subset_Icc_self (stationWriter_inside W))).1.2 f hf).2)
      (fun i s => (hCorrect.2.1 (i,s)).2.2.2) band (hLists θ).2.2.2.2
      (by rw [hApprox, two_mul]; exact add_le_add le_rfl hd')
  · intro T hApart
    obtain ⟨_,hReader,hBump⟩ := hPilot T hApart
    refine ⟨fun D hApprox r hr' i β s hs' =>
      launchBandFrame_mono (hReader D hApprox r hr' i β s hs') hLarger,?_⟩
    intro hLoc hBand R₀ M packets β i r y p u date E hSite side s hDate
    obtain ⟨hHi,hLo⟩ := (packets.force i r hSite).1 side
    have hAtBump := (hBump hLoc i r β (hBand i r β)).2 y p u date E hSite side s hDate
    exact launchBandFrame_mono (hAtBump.2 hHi hLo) hLarger

end QG.Scalar.Measurements.Stations
