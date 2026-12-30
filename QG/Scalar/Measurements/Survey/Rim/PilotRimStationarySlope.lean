import QG.Scalar.Measurements.Survey.Rim.PilotRimGridCalibration
import QG.Scalar.Measurements.Survey.Rim.PilotRimTimeJets

/-! The zero-time rim slope is the stationary energy Hessian on the held axis. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.DifferenceProof
open QG.Canonical.PilotSettings QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Barriers (modes)
open QG.ScalarModel.Stations (Record gridScale frequency)
open Filter Set Metric MeasureTheory
open scoped InnerProductSpace Topology

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2200000

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent}

theorem pilotRimStationarySlope (hF : QG.Scalar.Integration.PilotBounds F e S) :
  ∀ {χ : Test} {b : ℝ} {H : Harmonics} {P : Prior e χ b H}
    (θ : P.box), Canonical.Regular e [(P.z θ.val,-P.time)] →
    ∀ {f : Amp}, Amplitude f → SmoothEnergy (toEnergy c f) → ∀ K : ℝ,
    let q := coordinates 2 (toEnergy c f)
    let y := coordinates 2 (energyData c (P.z θ.val))
    let g := fun t => (S [(P.z θ.val,t)]).inverse f
    ScalarModel.Stations.slope g K = fderiv ℝ (fderiv ℝ F.base.e) y q q/(c.hbar*K) := by
  -- Registration already places the flow in the gradient ball at zero.
  intro χ b H P θ hRegular f hf hs K q y g
  let z := energyData c (P.z θ.val)
  let R := fun t => S [(P.z θ.val,t)]
  let v := stationInverseVelocity F z R 0 f
  have hZero : (0:ℝ) ∈ Ioo (-P.time) P.time :=
    ⟨neg_lt_zero.mpr P.future.1,P.future.1⟩
  have hValid (t : ℝ) : Amplitude (g t) := mapValid (R t).continuous.2 hf
  have hv : Amplitude v :=
    amplitude_neg (mapValid (R 0).continuous.2
      (amplitude_velocity c (F.gradient.linearization_X (F.flow z 0) (toEnergy c f))))
  have hDeriv : HasDerivAt (fun t => ampLp (g t)) (ampLp v) 0 :=
    pilotRimTime_registeredDerivative hF θ hRegular hf hs hZero
  have hPair := Complex.imCLM.hasFDerivAt.comp_hasDerivAt (0:ℝ)
    (HasDerivAt.inner ℂ (hasDerivAt_const (0:ℝ) (ampLp (g 0))) hDeriv)
  rw [Complex.imCLM_apply, inner_zero_left, add_zero, ampLp_inner (hValid 0) hv] at hPair
  have hPair' : HasDerivAt (fun t => (pairAmp (g 0) (g t)).im)
      (pairAmp (g 0) v).im 0 := by
    convert hPair using 1
    funext t
    exact (congrArg Complex.im (ampLp_inner (hValid 0) (hValid t))).symm

  obtain ⟨_,T,hT,hInterval⟩ := stationPrior_interval hF θ
  have hT₀ : 0 ≤ T := P.future.1.le.trans hT
  have hBall := (hInterval.solved.2 0 ⟨neg_nonpos.mpr hT₀,hT₀⟩).1
  have hGrad : inBall F.gradient.radius (F.flow z 0) :=
    ⟨hBall.1,hBall.2.trans_le F.subset⟩
  obtain ⟨hData,_,_,_,_⟩ :=
    QG.Scalar.Fields.regular_restart e (stationPrior_regular θ) (i := 0) (by simp)
  simp only [Canonical.restart, List.take_zero, Canonical.follow, List.foldl_nil,
    List.getElem?_cons_zero, Option.getD_some, zero_add] at hData
  have hInitial : coordinates 2 (F.flow z 0) = y :=
    Canonical.SmallBranch.coordinates_congr hBall.1 (hData 2) hInterval.solved.1
  have hSkew : 2 * (pairAmp (g 0) v).im =
      c.hbar⁻¹ * fderiv ℝ (fderiv ℝ F.base.e) y q q := by
    rw [← hInitial]
    exact stationInverseVelocity_skew F z R 0 hf hs hGrad
  rw [ScalarModel.Stations.slope, hPair'.deriv]
  calc
    _ = (2 * (pairAmp (g 0) v).im)/K := by ring
    _ = _ := by rw [hSkew]; simp only [div_eq_mul_inv, mul_inv_rev]; ring

theorem pilotRimStationaryCalibration_rimX (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ > 0, ∀ {χ : Test} {hχ : Completion χ} {p₀ : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p₀), (∀ θ ∈ closedBall p₀ B.r, xNorm 6 (energyData c (B.z θ)) < δ) →
    ∀ {C₀ : ℝ} (V : ∀ θ ∈ closedBall p₀ B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
      (I : Band) (hI : I.B ≤ 7*b/8) (J : SeedPilotAnnulus B)
      (D : Design) (κ : Fin 6 → ℝ), (∀ i, 0 < κ i) →
    let P := B.prior hτ V I hI
    let χrim : ContDiffBump (0 : Space3) :=
      ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
    ∃ U ≥ (1:ℝ), ∀ C ≥ U, ∀ᶠ N : ℕ in atTop,
    ∀ {L t₀ : ℝ} (A : PilotChosenSchedule D κ N t₀ C) (T : PilotPlan w P N L C), T.design.rimX = D.rimX → T.h₀ = pilotChosenPulse → 0 < T.ready →
    ∀ i : Fin 6, i.val < 2 → T.K i = κ i * frequency N i →
    ∀ (r : Record) (y p : Space3), J.lo ≤ ‖y‖ → ‖y‖ ≤ b → ‖p‖ = T.K i → ⟪y,p⟫_ℝ = 0 →
    let radius := D.depth/(8*N)
    ∀ (hr : 0 < radius)
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y radius, χrim.rOut < ‖q‖),
    let f := pilotRimNormalize (pilotRimTensor χrim y p hr (T.K i) hAnn)
    T.sites i r = .rim f y p →
    let a := T.arms i r
    a.start = A.start i → a.stop = A.stop i →
    ∀ (θ : P.box) {ε : ℝ},
    let Z := ScalarModel.Stations.faceSlopes (P.D θ.val).g b
    let q := coordinates 2 (toEnergy c (pilotChosenRimAxis c i (T.K i) f))
    let y₀ := coordinates 2 (energyData c (P.z θ.val))
    |fderiv ℝ (fderiv ℝ F.base.e) y₀ q q/(c.hbar*T.K i) - (if i = 0 then Z.1 else Z.2)| ≤ ε →
    rim S T i a θ (ε + U*gridScale N) := by
  obtain ⟨δC,hδC,hCalibration⟩ := pilotRimGridCalibration_rimX w hF hτ
  refine ⟨δC,hδC,?_⟩
  intro χ hχ p₀ b B hSize C₀ V I hI J D κ hκ P χrim
  obtain ⟨U,hU,hGrid⟩ :=
    hCalibration B hSize V I hI J D κ hκ
  let ρ := D.depth/8
  have hρ : 0 < ρ := div_pos D.depthPositive (by norm_num)
  obtain ⟨_,_,hGraph⟩ := pilotRimGridCalibration_graph c χrim (hi := b) J.posRadius hρ κ hκ
  refine ⟨U,hU,?_⟩
  intro C hC
  filter_upwards [hGrid C hC, hGraph] with N hGridN hGraphN
  intro L t₀ A T hDesign hPulse hReady i hi hCarrier r y p hy hb hp hTan radius hr hAnn f hSite
    a hStart hStop θ ε Z q y₀ hShell
  have hRadius : ρ/(N:ℝ) = radius := by dsimp only [ρ,radius]; rw [div_div]
  have hGraphSpec := hGraphN i hi
  simp only [← hCarrier,hRadius] at hGraphSpec
  obtain ⟨_,hAxisAmp,hSmooth,_,_⟩ := hGraphSpec y p hy hb hp hTan hr hAnn
  let axis := pilotChosenRimAxis c i (T.K i) f
  have hWindow := (T.limits.2.2 i r).2.2
  unfold Window at hWindow
  rw [hSite] at hWindow
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAxis, _⟩ := hWindow
  have hOrbit : returnedAxis S P a θ.val = fun s => (S [(P.z θ.val,s)]).inverse axis := by
    funext s
    change (S [(P.z θ.val,s)]).inverse (a.axis s) = _
    rw [show a.axis s = axis from hAxis s]
  have hNegReg : Canonical.Regular e [(P.z θ.val,-P.time)] := by
    have hPT : P.time = τ/2 := rfl
    have hDate : -P.time ∈ (B.D θ.val).slab := by
      rw [B.slab,hPT]
      exact ⟨by linarith,by linarith⟩
    exact (B.D θ.val).regular.2.2.2.2.2.2.2 _ hDate
  have hSlopeAt := pilotRimStationarySlope hF θ hNegReg hAxisAmp hSmooth (T.K i)
  apply hGridN A T hDesign hPulse hReady i hi hCarrier r y p hy hb hp hTan hr hAnn hSite hStart hStop θ
  change |ScalarModel.Stations.slope (returnedAxis S P a θ.val) (T.K i) -
    (if i = 0 then Z.1 else Z.2)| ≤ ε
  rw [hOrbit, hSlopeAt]
  exact hShell

theorem pilotRimStationaryCalibration (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ > 0, ∀ {χ : Test} {hχ : Completion χ} {p₀ : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p₀), (∀ θ ∈ closedBall p₀ B.r, xNorm 6 (energyData c (B.z θ)) < δ) →
    ∀ {C₀ : ℝ} (V : ∀ θ ∈ closedBall p₀ B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
      (I : Band) (hI : I.B ≤ 7*b/8) (J : SeedPilotAnnulus B)
      (D : Design) (κ : Fin 6 → ℝ), (∀ i, 0 < κ i) →
    let P := B.prior hτ V I hI
    let χrim : ContDiffBump (0 : Space3) :=
      ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
    ∃ U ≥ (1:ℝ), ∀ C ≥ U, ∀ᶠ N : ℕ in atTop,
    ∀ {L t₀ : ℝ} (A : PilotChosenSchedule D κ N t₀ C) (T : PilotPlan w P N L C), T.design = D → T.h₀ = pilotChosenPulse → 0 < T.ready →
    ∀ i : Fin 6, i.val < 2 → T.K i = κ i * frequency N i →
    ∀ (r : Record) (y p : Space3), J.lo ≤ ‖y‖ → ‖y‖ ≤ b → ‖p‖ = T.K i → ⟪y,p⟫_ℝ = 0 →
    let radius := D.depth/(8*N)
    ∀ (hr : 0 < radius)
      (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y radius, χrim.rOut < ‖q‖),
    let f := pilotRimNormalize (pilotRimTensor χrim y p hr (T.K i) hAnn)
    T.sites i r = .rim f y p →
    let a := T.arms i r
    a.start = A.start i → a.stop = A.stop i →
    ∀ (θ : P.box) {ε : ℝ},
    let Z := ScalarModel.Stations.faceSlopes (P.D θ.val).g b
    let q := coordinates 2 (toEnergy c (pilotChosenRimAxis c i (T.K i) f))
    let y₀ := coordinates 2 (energyData c (P.z θ.val))
    |fderiv ℝ (fderiv ℝ F.base.e) y₀ q q/(c.hbar*T.K i) - (if i = 0 then Z.1 else Z.2)| ≤ ε →
    rim S T i a θ (ε + U*gridScale N) := by
  obtain ⟨δ,hδ,hCalibration⟩ := pilotRimStationaryCalibration_rimX w hF hτ
  refine ⟨δ,hδ,?_⟩
  intro χ hχ p₀ b B hSize C₀ V I hI J D κ hκ P χrim
  obtain ⟨U,hU,hCalibration⟩ := hCalibration B hSize V I hI J D κ hκ
  refine ⟨U,hU,?_⟩
  intro C hC
  apply (hCalibration C hC).mono
  intro N hN L t₀ A T hDesign
  exact hN A T (congrArg Design.rimX hDesign)

end QG.Scalar.Measurements.Stations
