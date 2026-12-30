import QG.Scalar.Measurements.Survey.Rim.PilotRimScheduled
import QG.Scalar.Measurements.Survey.Rim.PilotChosenCalibrated

/-! Calibration and fit secants for the chosen table with cap-dependent grazing offsets. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.Canonical.PilotSettings QG.Scalar.Geometry QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Barriers (modes)
open QG.Scalar.Laboratory.PilotChordInverse QG.Scalar.Laboratory.PilotRimPhaseComparison
open QG.ScalarModel.Stations (Record frequency faceSlopes)
open scoped Classical InnerProductSpace Topology

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent}

theorem pilotScheduledCalibration (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ > 0, ∀ {χ : Test} {hχ : Completion χ} {p₀ : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p₀), (∀ θ ∈ closedBall p₀ B.r, xNorm 6 (energyData c (B.z θ)) < δ) →
    ∀ {C₀ : ℝ} (V : ∀ θ ∈ closedBall p₀ B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
      (I : Band) (hI : I.B ≤ 7*b/8) (J : SeedPilotAnnulus B)
      (D : Design) (κ : Fin 6 → ℝ), (∀ i, 0 < κ i) →
    let P := B.prior hτ V I hI
    let χrim : ContDiffBump (0 : Space3) :=
      ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
    ∀ {s m V₀ M : ℝ}, 0 < s → 0 < m → 0 ≤ V₀ → 0 ≤ M →
    (let F := fun β => faceSlopes (P.D β).g b
     ∀ v : Param, s*‖v‖ ≤ ‖fderiv ℝ F P.center v‖) →
    (let F := fun β => faceSlopes (P.D β).g b
     ∀ β ∈ P.box, ‖fderiv ℝ F β - fderiv ℝ F P.center‖ ≤ s/4) →
    ∃ C₀ ≥ (1:ℝ), ∃ B₀ ≥ (0:ℝ), ∀ C ≥ C₀, ∃ ε : ℕ → ℝ,
    (∀ N, 0 < ε N) ∧ Tendsto ε atTop (𝓝 0) ∧ ∀ᶠ N : ℕ in atTop,
    ∀ {O : Fin 6 → ℝ} {hO : ∀ i, 0 ≤ O i}
      {t₀ L d d' sep M₀ ξ : ℝ} {disk : Fin 5}
      {A : PilotChosenSchedule (stationPilotDesign D O hO C) κ N t₀ C}
      {Jbands : PilotChosenBands N C d d' sep (fun i => κ i * frequency N i) M₀}
      (u : P.box)
      (rows : (i : Fin 6) → (v : ↥(pilotGrid N u)) → PilotChosenGridArm w L A Jbands disk ξ i v.val)
      (ht : t₀ < P.time) (hξ : 0 ≤ ξ),
    let T := (pilotChosenPlanTable S u rows ht hξ).plan
    (∀ i, frequency N i ≤ T.K i) →
    (∀ i r, Flight P T.disk (T.arms i r) N C (T.predict i r) (T.sites i r)) →
    (∀ i r, pairedFlight S T i r) → (∀ i r β, returnedBand S T i r β) →
    0 < T.ready →
    (∀ r : Record, ∀ i : Fin 6, i.val < 2 → T.K i = κ i * frequency N i ∧
        (T.arms i r).start = A.start i ∧ (T.arms i r).stop = A.stop i ∧
        ∃ (y p : Space3), J.lo ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ b-‖y‖ ≤ C/(N:ℝ) ∧
          ‖p‖ = T.K i ∧ ⟪y,p⟫_ℝ = 0 ∧
          ∃ (hr : 0 < D.depth/(8*(N:ℝ)))
            (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y (D.depth/(8*(N:ℝ))), χrim.rOut < ‖q‖),
            T.sites i r = .rim (pilotRimNormalize (pilotRimTensor χrim y p hr (T.K i) hAnn)) y p) →
    (∀ r ∈ T.records, ∀ l : Fin 3, 0 < l.val →
      let F := phasePair S T r (leftArm l) (rightArm l)
      let K := T.K (leftArm l)
      let p := (T.predict (leftArm l) r).val
      (∀ v : Param, m*K*‖v‖ ≤ ‖fderiv ℝ F p v‖) ∧ ‖fderiv ℝ F p‖ ≤ V₀*K ∧
      ∀ β ∈ domain T l r, DifferentiableAt ℝ F β ∧
        DifferentiableAt ℝ (fderiv ℝ F) β ∧ ‖fderiv ℝ (fderiv ℝ F) β‖ ≤ M*K^2) →
    Calibrated S T (ε N) ∧ ∃ Q : PilotFitSecants S T, (∀ l, (Q.upper l+1)/Q.lower l ≤ B₀) ∧
       s/Real.pi ≤ Q.lower 0 ∧ ∀ l : Fin 3, 0 < l.val →
         m/Real.pi * pilotDecay N (-(9/4)) ≤ Q.lower l := by
  obtain ⟨δ,hδ,hRim⟩ := pilotRimScheduled w hF hLift hRadius hτ
  refine ⟨δ,hδ,?_⟩
  intro χ hχ p₀ b B hSize Cinv V I hI J D κ hκ P χrim s m V₀ M hs hm hV hM hl hRef
  obtain ⟨Mrim,_,U,_,hRim⟩ := hRim B hSize V I hI J D κ hκ
  have hMax : 0 ≤ max M Mrim := hM.trans (le_max_left _ _)
  obtain ⟨η,hη,C₁,hC₁,B₀,hB₀,hChosen⟩ :=
    pilotChosenCalibrated_rimX (w := w) (P := P) D κ hs hm hV hMax hl hRef
  refine ⟨max C₁ U,hC₁.trans (le_max_left _ _),B₀,hB₀,?_⟩
  intro C hC
  obtain ⟨ε,hε,hLimit,hRimEvent⟩ := hRim C ((le_max_right _ _).trans hC)
  refine ⟨ε,hε,hLimit,?_⟩
  filter_upwards [hRimEvent, hChosen C ((le_max_left _ _).trans hC), hLimit.eventually_lt_const hη]
    with N hRimN hChosenN hSmallN
  intro O hO t₀ L d d' sep M₀ ξ disk A Jbands u rows ht hξ T
    hCarrier hFlight hPaired hBand hReady hSites hGrazing
  have hDesign : T.design = stationPilotDesign D O hO C := rfl
  have hPulse : T.h₀ = pilotChosenPulse := rfl
  have hRimX : (stationPilotDesign D O hO C).rimX = D.rimX := rfl
  have hRim (r : Record) := hRimN A T hDesign hPulse hReady r (hSites r)
  apply hChosenN hRimX S u rows ht hξ (hε N).le hSmallN.le hCarrier hFlight hPaired hBand
    (fun i hi r β => (hRim r).1 i hi β)
  · intro r _ _ β hβ
    obtain ⟨hD,hDD,hBound⟩ := (hRim r).2 β hβ
    exact ⟨hD,hDD,hBound.trans (le_max_right _ _)⟩
  · intro r hr l hl
    obtain ⟨hLower,hUpper,hDiff⟩ := hGrazing r hr l hl
    refine ⟨hLower,hUpper,?_⟩
    intro β hβ
    obtain ⟨hD,hDD,hBound⟩ := hDiff β hβ
    exact ⟨hD,hDD,hBound.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))⟩

end QG.Scalar.Measurements.Stations
