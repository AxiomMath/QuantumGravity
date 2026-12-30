import QG.Scalar.Measurements.Survey.Rim.PilotRimParam
import QG.Scalar.Measurements.Survey.Rim.PilotRimShell

/-! The scheduled rim tests and the uniform parameter Hessian bound for
their divided phase residual. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.Canonical.PilotSettings QG.Scalar.Geometry QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Barriers (modes)
open QG.Scalar.Laboratory.PilotRimPhaseComparison
open QG.ScalarModel.Stations (Record frequency faceSlopes gridScale)
open scoped Classical InnerProductSpace Topology

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2400000

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent}

theorem pilotRimCombined_rimX (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ > 0, ∀ {χ : Test} {hχ : Completion χ} {p₀ : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p₀), (∀ θ ∈ closedBall p₀ B.r, xNorm 6 (energyData c (B.z θ)) < δ) →
    ∀ {C₀ : ℝ} (V : ∀ θ ∈ closedBall p₀ B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
      (I : Band) (hI : I.B ≤ 7*b/8) (J : SeedPilotAnnulus B)
      (D : Design) (κ : Fin 6 → ℝ), (∀ i, 0 < κ i) →
    let P := B.prior hτ V I hI
    let χrim : ContDiffBump (0 : Space3) :=
      ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
    ∃ M ≥ (1:ℝ), ∃ U ≥ (1:ℝ), ∀ C ≥ U, ∀ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop,
    ∀ {L t₀ : ℝ} (A : PilotChosenSchedule D κ N t₀ C) (T : PilotPlan w P N L C), T.design.rimX = D.rimX →
    T.h₀ = pilotChosenPulse → 0 < T.ready → ∀ r : Record,
    (∀ i : Fin 6, i.val < 2 → T.K i = κ i * frequency N i ∧
      (T.arms i r).start = A.start i ∧ (T.arms i r).stop = A.stop i ∧
      ∃ (y p : Space3), J.lo ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ b-‖y‖ ≤ C/(N:ℝ) ∧
        ‖p‖ = T.K i ∧ ⟪y,p⟫_ℝ = 0 ∧
        ∃ (hr : 0 < D.depth/(8*(N:ℝ)))
          (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y (D.depth/(8*(N:ℝ))), χrim.rOut < ‖q‖),
          T.sites i r = .rim (pilotRimNormalize (pilotRimTensor χrim y p hr (T.K i) hAnn)) y p) →
    (∀ i : Fin 6, i.val < 2 → ∀ θ : P.box, rim S T i (T.arms i r) θ ε) ∧
    (let R := fun β => rimPhasePair S T r β - faceSlopes (P.D β).g b
     ∀ β ∈ P.box, DifferentiableAt ℝ R β ∧ DifferentiableAt ℝ (fderiv ℝ R) β ∧
       ‖fderiv ℝ (fderiv ℝ R) β‖ ≤ M) := by
  obtain ⟨δP,hδP,hParam⟩ := pilotRimParam w hF hLift hRadius hτ
  obtain ⟨δS,hδS,hShell⟩ := SeedBox.pilotRimShell hF hτ hLift hRadius
  obtain ⟨δC,hδC,hCalibrate⟩ := pilotRimStationaryCalibration_rimX w hF hτ
  refine ⟨min δP (min δS δC),lt_min hδP (lt_min hδS hδC),?_⟩
  intro χ hχ p₀ b B hSize C₀ V I hI J D κ hκ P χrim
  obtain ⟨M,hM,hParam⟩ := hParam B
    (fun θ hθ => (hSize θ hθ).trans_le (min_le_left ..)) V I hI J D κ hκ
  obtain ⟨U,hU,hCalibrate⟩ := hCalibrate B
    (fun θ hθ => (hSize θ hθ).trans_le ((min_le_right ..).trans (min_le_right ..)))
    V I hI J D κ hκ
  refine ⟨M,hM,U,hU,?_⟩
  intro C hC ε hε
  let ρ := D.depth/8
  have hρ : 0 < ρ := div_pos D.depthPositive (by norm_num)
  have hRad (N : ℕ) : ρ/(N:ℝ) = D.depth/(8*(N:ℝ)) := by
    dsimp only [ρ]
    rw [div_div]
  have hSmallShell (θ : Param) (hθ : θ ∈ closedBall p₀ B.r) :
      xNorm 6 (energyData c (B.z θ)) < δS :=
    (hSize θ hθ).trans_le ((min_le_right ..).trans (min_le_left ..))
  have hThird : 0 < ε/3 := div_pos hε (by norm_num)
  have hGrid : Tendsto gridScale atTop (𝓝 0) := by
    change Tendsto (fun n : ℕ => (n:ℝ)^(-1/24:ℝ)) atTop (𝓝 0)
    simpa only [neg_div, Function.comp_def] using
      (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/24)).comp tendsto_natCast_atTop_atTop
  have hGridBudget : ∀ᶠ N : ℕ in atTop, U*gridScale N < ε/3 := by
    have h := hGrid.const_mul U
    rw [mul_zero] at h
    exact h.eventually_lt_const hThird
  have hShell := eventually_all.mpr fun i : Fin 6 =>
    hShell B V hI J χrim (C := C) (hκ i) hρ hSmallShell (ε/3) hThird
  have hFreeze := eventually_all.mpr fun i : Fin 6 =>
    B.pilotRimFreeze hτ V hI F.base hLift hRadius J χrim (C := C) (hκ i) hρ (ε/3) hThird
  filter_upwards [hParam, hCalibrate C hC, hShell, hFreeze, hGridBudget]
    with N hParamN hCalibrateN hShellN hFreezeN hGridN
  intro L t₀ A T hDesign hPulse hReady r hSites
  refine ⟨?_, hParamN A T hDesign hPulse hReady r ?_⟩
  · intro i hi θ
    obtain ⟨hK,hStart,hStop,y,p,hy,hb,hMargin,hp,hTan,hr,hAnn,hSite⟩ := hSites i hi
    have hK' : T.K i = κ i * (N:ℝ)^(25/24:ℝ) := by
      simpa only [frequency, ite_eq_left hi] using hK
    have hShellAt := hShellN i
    have hFreezeAt := hFreezeN i
    simp only [← hK', hRad N] at hShellAt hFreezeAt
    have hPrincipal := hShellAt y p hy hb hMargin hp hTan hr hAnn θ.val θ.property i hi
    obtain ⟨hPosition,hMomentum⟩ :=
      hFreezeAt y p hy hb hMargin hp hTan hr hAnn θ.val θ.property
    have hRim := hCalibrateN A T hDesign hPulse hReady i hi hK r y p hy hb hp hTan hr hAnn
      hSite hStart hStop θ (ε := ε/3 + ε/3)
    have hBoth : rim S T i (T.arms i r) θ (ε/3 + ε/3 + U*gridScale N) := by
      apply hRim
      by_cases hi₀ : i = 0
      · simp only [ite_eq_left hi₀] at hPrincipal ⊢
        exact (abs_sub_le _ _ _).trans (add_le_add hPrincipal hPosition)
      · simp only [ite_eq_right hi₀] at hPrincipal ⊢
        exact (abs_sub_le _ _ _).trans (add_le_add hPrincipal hMomentum)
    obtain ⟨hDenom,hSlope,hPhase,hImpulse⟩ := hBoth
    have hBudget : ε/3 + ε/3 + U*gridScale N ≤ ε := by linarith
    exact ⟨hDenom,hSlope.trans hBudget,hPhase.trans hBudget,hImpulse⟩
  · intro i hi
    obtain ⟨hK,hStart,hStop,y,p,hy,hb,_,hp,hTan,hr,hAnn,hSite⟩ := hSites i hi
    exact ⟨hK,hStart,hStop,y,p,hy,hb,hp,hTan,hr,hAnn,hSite⟩

theorem pilotRimCombined (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ > 0, ∀ {χ : Test} {hχ : Completion χ} {p₀ : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p₀), (∀ θ ∈ closedBall p₀ B.r, xNorm 6 (energyData c (B.z θ)) < δ) →
    ∀ {C₀ : ℝ} (V : ∀ θ ∈ closedBall p₀ B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
      (I : Band) (hI : I.B ≤ 7*b/8) (J : SeedPilotAnnulus B)
      (D : Design) (κ : Fin 6 → ℝ), (∀ i, 0 < κ i) →
    let P := B.prior hτ V I hI
    let χrim : ContDiffBump (0 : Space3) :=
      ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
    ∃ M ≥ (1:ℝ), ∃ U ≥ (1:ℝ), ∀ C ≥ U, ∀ ε > (0:ℝ), ∀ᶠ N : ℕ in atTop,
    ∀ {L t₀ : ℝ} (A : PilotChosenSchedule D κ N t₀ C) (T : PilotPlan w P N L C), T.design = D →
    T.h₀ = pilotChosenPulse → 0 < T.ready → ∀ r : Record,
    (∀ i : Fin 6, i.val < 2 → T.K i = κ i * frequency N i ∧
      (T.arms i r).start = A.start i ∧ (T.arms i r).stop = A.stop i ∧
      ∃ (y p : Space3), J.lo ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ b-‖y‖ ≤ C/(N:ℝ) ∧
        ‖p‖ = T.K i ∧ ⟪y,p⟫_ℝ = 0 ∧
        ∃ (hr : 0 < D.depth/(8*(N:ℝ)))
          (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y (D.depth/(8*(N:ℝ))), χrim.rOut < ‖q‖),
          T.sites i r = .rim (pilotRimNormalize (pilotRimTensor χrim y p hr (T.K i) hAnn)) y p) →
    (∀ i : Fin 6, i.val < 2 → ∀ θ : P.box, rim S T i (T.arms i r) θ ε) ∧
    (let R := fun β => rimPhasePair S T r β - faceSlopes (P.D β).g b
     ∀ β ∈ P.box, DifferentiableAt ℝ R β ∧ DifferentiableAt ℝ (fderiv ℝ R) β ∧
       ‖fderiv ℝ (fderiv ℝ R) β‖ ≤ M) := by
  obtain ⟨δ,hδ,hCombined⟩ := pilotRimCombined_rimX w hF hLift hRadius hτ
  refine ⟨δ,hδ,?_⟩
  intro χ hχ p₀ b B hSize C₀ V I hI J D κ hκ P χrim
  obtain ⟨M,hM,U,hU,hCombined⟩ := hCombined B hSize V I hI J D κ hκ
  refine ⟨M,hM,U,hU,?_⟩
  intro C hC ε hε
  apply (hCombined C hC ε hε).mono
  intro N hN L t₀ A T hDesign
  exact hN A T (congrArg Design.rimX hDesign)

end QG.Scalar.Measurements.Stations
