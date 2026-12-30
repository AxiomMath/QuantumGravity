import QG.Scalar.Measurements.Survey.Rim.PilotRimGridCalibrationGraph
import QG.Scalar.Measurements.Survey.Rim.PilotRimGridCalibrationReturn
import QG.Scalar.Measurements.Survey.Rim.PilotRimTime

/-! The fitted installed rim calibration from the two graph norm ranges. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open QG.ScalarModel QG.ScalarModel.Null QG.Boson QG.Canonical QG.Canonical.Stations
open QG.Canonical.BH.RegularFlow QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry.DifferenceProof
open QG.Canonical.PilotSettings QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Barriers (modes)
open QG.ScalarModel.Stations (Record gridScale frequency)
open Filter Set Metric MeasureTheory
open scoped InnerProductSpace

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2200000

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent}

theorem pilotRimGridCalibration_rimX (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S) {τ : ℝ} (hτ : 0 < τ) :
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
    let g := returnedAxis S P a θ.val
    let Z := ScalarModel.Stations.faceSlopes (P.D θ.val).g b
    |ScalarModel.Stations.slope g (T.K i) - (if i = 0 then Z.1 else Z.2)| ≤ ε →
    rim S T i a θ (ε + U*gridScale N) := by
  obtain ⟨δI,hδI,hImpulse⟩ := pilotRimGridImpulse_rimX w hF hτ
  obtain ⟨δH,hδH,R,hR,hTime⟩ := pilotRimTime hF
  refine ⟨min δI δH,lt_min hδI hδH,?_⟩
  intro χ hχ p₀ b B hSize C₀ V I hI J D κ hκ P χrim
  obtain ⟨U₁,hU₁,hGridImpulse⟩ :=
    hImpulse B (fun θ hθ => (hSize θ hθ).trans_le (min_le_left ..)) V I hI J D κ hκ
  let ρ := D.depth/8
  have hρ : 0 < ρ := div_pos D.depthPositive (by norm_num)
  obtain ⟨M,hM,hGraph⟩ := pilotRimGridCalibration_graph c χrim (hi := b) J.posRadius hρ κ hκ
  let H := R*M^2
  obtain ⟨U₂,_,hReturn⟩ :=
    pilotRimGridCalibration_return_rimX (w := w) (P := P) D κ (M := H)
      (mul_nonneg (zero_le_one.trans hR) (sq_nonneg _))
  let U := max U₁ U₂
  refine ⟨U,hU₁.trans (le_max_left _ _),?_⟩
  intro C hC
  have hC₁ : U₁ ≤ C := (le_max_left U₁ U₂).trans hC
  filter_upwards [hGridImpulse C hC₁, hGraph, eventually_gt_atTop (0:ℕ)] with N hImpN hGraphN hN
  intro L t₀ A T hDesign hPulse hReady i hi hCarrier r y p hy hb hp hTan radius hr hAnn f hSite
    a hStart hStop θ ε g Z hShell
  have hImpulseU₁ := hImpN T hDesign hPulse hReady i hi hCarrier r y p hy hb hp hTan hr hAnn hSite θ
  obtain ⟨hAmp,hInt,u,hu,hIntegral,hNorm⟩ := hImpulseU₁
  have hCap : impulseBound g a.h (C*(gridScale N)^48) :=
    ⟨hAmp,hInt,u,hu,hIntegral,hNorm.trans (mul_le_mul_of_nonneg_right hC₁
      (pow_nonneg (Real.rpow_nonneg (Nat.cast_nonneg N) _) _))⟩
  have hRadius : ρ/(N:ℝ) = radius := by dsimp only [ρ,radius]; rw [div_div]
  have hGraphSpec := hGraphN i hi
  simp only [← hCarrier,hRadius] at hGraphSpec
  obtain ⟨hK,hAxisAmp,hSmooth,hNormAxis,hEnergy⟩ := hGraphSpec y p hy hb hp hTan hr hAnn
  let axis := pilotChosenRimAxis c i (T.K i) f
  have hWindow := (T.limits.2.2 i r).2.2
  unfold Window at hWindow
  rw [hSite] at hWindow
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hAxis, _⟩ := hWindow
  have hOrbit : g = fun s => (S [(P.z θ.val,s)]).inverse axis := by
    funext s
    change (S [(P.z θ.val,s)]).inverse (a.axis s) = _
    rw [show a.axis s = axis from hAxis s]
  have hNegReg : Canonical.Regular e [(P.z θ.val,-P.time)] := by
    have hPT : P.time = τ/2 := rfl
    have hDate : -P.time ∈ (B.D θ.val).slab := by
      rw [B.slab,hPT]
      exact ⟨by linarith,by linarith⟩
    exact (B.D θ.val).regular.2.2.2.2.2.2.2 _ hDate
  have hSmall : xNorm 6 (energyData c (P.z θ.val)) ≤ δH :=
    (hSize θ.val θ.property).le.trans (min_le_right ..)
  have hDateInterval : Icc (0:ℝ) a.stop ⊆ Ioo (-P.time) P.time := by
    intro t ht
    exact ⟨(neg_lt_zero.mpr P.future.1).trans_le ht.1,
      (ht.2.trans (T.limits.2.2 i r).2.1).trans_lt T.limits.2.1⟩
  have hHessian := hTime θ hNegReg hSmall hAxisAmp hSmooth hM hK hNormAxis hEnergy
  have hInstalled : ∀ p ∈ Icc (0:ℝ) a.stop ×ˢ Icc (0:ℝ) a.stop,
      let q := fun s : ℝ × ℝ => (pairAmp (g s.1) (g s.2)).im
      DifferentiableAt ℝ q p ∧ DifferentiableAt ℝ (fderiv ℝ q) p ∧
        ‖fderiv ℝ (fderiv ℝ q) p‖ ≤ H*(T.K i)^2 := by
    intro q hq
    rw [hOrbit]
    exact hHessian q ⟨hDateInterval hq.1,hDateInterval hq.2⟩
  exact hReturn U (le_max_right _ _) hN A T S hPulse hDesign i hi hCarrier
    (zero_lt_one.trans_le hK) r θ hStart hStop hAmp hInstalled hCap hShell

theorem pilotRimGridCalibration (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S) {τ : ℝ} (hτ : 0 < τ) :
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
    let g := returnedAxis S P a θ.val
    let Z := ScalarModel.Stations.faceSlopes (P.D θ.val).g b
    |ScalarModel.Stations.slope g (T.K i) - (if i = 0 then Z.1 else Z.2)| ≤ ε →
    rim S T i a θ (ε + U*gridScale N) := by
  obtain ⟨δ,hδ,hCalibration⟩ := pilotRimGridCalibration_rimX w hF hτ
  refine ⟨δ,hδ,?_⟩
  intro χ hχ p₀ b B hSize C₀ V I hI J D κ hκ P χrim
  obtain ⟨U,hU,hCalibration⟩ := hCalibration B hSize V I hI J D κ hκ
  refine ⟨U,hU,?_⟩
  intro C hC
  apply (hCalibration C hC).mono
  intro N hN L t₀ A T hDesign
  exact hN A T (congrArg Design.rimX hDesign)

end QG.Scalar.Measurements.Stations
