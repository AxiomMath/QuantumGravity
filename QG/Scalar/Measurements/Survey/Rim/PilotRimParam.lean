import QG.Scalar.Measurements.Survey.Rim.PilotRimParamPair
import QG.Scalar.Measurements.Survey.Rim.PilotRimParamFace

/-! The ambient Hessian bound for the literal divided rim residual. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric QG.ScalarModel QG.ScalarModel.Null QG.Canonical QG.Canonical.Stations
open QG.Canonical.PilotSettings QG.Scalar.Geometry QG.Scalar.Laboratory.NativePilotAdmission
open QG.Scalar.Barriers (modes)
open QG.Scalar.Laboratory.PilotRimPhaseComparison
open QG.ScalarModel.Stations (Record frequency faceSlopes)
open scoped Classical InnerProductSpace Topology

set_option autoImplicit false
set_option maxHeartbeats 1800000

variable {c : Constants} {x : Realized c} {F : EinsteinFlow c}
  {e : Canonical.Background x} {S : History → Tangent}

theorem pilotRimParam (w : Field x) (hF : QG.Scalar.Integration.PilotBounds F e S)
    (hLift : e.lift = F.base.lift) (hRadius : e.radius ≤ F.base.radius) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ > 0, ∀ {χ : Test} {hχ : Completion χ} {p₀ : Param} {b : ℝ}
      (B : SeedBox e hχ b τ p₀), (∀ θ ∈ closedBall p₀ B.r, xNorm 6 (energyData c (B.z θ)) < δ) →
    ∀ {C₀ : ℝ} (V : ∀ θ ∈ closedBall p₀ B.r, Canonical.Null.Inverse modes (B.D θ) true C₀)
      (I : Band) (hI : I.B ≤ 7*b/8) (J : SeedPilotAnnulus B)
      (D : Design) (κ : Fin 6 → ℝ), (∀ i, 0 < κ i) →
    let P := B.prior hτ V I hI
    let χrim : ContDiffBump (0 : Space3) :=
      ⟨J.lo/4,J.lo/2,by linarith [J.posRadius],by linarith [J.posRadius]⟩
    ∃ M ≥ (1:ℝ), ∀ᶠ N : ℕ in atTop,
    ∀ {L t₀ C : ℝ} (A : PilotChosenSchedule D κ N t₀ C) (T : PilotPlan w P N L C), T.design.rimX = D.rimX →
    T.h₀ = pilotChosenPulse → 0 < T.ready → ∀ r : Record,
    (∀ i : Fin 6, i.val < 2 → T.K i = κ i * frequency N i ∧
      (T.arms i r).start = A.start i ∧ (T.arms i r).stop = A.stop i ∧
      ∃ (y p : Space3), J.lo ≤ ‖y‖ ∧ ‖y‖ ≤ b ∧ ‖p‖ = T.K i ∧ ⟪y,p⟫_ℝ = 0 ∧
        ∃ (hr : 0 < D.depth/(8*(N:ℝ)))
          (hAnn : ∀ q ∈ grazingDilatedSupport (closedBall (0 : Space3) 1) y (D.depth/(8*(N:ℝ))), χrim.rOut < ‖q‖),
          T.sites i r = .rim (pilotRimNormalize (pilotRimTensor χrim y p hr (T.K i) hAnn)) y p) →
    let R := fun β => rimPhasePair S T r β - faceSlopes (P.D β).g b
    ∀ β ∈ P.box, DifferentiableAt ℝ R β ∧ DifferentiableAt ℝ (fderiv ℝ R) β ∧
      ‖fderiv ℝ (fderiv ℝ R) β‖ ≤ M := by
  obtain ⟨δ,hδ,hPair⟩ := pilotRimParam_pair w hF hτ
  refine ⟨δ,hδ,?_⟩
  intro χ hχ p₀ b B hSize C₀ V I hI J D κ hκ P χrim
  obtain ⟨O,hO,hCover,M,hM,hPair⟩ := hPair B hSize V I hI J D κ hκ
  let g := fun β => faceSlopes (P.D β).g b
  obtain ⟨U,hU,hUCover,hSmooth,G,hG,hFace⟩ := B.pilotRimParam_face F.base hLift hRadius
  have hSmoothG : ContDiffOn ℝ 2 g U := hSmooth
  have hSmoothD := hSmoothG.fderiv_of_isOpen (m := 1) hU (by decide)
  refine ⟨M+G,hM.trans (le_add_of_nonneg_right hG),?_⟩
  apply hPair.mono
  intro N hN L t₀ C A T hDesign hPulse hReady r hSites R β hβ
  let f := rimPhasePair S T r
  have hAt := hN A T hDesign hPulse hReady r hSites
  have hβO : β ∈ O := hCover hβ
  have hβU : β ∈ U := hUCover hβ
  have hG₀ (p : Param) (hp : p ∈ U) : DifferentiableAt ℝ g p :=
    ((hSmoothG.differentiableOn (by decide)) p hp).differentiableAt (hU.mem_nhds hp)
  have hG₁ : DifferentiableAt ℝ (fderiv ℝ g) β :=
    ((hSmoothD.differentiableOn one_ne_zero) β hβU).differentiableAt (hU.mem_nhds hβU)
  have hR : (fun p => fderiv ℝ f p - fderiv ℝ g p) =ᶠ[𝓝 β] fderiv ℝ R := by
    filter_upwards [(hO.inter hU).mem_nhds ⟨hβO,hβU⟩] with p hp
    change _ = fderiv ℝ (fun p => f p - g p) p
    exact (fderiv_sub (hAt p hp.1).1 (hG₀ p hp.2)).symm
  have hRD := ((hAt β hβO).2.1.hasFDerivAt.sub hG₁.hasFDerivAt).congr_of_eventuallyEq hR.symm
  refine ⟨(hAt β hβO).1.sub (hG₀ β hβU),hRD.differentiableAt,?_⟩
  rw [hRD.fderiv]
  let Df := fderiv ℝ (fderiv ℝ f) β
  let Dg := fderiv ℝ (fderiv ℝ g) β
  have hfBound : ‖Df‖ ≤ M := (hAt β hβO).2.2
  have hgBound : ‖Dg‖ ≤ G := hFace β hβ
  calc
    ‖Df - Dg‖ ≤ ‖Df‖ + ‖Dg‖ := norm_sub_le Df Dg
    _ ≤ M + G := add_le_add hfBound hgBound

end QG.Scalar.Measurements.Stations
