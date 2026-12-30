import QG.Scalar.Fields.Flight.Screen.FlightFrameNearby
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameRadial

/-! Moving grazing inverses based at the prescribed initial frame. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Convolution FourierTransform InnerProductSpace

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Geometry
open Geometry.Dirichlet (StationaryEnergy)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

open private frame_inverse_cis from QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameRadial
open private cis_integral_injective from QG.Scalar.Geometry.AuxiliaryEstimates.Fourier.AuxCylinderModeUniqueness

private theorem grazingFrameLog_unique {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}
    {θ : Param} {t D D' : ℝ} {A A' : FrameOp}
    (h : FlightFrameLogAt B θ t D A) (h' : FlightFrameLogAt B θ t D' A') : A = A' := by
  obtain ⟨_,d,hd,hPhysical,_,hKernel,_⟩ := h
  obtain ⟨_,d',hd',hPhysical',_,hKernel',_⟩ := h'
  have hContinuous {f : Space3 → ℂ} (hf : Integrable f) : Continuous (radialAngularInverse f) := by
    have hFourier : Continuous (𝓕⁻ f) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar continuous_inner.neg hf
    exact continuous_const.mul (hFourier.comp (continuous_id.const_smul ((2 * Real.pi)⁻¹)))
  have hFactor : (radialAngularFactor : ℂ) ≠ 0 := by
    apply Complex.ofReal_ne_zero.mpr
    unfold radialAngularFactor
    positivity
  have hDensity (a : Component) : d a =ᵐ[volume] d' a := by
    have hEq : radialAngularInverse (d a) = radialAngularInverse (d' a) :=
      Measure.eq_of_ae_eq ((Measure.ae_ne (volume : Measure Space3) (0 : Space3)).mono
        (fun z hz => (hPhysical a z hz).trans (hPhysical' a z hz).symm))
        (hContinuous (hd a).2) (hContinuous (hd' a).2)
    apply cis_integral_injective (hd a).2 (hd' a).2
    intro z
    have he := congrFun hEq z
    rw [frame_inverse_cis,frame_inverse_cis] at he
    exact mul_left_cancel₀ hFactor he
  apply ContinuousLinearMap.ext
  intro u
  apply Subtype.ext
  apply frameRep_ext
  filter_upwards [hKernel u,hKernel' u] with k hk hk'
  rw [hk,hk']
  apply congrArg (radialMeshFibreProjection k)
  funext a
  simp only [radialAngularProductSpectrum,convolution_congr _ (hDensity a) EventuallyEq.rfl]

/-- Choose the moving logarithm before the correction list, keeping the prescribed launch frame. -/
theorem SeedBox.grazingMotion {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} (B : SeedBox e hχ b τ center)
    (hτ : 0 < τ) (E : StationaryEnergy c) (hLift : e.lift = E.lift) (hRadius : e.radius ≤ E.radius)
    (L : ℕ) {V R₀ : ℝ} (hV : 1 ≤ V) (hR₀ : 1 ≤ R₀) :
    ∃ D ≥ (0:ℝ), ∃ R ≥ (1:ℝ), ∃ M ≥ (1:ℝ),
    ∀ θ ∈ closedBall center B.r, ∀ {D₀ : ℝ} {A : FrameOp}, FlightFrameSlice B θ D₀ A →
      ∃ Y : ℝ → FrameOp, Y 0 = A ∧ (∀ s, |s| < τ/2 → FlightFrameLogAt B θ s D (Y s)) ∧
      ∀ q : List (ℝ → Factor), q.length ≤ L →
      (∀ t, |t| < τ/2 → ∀ g ∈ q, FlightFrameShift b V (g t) ∧
        DifferentiableAt ℝ (fun s => (g s).1) t ∧ DifferentiableAt ℝ (fun s => (g s).2) t ∧
        ‖deriv (fun s => (g s).1) t‖ ≤ V ∧ ‖deriv (fun s => (g s).2) t‖ ≤ V) →
      let a := fun s => q.map (fun g => g s)
      let P := fun s => flightFrameInverse (Y s) (a s)
      ∀ {T : Tangent}, FlightFrameAt b R₀ A (a 0) T →
      ∃ U : ℝ → Tangent, U 0 = T ∧ ∀ t, |t| < τ/2 →
        FlightFrameAt b R (Y t) (a t) (U t) ∧
        DifferentiableAt ℝ P t ∧ ‖P t‖ ≤ M ∧ ‖deriv P t‖ ≤ M := by
  classical
  have hIn : closedBall center B.r ⊆ B.V ∩ {θ : Param | 0 < θ.1} :=
    fun _ hθ => ⟨B.covers hθ,SeedBox.pilot_positive (B := B) hθ⟩
  obtain ⟨D,hD,R',hR',M,hM,nearby⟩ :=
    flight_frame_nearby B hτ E hLift hRadius (isCompact_closedBall center B.r) hIn L hV
  refine ⟨D,hD,max R₀ R',hR₀.trans (le_max_left _ _),M,hM,?_⟩
  intro θ hθ
  obtain ⟨Y,hLog,estimates⟩ := nearby θ hθ
  intro D₀ A hA
  have hZero : |(0:ℝ)| < τ/2 := by rw [abs_zero]; exact half_pos hτ
  have hY₀ : Y 0 = A := grazingFrameLog_unique (hLog 0 hZero) hA.at_zero
  refine ⟨Y,hY₀,hLog,?_⟩
  intro q hq hShift a P T hT
  have hTime (t : ℝ) (ht : |t| < τ/2) := estimates t ht q hq (hShift t ht)
  have chooseFrame (t : ℝ) : ∃ U : Tangent, (t = 0 → U = T) ∧
      (|t| < τ/2 → FlightFrameAt b (max R₀ R') (Y t) (a t) U) := by
    by_cases h₀ : t = 0
    · subst t
      refine ⟨T,fun _ => rfl,fun _ => ?_⟩
      rw [hY₀]
      exact hT.mono (le_max_left _ _)
    by_cases ht : |t| < τ/2
    · obtain ⟨U,hU⟩ := (hTime t ht).2.2.2
      exact ⟨U,fun hz => (h₀ hz).elim,fun _ => hU.mono (le_max_right _ _)⟩
    · exact ⟨T,fun _ => rfl,fun hz => (ht hz).elim⟩
  choose U hU using chooseFrame
  refine ⟨U,(hU 0).1 rfl,?_⟩
  intro t ht
  obtain ⟨hP,hNorm,hRate,_⟩ := hTime t ht
  exact ⟨(hU t).2 ht,hP,hNorm,hRate⟩

end QG.Scalar.Measurements.Stations
