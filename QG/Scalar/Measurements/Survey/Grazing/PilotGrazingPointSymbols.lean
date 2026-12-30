import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPointVelocity
import QG.Scalar.Fields.Flight.Screen.FlightFrameInverse

/-! Read the moving and frozen point estimates on the scheduled ray. -/

noncomputable section

namespace QG.Scalar.Measurements.Stations

open Filter Set Metric MeasureTheory ScalarModel ScalarModel.Null Boson Fields QG.Scalar.Laboratory Canonical Canonical.Stations
open QG.Scalar.Laboratory.PilotGrazingAmbient (seedLabel)
open QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Binding.PressureFillingGateCovariance
open scoped Matrix InnerProductSpace SchwartzMap Topology

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxRecDepth 8192
set_option maxHeartbeats 4200000

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Phase" => Space3 × Space3
local notation "Time" => Param × ℝ

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}
    {m : ℕ}

theorem pilotGrazingPointSymbols {F : EinsteinFlow c} {J : SeedPilotAnnulus B} {ρ : ℝ}
    {a : Param → List (ℝ → Factor)}
    {V : Component → Component → Fin (m+1) → Time → Space3 → Space3 → ℂ}
    (hτ : 0 < τ) (L : ℕ) {W : ℝ} (hW : 1 ≤ W)
    (ha : ∀ β ∈ cthickening ρ (closedBall center B.r), (a β).length ≤ L ∧
        ∀ t, |t| < τ/2 → ∀ g ∈ a β, FlightFrameShift b W (g t) ∧
          DifferentiableAt ℝ (fun s => (g s).1) t ∧ DifferentiableAt ℝ (fun s => (g s).2) t ∧
          ‖deriv (fun s => (g s).1) t‖ ≤ W ∧ ‖deriv (fun s => (g s).2) t‖ ≤ W)
    (hCov : ∀ θ ∈ closedBall center B.r, ∀ q ∈ (a θ).map (fun f => f 0),
        ∀ (O : Space3 ≃ₗᵢ[ℝ] Space3) (v w : amplitudeSpace),
          frameRep w.val =ᵐ[volume] facePastRotateAmp O (frameRep v.val) →
          frameRep (q.1 w).val =ᵐ[volume] facePastRotateAmp O (frameRep (q.1 v).val))
    (hRows : ∀ N : ℕ, ∀ S : ℕ × ℕ → ℝ, (∀ i, 0 ≤ S i) →
        ∃ T : ℕ → ℝ, (∀ i, 0 ≤ T i) ∧ ∃ M ≥ (1:ℝ), ∀ E ≥ M, ∀ {l : ℝ}, 2 ≤ l →
        ∀ θ ∈ closedBall center B.r, ∀ t, |t| < τ/2 →
        ∀ y p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
          PilotGrazingLocalRows N S l 1 E 0 0 T y p ((a θ).map fun f => f t))
    {I : Set (Time)} (hI : IsOpen I)
    (hKI : cthickening ρ (closedBall center B.r) ×ˢ Icc (-(τ/2)) (τ/2) ⊆ I)
    (hV : ∀ i j r, FlightFrameSeparable I (V i j r) 0)
    (hZero : ∀ θ ∈ closedBall center B.r, ∀ t, |t| < τ/2 → ∀ y p : Space3,
      y ≠ 0 → p ≠ 0 → ∀ j, j ≠ sc → V sc j 0 (θ,t) y p = 0)
    (hPrice : ∀ S : ℕ × ℕ → ℝ, (∀ i, 0 ≤ S i) →
      PilotGrazingPointVelocity F J (cthickening ρ (closedBall center B.r)) a V 32 0 0 0 S {1} ∧
      PilotGrazingPointVelocity F J (closedBall center B.r) a V 32 32 2 8 S {1,Complex.I}) :
    PilotGrazingSmallFrameSymbols F J ρ := by
  let K := cthickening ρ (closedBall center B.r) ×ˢ Icc (-(τ/2)) (τ/2)
  have hK : IsCompact K := (isCompact_closedBall center B.r).cthickening.prod isCompact_Icc
  obtain ⟨T, hT, hLower⟩ := pilotGrazingLower_bounds hI hK hKI V 0 hV
  have hAnnulus : J.T < τ/2 := J.cap.trans_le (min_le_right ..)
  have hFrozenBounds : ∀ᶠ l : ℝ in atTop, ∀ β ∈ cthickening ρ (closedBall center B.r),
      ∀ t ∈ Icc 0 J.T, ∀ y p : Space3, ∀ i j, ∀ d, ∀ U : ℕ → ℝ, (∀ r, 0 ≤ U r) →
        PilotGrazingSymbolBounds l d 0 0 0 (U+T) (pilotGrazingLower l V β t y p i j) := by
    filter_upwards [hLower] with l hPoint
    intro β hβ t ht y p i j d U hU
    have hTime : |t| ≤ τ/2 := by
      rw [abs_of_nonneg ht.1]
      exact ht.2.trans hAnnulus.le
    exact hPoint.1 β t ⟨hβ, abs_le.mp hTime⟩ y p i j d 0 U hU
  refine ⟨L, W, hW, ?_⟩
  intro D hD R hR E hE d₀ hd₀ T₀ hT₀ Δ₀ hΔ₀
  refine ⟨Δ₀, ⟨hΔ₀.1, le_rfl⟩, 16, le_rfl, d₀, hd₀, 0, T, hT, ?_⟩
  intro S hS
  obtain ⟨hFrozen, hMoving⟩ := hPrice S hS
  refine ⟨pilotGrazingPointVelocity_frozen hT hFrozenBounds hτ L hW ha hFrozen, ?_⟩
  obtain ⟨T', hT', MRows, hMRows, rows⟩ := hRows 32 S hS
  have hBudget (i : ℕ) : 0 ≤ (T₀+T) i := add_nonneg (hT₀ i) (hT i)
  obtain ⟨MVelocity, _, moving⟩ := hMoving D hD R hR E hE d₀ hd₀ (T₀+T) hBudget
  let M := max MRows MVelocity
  have hRowsPrice : MRows ≤ M := le_max_left ..
  have hVelocityPrice : MVelocity ≤ M := le_max_right ..
  refine ⟨0, 1, zero_lt_one, 0, T', hT', M, hMRows.trans hRowsPrice, ?_⟩
  filter_upwards [eventually_ge_atTop (2 : ℝ), hLower, moving] with l hl hWindow hMove
  intro θ hθ Y hY y p A hRay hChart
  have hθK : θ ∈ cthickening ρ (closedBall center B.r) := self_subset_cthickening _ hθ
  have hDate (t : ℝ) (ht : t ∈ Icc (-Δ₀) Δ₀) : |t| < τ/2 :=
    (abs_le.mpr ht).trans_lt (hΔ₀.2.trans_lt hAnnulus)
  have hVanishing (t : ℝ) (ht : t ∈ Icc (-Δ₀) Δ₀) (j : Component) (hj : j ≠ sc) :
      V sc j 0 (θ,t) (y t) (p t) = 0 := by
    have hy : 0 < ‖y t‖ := (half_pos J.posRadius).trans (hChart t ht).1.1
    exact hZero θ hθ t (hDate t ht) (y t) (p t) (norm_pos_iff.mp hy) (hRay t ht).1 j hj
  obtain ⟨hContinuous, hBounds, hCentral⟩ :=
    hWindow.2 θ Δ₀ y p (B.D θ).g (fun t ht => ⟨hθK, abs_le.mp (hDate t ht).le⟩) hRay hVanishing
  obtain ⟨hLength, hShifts⟩ := ha θ hθK
  refine ⟨a θ, hLength, hShifts, ?_⟩
  intro list P
  refine ⟨hCov θ hθ, fun t => pilotGrazingLower l V θ t (y t) (p t), hContinuous,
    fun t ht i j => hBounds t ht i j d₀ 32, hCentral, ?_⟩
  intro t ht hy hp hp' hPrincipal
  have htRay : t ∈ Icc (-Δ₀) Δ₀ :=
    ⟨(neg_nonpos.mpr hΔ₀.1.le).trans ht.1, ht.2.trans (half_le_self hΔ₀.1.le)⟩
  have htAnnulus : t ∈ Icc 0 J.T := ⟨ht.1, htRay.2.trans hΔ₀.2⟩
  refine ⟨rows M hRowsPrice hl θ hθ t (hDate t htRay) (y t) (p t) hp hp', ?_⟩
  intro hP hP₀ hP₁ U hU v w hSym η hη
  obtain ⟨hv, hRep⟩ := flight_frame_rep v
  have hVelocity := hMove θ hθ t htAnnulus (y t) (p t) (Ioo_subset_Icc_self hy) hp hp'
    Y hY hP hP₀ hP₁ U hU (A t) (hChart t htRay).2.2 hPrincipal
    v w hSym (frameRep v.val) hv hRep η hη
  exact hVelocity.trans (mul_le_mul_of_nonneg_right hVelocityPrice (by positivity))


end QG.Scalar.Measurements.Stations
