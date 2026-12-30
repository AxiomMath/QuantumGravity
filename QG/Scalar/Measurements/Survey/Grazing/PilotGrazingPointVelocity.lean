import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingLower
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingFrameTrial

/-! The pointwise velocity estimate on a common prescribed frame for both frozen signs. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped SchwartzMap Matrix

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet Fields QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission
open Barriers (modes)
open QG.Scalar.Laboratory.PilotGrazingFrozenSymbol QG.Scalar.Laboratory.PilotGrazingAmbient

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Phase" => Space3 × Space3

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
    {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}
    {m : ℕ}
local notation "Time" => Param × ℝ

def PilotGrazingPointVelocity (F : EinsteinFlow c) (J : SeedPilotAnnulus B) (Z : Set Param)
    (a : Param → List (ℝ → Factor))
    (V : Component → Component → Fin (m+1) → Time → Space3 → Space3 → ℂ)
    (n k j r : ℕ) (S : ℕ × ℕ → ℝ) (Λ : Set ℂ) : Prop :=
  ∀ D ≥ (0:ℝ), ∀ R ≥ (1:ℝ), ∀ E ≥ (1:ℝ), ∀ d > (0:ℝ),
  ∀ T : ℕ → ℝ, (∀ i, 0 ≤ T i) →
  ∃ M ≥ (1:ℝ), ∀ᶠ l : ℝ in atTop,
  ∀ β ∈ Z, ∀ t ∈ Icc 0 J.T, ∀ y p : Space3,
    ‖y‖ ∈ Icc J.lo J.hi → 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
    ∀ Y : ℝ → FrameOp, (∀ s, |s| < τ/2 → FlightFrameLogAt B β s D (Y s)) →
    let list := fun s => (a β).map (fun g => g s)
    let P := fun s => flightFrameInverse (Y s) (list s)
    DifferentiableAt ℝ P t → ‖P t‖ ≤ E → ‖deriv P t‖ ≤ E →
    ∀ U : Tangent, FlightFrameAt b R (Y t) (list t) U →
    ∀ A : Phase → ℂ, (∀ z ∈ ball (0:Phase) d, A z =
      (ScalarModel.Stations.coneFrequency (B.D β).g t (y+z.1) (p+z.2) : ℂ)) →
    PilotGrazingSymbolBounds l d k j 0 T A →
    ∀ v w, FlightFrameSymbol n S l y p A (pilotGrazingLower l V β t y p) v w →
    ∀ (u : Amp) (hu : Amplitude u), amplitudePoint hu = v →
    ∀ η ∈ Λ, let f := F.flow (energyData c (seedLabel c χ β)) t
      normAmp (flightFrameVelocity c l (P t) (deriv P t) η v w -
        vectorField (F.gradient.linearization f (flightFrameSeed c U l (η • u)))) ≤ M*(l⁻¹)^r

theorem pilotGrazingPointVelocity_frozen {F : EinsteinFlow c} {J : SeedPilotAnnulus B} {ρ : ℝ}
    {a : Param → List (ℝ → Factor)}
    {V : Component → Component → Fin (m+1) → Time → Space3 → Space3 → ℂ}
    {n : ℕ} {S : ℕ × ℕ → ℝ} {T : ℕ → ℝ} (hT : ∀ i, 0 ≤ T i)
    (h : ∀ᶠ l : ℝ in atTop, ∀ β ∈ cthickening ρ (closedBall center B.r),
      ∀ t ∈ Icc 0 J.T, ∀ y p : Space3, ∀ i j, ∀ d, ∀ U : ℕ → ℝ, (∀ r, 0 ≤ U r) →
        PilotGrazingSymbolBounds l d 0 0 0 (U+T) (pilotGrazingLower l V β t y p i j))
    (hτ : 0 < τ) (L : ℕ) {W : ℝ} (hW : 1 ≤ W)
    (ha : ∀ β ∈ cthickening ρ (closedBall center B.r), (a β).length ≤ L ∧
        ∀ t, |t| < τ/2 → ∀ g ∈ a β, FlightFrameShift b W (g t) ∧
          DifferentiableAt ℝ (fun s => (g s).1) t ∧ DifferentiableAt ℝ (fun s => (g s).2) t ∧
          ‖deriv (fun s => (g s).1) t‖ ≤ W ∧ ‖deriv (fun s => (g s).2) t‖ ≤ W)
    (hPrice : PilotGrazingPointVelocity F J (cthickening ρ (closedBall center B.r)) a V n 0 0 0 S {1}) :
    PilotGrazingFrozenTest F J ρ n S := by
  refine ⟨L, W, hW, ?_⟩
  intro D hD R hR E hE d hd T₀ hT₀
  have hBudget (i : ℕ) : 0 ≤ (T₀ + T) i := add_nonneg (hT₀ i) (hT i)
  obtain ⟨M, hM, hPoint⟩ := hPrice D hD R hR E hE d hd (T₀ + T) hBudget
  refine ⟨d, hd, 0, T, hT, M, hM, ?_⟩
  filter_upwards [h, hPoint] with l hBounds hVelocity
  intro θ t y p m hθ ht hy _ _ _ β hβ Y hY
  have hβIn := closedBall_subset_cthickening hθ ρ hβ
  have hHalf : |t| < τ / 2 := abs_lt.mpr
    ⟨(neg_neg_of_pos (half_pos hτ)).trans_le ht.1, ht.2.trans_lt (J.cap.trans_le (min_le_right ..))⟩
  obtain ⟨hLength, hShifts⟩ := ha β hβIn
  refine ⟨a β, hLength, hShifts t hHalf, ?_⟩
  intro list P hP hP₀ hP₁ U hU k u _ hk hk' _ hu A hA hBound
  refine ⟨pilotGrazingLower l V β t y k, fun i j => hBounds β hβIn t ht y k i j d T₀ hT₀, ?_⟩
  intro w hw
  have hTest := hVelocity β hβIn t ht y k hy hk hk' Y hY hP hP₀ hP₁ U hU A hA hBound
    (amplitudePoint hu) w hw u hu rfl 1 (Set.mem_singleton 1)
  simpa only [one_smul, pow_zero, mul_one] using hTest


end QG.Scalar.Measurements.Stations
