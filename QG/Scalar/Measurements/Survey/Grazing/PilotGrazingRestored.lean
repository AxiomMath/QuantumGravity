import QG.Scalar.Measurements.Survey.Grazing.PilotGrazingPointVelocity
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingThickVelocity
import QG.Scalar.Measurements.Survey.Launches.PilotGrazingThickWeak
import QG.Scalar.Fields.Flight.Columns.FlightFrameLoadTests
import QG.Scalar.Fields.Flight.Columns.FlightFrameWeak
import QG.Scalar.Fields.Flight.Columns.FlightFrameCarrierVelocity
import QG.Scalar.Geometry.Flow.CutLimit

/-! Pass from the spatial price on a restored Cartesian column to the velocity on
the actual pilot series. The installation fixes the thickening before this test. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped Topology ContDiff SchwartzMap Matrix

namespace QG.Scalar.Measurements.Stations

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet Fields QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Laboratory.PilotGrazingAmbient
open QG.Geometry QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4200000
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology

variable {c : Constants} {x : Realized c} {e : Canonical.Background x}
  {χ : Test} {hχ : Completion χ} {b τ : ℝ} {center : Param} {B : SeedBox e hχ b τ center}

local notation "Time" => Param × ℝ
local notation "Phase" => Space3 × Space3
local notation "Slots" => Component → FourierLp
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Symbol" => Space3 → Space3 → ℂ

/-- The two restored columns use the same carrier and the same ordered inverse. -/
def PilotGrazingRestored {N : ℕ} (F : EinsteinFlow c) (J : SeedPilotAnnulus B) (Z : Set Param)
    (a : Param → List (ℝ → Factor)) (V : In)
    (G : Component → Component → Fin (N+1) → Time → Symbol)
    (r : ℕ) (Λ : Set ℂ)
    (test : Constants → Amp → Aux → Amp → Amp → ℝ → Prop := FlightFrameResidual) : Prop :=
  ∀ D ≥ (0:ℝ), ∀ E ≥ (1:ℝ), ∃ m : ℕ, ∀ L ≥ (1:ℝ),
  ∃ M ≥ (1:ℝ), ∀ᶠ l : ℝ in atTop,
  ∀ β ∈ Z, ∀ t ∈ Icc 0 J.T, ∀ p : Space3, 1/2 ≤ ‖p‖ → ‖p‖ ≤ 2 →
  ∀ Y : ℝ → FrameOp, (∀ s, |s| < τ/2 → FlightFrameLogAt B β s D (Y s)) →
    let P := fun s => flightFrameInverse (Y s) ((a β).map (fun g => g s))
    DifferentiableAt ℝ P t → ‖P t‖ ≤ E → ‖deriv P t‖ ≤ E →
    ∀ u : Slots, (∀ i, FlightFrameMoment l p m (u i) L) →
    let W := V (flightFrameGeneratorOp l (flightFrameFrequency F χ (β,t))
      (fun i j k => G i j k (β,t)) u)
    let f := F.flow (energyData c (seedLabel c χ β)) t
    ∀ η ∈ Λ, test c f (F.base.lift f)
      (flightFrameRestore c l (P t (η • V u)))
      (flightFrameRestore c l (deriv P t (η • V u) + P t (η • (-Complex.I • W))))
      (M*(l⁻¹)^(2*r+20))

theorem pilotGrazingRestored_weak_velocity (F : EinsteinFlow c) (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center), e.flow = F.flow → e.lift = F.base.lift →
    ∀ {ρ : ℝ}, cthickening ρ (closedBall center B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} →
    (∀ β ∈ cthickening ρ (closedBall center B.r),
      xNorm 6 (energyData c (seedLabel c χ β)) < cap) →
    ∀ {I : Set (Time)}, IsOpen I →
    cthickening ρ (closedBall center B.r) ×ˢ Icc (-(τ/2)) (τ/2) ⊆ I →
    FlightFrameSeparable I (flightFrameFrequency F χ) (fun k => (‖k‖:ℂ)) →
    ∀ {V : In}, (∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k)) →
    ∀ {N : ℕ} {G : Component → Component → Fin (N+1) → Time → Symbol},
    (∀ i j r, FlightFrameSeparable I (G i j r) 0) →
    ∀ {J : SeedPilotAnnulus B} {Z : Set Param}, Z ⊆ cthickening ρ (closedBall center B.r) →
    ∀ {a : Param → List (ℝ → Factor)} {n k j r : ℕ}, r < n → j+k ≤ 2+n →
    ∀ {Λ : Set ℂ}, (∀ η ∈ Λ, ‖η‖ = 1) → PilotGrazingRestored F J Z a V G r Λ FlightFrameWeak →
    ∀ S : ℕ × ℕ → ℝ, (∀ i, 0 ≤ S i) → PilotGrazingPointVelocity F J Z a G n k j r S Λ := by
  obtain ⟨cap,hcap,price⟩ := pilotGrazingThickWeakVelocity F hτ
  refine ⟨cap,hcap,?_⟩
  intro x e χ hχ b center B hFlow hLift ρ hIn hSmall I hI hKI hF V hV N G hG J Z hZ
    a n k j r hr hk Λ hΛ loads S hS D hD R hR E hE d hd T hT
  let K := cthickening ρ (closedBall center B.r) ×ˢ Icc (-(τ/2)) (τ/2)
  have hK : IsCompact K := (isCompact_closedBall center B.r).cthickening.prod isCompact_Icc
  obtain ⟨A,hA,hWindow⟩ := flight_frame_window_bounds hI hK hKI hF hG
  have hTA (i : ℕ) : 0 ≤ (T+A) i := add_nonneg (hT i) (hA i)
  have hTle : T ≤ T+A := fun i => le_add_of_nonneg_right (hA i)
  have hAle : A ≤ T+A := fun i => le_add_of_nonneg_left (hT i)
  have hRE : 1 ≤ max R E := hR.trans (le_max_left ..)
  obtain ⟨m,hMass⟩ := loads D hD E hE
  obtain ⟨C,hC,L,hL,window⟩ := flight_frame_window_generator
    (I := I) (F := flightFrameFrequency F χ) (a := fun k => (‖k‖:ℂ)) (G := G)
    c hRE n hd (T+A) hTA S hS m
  obtain ⟨M,hM,hLoad⟩ := hMass L hL
  obtain ⟨Q,hQ,velocity⟩ := price B hFlow hLift hIn hSmall hRE hM n n hd 0 A A hA hA S hS
  refine ⟨C+Q,le_add_of_nonneg_of_le hC hQ,?_⟩
  filter_upwards [hWindow,hLoad,eventually_ge_atTop (1:ℝ)] with l hWindow' hLoad' hl
  intro β hβ t ht y p hy hp hp' Y hY list P hP hP₀ hP' U hU H hH hBound v w hw z hz hv η hη
  have ht' : |t| < τ/2 := by
    rw [abs_of_nonneg ht.1]
    exact ht.2.trans_lt (J.cap.trans_le (min_le_right ..))
  have hDate := ht'.trans (half_lt_self hτ)
  have hq : (β,t) ∈ K := ⟨hZ hβ,abs_le.mp ht'.le⟩
  obtain ⟨hTop,hLow⟩ := hWindow'.2 (β,t) hq (y,p) d n
  have hy' : y ≠ 0 := norm_pos_iff.mp (J.posRadius.trans_le hy.1)
  have hGerm := flight_frame_cone_germ F B hFlow hLift (hIn (hZ hβ)).1
    (abs_lt.mp hDate) hy' hp hp' hd hH
  obtain ⟨u,hu,huv,hW,transfer⟩ := window hV hl hI (hKI hq) hF hG y p H
    (flight_frame_symbol_enlarge hl hk hT hTle hBound)
    (flight_frame_symbol_enlarge hl le_rfl hA hAle hTop)
    (fun i j => flight_frame_symbol_enlarge hl le_rfl hA hAle (hLow i j).1) hGerm hw
  have hUnit := hΛ η hη
  have hFrame := hU.mono (le_max_left R E)
  apply transfer (hFrame.inverse (zero_le_one.trans hRE)).1 hUnit
    (vectorField_amplitude_bound (F.gradient.linearization_X _ _)).1 hr
  apply velocity r hl hDate β (hZ hβ) le_rfl hTop (fun i j => (hLow i j).1) hW hFrame
    (hP'.trans (le_max_right ..)) η hUnit hz hv
  let f := F.flow (energyData c (seedLabel c χ β)) t
  let W := V (flightFrameGeneratorOp l (flightFrameFrequency F χ (β,t))
    (fun i j k => G i j k (β,t)) u)
  rw [← hv]
  apply (flight_frame_weak_restore c f (e.lift f) hFrame l η hz W (deriv P t) _).mpr
  rw [hv,huv,hLift]
  exact hLoad' β hβ t ht p hp hp' Y hY hP hP₀ hP' u hu η hη

private theorem pilotGrazingResidual_weak {N r : ℕ} {F : EinsteinFlow c}
    {J : SeedPilotAnnulus B} {Z : Set Param} {a : Param → List (ℝ → Factor)} {V : In}
    {G : Component → Component → Fin (N+1) → Time → Symbol} {Λ : Set ℂ}
    (h : PilotGrazingRestored F J Z a V G r Λ) :
    PilotGrazingRestored F J Z a V G r Λ FlightFrameWeak := by
  obtain ⟨C, hC, load⟩ := flight_frame_load_tests
  intro D hD E hE
  obtain ⟨m, hMass⟩ := h D hD E hE
  refine ⟨m, fun L hL => ?_⟩
  obtain ⟨M, hM, hTests⟩ := hMass L hL
  refine ⟨C*M, one_le_mul_of_one_le_of_one_le hC hM, ?_⟩
  filter_upwards [hTests, eventually_ge_atTop (1:ℝ)] with l hTests' hl
  intro β hβ t ht p hp hp' Y hY P hP hP₀ hP' u hu W f η hη
  have hSize : 0 ≤ M*(l⁻¹)^(2*r+20) :=
    mul_nonneg (zero_le_one.trans hM) (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hl)) _)
  simpa only [FlightFrameWeak, mul_assoc] using load hSize
    (hTests' β hβ t ht p hp hp' Y hY hP hP₀ hP' u hu η hη)

theorem pilotGrazingRestored_velocity (F : EinsteinFlow c) (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center), e.flow = F.flow → e.lift = F.base.lift →
    ∀ {ρ : ℝ}, cthickening ρ (closedBall center B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} →
    (∀ β ∈ cthickening ρ (closedBall center B.r),
      xNorm 6 (energyData c (seedLabel c χ β)) < cap) →
    ∀ {I : Set (Time)}, IsOpen I →
    cthickening ρ (closedBall center B.r) ×ˢ Icc (-(τ/2)) (τ/2) ⊆ I →
    FlightFrameSeparable I (flightFrameFrequency F χ) (fun k => (‖k‖:ℂ)) →
    ∀ {V : In}, (∀ v : Slots, ∀ᵐ k ∂volume, frameRep (V v).val k =
      radialMeshFibreProjection k (fun a => v a k)) →
    ∀ {N : ℕ} {G : Component → Component → Fin (N+1) → Time → Symbol},
    (∀ i j r, FlightFrameSeparable I (G i j r) 0) →
    ∀ {J : SeedPilotAnnulus B} {Z : Set Param}, Z ⊆ cthickening ρ (closedBall center B.r) →
    ∀ {a : Param → List (ℝ → Factor)} {n k j r : ℕ}, r < n → j+k ≤ 2+n →
    ∀ {Λ : Set ℂ}, (∀ η ∈ Λ, ‖η‖ = 1) → PilotGrazingRestored F J Z a V G r Λ →
    ∀ S : ℕ × ℕ → ℝ, (∀ i, 0 ≤ S i) → PilotGrazingPointVelocity F J Z a G n k j r S Λ := by
  obtain ⟨cap, hcap, weak⟩ := pilotGrazingRestored_weak_velocity F hτ
  refine ⟨cap, hcap, ?_⟩
  intro x e χ hχ b center B hFlow hLift ρ hIn hSmall I hI hKI hF V hV N G hG J Z hZ
    a n k j r hr hk Λ hΛ loads
  exact weak B hFlow hLift hIn hSmall hI hKI hF hV hG hZ hr hk hΛ
    (pilotGrazingResidual_weak loads)

end QG.Scalar.Measurements.Stations
