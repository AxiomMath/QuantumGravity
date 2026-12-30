import QG.Scalar.Fields.Flight.Screen.FlightFrameWeakVelocity
import QG.Scalar.Fields.Flight.Columns.FlightFrameLoadTests
import QG.Scalar.Fields.Flight.Grazing.FlightGrazingStrip
import QG.Scalar.Fields.Flight.Screen.FlightFrameRegular

/-! A uniform test for the generator in physical coordinates. The
same parameter neighborhood works for the moving and frozen tests.
The phase and representative are chosen after all the constants. -/

noncomputable section

open Filter MeasureTheory Set Metric
open scoped SchwartzMap Matrix

namespace QG.Scalar.Fields

open ScalarModel ScalarModel.Null Boson Canonical Canonical.BH.RegularFlow QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet QG.Scalar.Laboratory QG.Scalar.Laboratory.NativePilotAdmission QG.Scalar.Measurements.Stations
open Barriers (modes)

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

attribute [local instance] flightFrameTopology

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)
local notation "Env" => 𝓢(Space3, ℂ)
local notation "Tensor" => Axis → Axis → Env

local notation "Phase" => Space3 × Space3
local notation "Mat" => Matrix (Fin 3) (Fin 3) ℂ
local notation "Poly" => MvPolynomial (Fin 3) ℂ

open QG.Scalar.Laboratory.PilotGrazingAmbient

private theorem enlarge_symbol {l d : ℝ} (hl : 1 ≤ l) {k j i : ℕ} (hji : j ≤ i)
    {order : ℕ → ℕ} {T U : ℕ → ℝ} (hT : ∀ n, 0 ≤ T n) (hTU : T ≤ U)
    {D : Phase → ℂ} (hD : PilotGrazingSymbolBounds l d k j order T D) :
    PilotGrazingSymbolBounds l d k i order U D := by
  refine ⟨hD.1,fun n p hp => (hD.2.1 n p hp).trans (hTU n),?_⟩
  intro n p hp
  have h₀ := zero_le_one.trans hl
  exact (hD.2.2 n p hp).trans (mul_le_mul
    (mul_le_mul_of_nonneg_left (hTU n) (pow_nonneg h₀ _))
    (pow_le_pow_right₀ (le_add_of_nonneg_right (norm_nonneg _)) (by omega))
    (by positivity) (mul_nonneg (pow_nonneg h₀ _) ((hT n).trans (hTU n))))

/-- On the signed strip take r = 8 for transport or r = 0 for
the two frozen carriers. Only the errors of the explicit spatial
fluxes and of a single trial auxiliary enter this estimate. -/
theorem flight_frame_spatial_velocity {c : Constants} (F : EinsteinFlow c) {τ : ℝ}
    (hτ : 0 < τ) :
    ∃ cap > (0:ℝ), ∀ {x : Realized c} {e : Canonical.Background x}
      {χ : Test} {hχ : Completion χ} {b : ℝ} {center : Param}
      (B : SeedBox e hχ b τ center), e.flow = F.flow → e.lift = F.base.lift →
    (∀ θ ∈ closedBall center B.r, xNorm 6 (energyData c (B.z θ)) < cap) →
    ∃ ρ > (0:ℝ), cthickening ρ (closedBall center B.r) ⊆ B.V ∩ {θ : Param | 0 < θ.1} ∧
    ∀ {R M : ℝ}, 1 ≤ R → 1 ≤ M → ∀ n k : ℕ, ∀ {d : ℝ}, 0 < d →
    ∀ (order : ℕ → ℕ) (U T : ℕ → ℝ), (∀ j, 0 ≤ U j) → (∀ j, 0 ≤ T j) →
    ∀ S : ℕ × ℕ → ℝ, (∀ j, 0 ≤ S j) →
    ∃ K ≥ (1:ℝ), ∀ r : ℕ, ∀ {l t : ℝ}, 1 ≤ l → |t| < τ →
    ∀ θ ∈ cthickening ρ (closedBall center B.r),
    let y := F.flow (energyData c (seedLabel c χ θ)) t
    ∀ {p q : Space3} {m A : amplitudeSpace} {D : Phase → ℂ} {G : Component → Component → Phase → ℂ}
      {j : ℕ}, j ≤ 2 → PilotGrazingSymbolBounds l d k j order U D →
    (∀ i j, PilotGrazingSymbolBounds l d k 0 order T (G i j)) →
    FlightFrameSymbol n S l p q D G m A →
    ∀ {Y P' : FrameOp} {Q : List (Factor)} {V : Tangent}, FlightFrameAt b R Y Q V → ‖P'‖ ≤ R →
    ∀ η : ℂ, ‖η‖ = 1 → ∀ {z : Amp} (hz : Amplitude z), amplitudePoint hz = m →
    let v := flightFrameSeed c V l (η • z)
    let W := flightFrameVelocity c l (flightFrameInverse Y Q) P' η m A
    FlightFrameResidual c y (e.lift y) v W (M*(l⁻¹)^(2*r+20)) →
    normAmp (W - vectorField (F.gradient.linearization y v)) ≤ K*(l⁻¹)^r := by
  obtain ⟨δ,hδ,weak⟩ := flight_frame_weak_velocity F.gradient
  obtain ⟨C,hC,load⟩ := flight_frame_load_tests
  obtain ⟨_,_,_,cap,_,_,hSize,_,hcap,strip⟩ :=
    flight_grazing_strip F hτ (lt_min hδ F.gradient.positive)
  refine ⟨cap,hcap,?_⟩
  intro x e χ hχ b center B hFlow hLift hSmall
  obtain ⟨ρ,hρ,_,_,hIn,kernel,_⟩ := strip B hSmall
  refine ⟨ρ,hρ,hIn,?_⟩
  intro R M hR hM n k d hd order U T hU hT S hS
  have hUT : U ≤ U+T := fun i => le_add_of_nonneg_right (hT i)
  have hTU : T ≤ U+T := fun i => le_add_of_nonneg_left (hU i)
  obtain ⟨K,hK,estimate⟩ := weak hR (one_le_mul_of_one_le_of_one_le hC hM) n k hd order
    (U+T) (fun i => add_nonneg (hU i) (hT i)) S hS
  refine ⟨K,hK,?_⟩
  intro r l t hl ht θ hθ y p q m A D G j hj hD hG hSym Y P' Q V hFrame hP' η hη z hz heq v W h
  have hs : SmoothEnergy y := by
    have h := ((flight_frame_regular B).1 (θ,t) ⟨hIn hθ,abs_lt.mp ht⟩).2
    dsimp only at h
    rw [hFlow,B.label θ (hIn hθ).1] at h
    exact h
  have h₆ : xNorm 6 y < min δ F.gradient.radius :=
    ((kernel θ hθ).2.2 t ht.le).trans_lt hSize
  have hy : inBall F.gradient.radius y :=
    ⟨hs 2,(lower_X (by decide) (hs 6)).2.trans_lt (lt_min_iff.mp h₆).2⟩
  have h₄ : xNorm 4 y ≤ δ := (lower_X (by decide) (hs 6)).2.trans (lt_min_iff.mp h₆).1.le
  apply estimate r hl hy hs h₄ (enlarge_symbol hl hj hU hUT hD)
    (fun i j => enlarge_symbol hl le_rfl hT hTU (hG i j)) hSym hFrame hP' η hη hz heq
  rw [hLift] at h
  have h₀ := zero_le_one.trans hl
  have hL := mul_nonneg (zero_le_one.trans hM) (pow_nonneg (inv_nonneg.mpr h₀) (2*r+20))
  simpa only [mul_assoc] using load hL h

end QG.Scalar.Fields
