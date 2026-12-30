import QG.Scalar.Fields.Flight.Time.FlightFrameTimeLoadTests
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeLoadSum
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeEliminate
import QG.Scalar.Fields.Flight.Time.FlightFrameTimeJetPrice

/-! A sharp-band load bound gives a measured real pairing on the
actual derivative of the stationary graph. -/

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate Matrix

namespace QG.Scalar.Fields

open ScalarModel Boson Canonical Canonical.BH.RegularFlow QG.Geometry QG.Scalar.Geometry
open QG.Scalar.Geometry.Dirichlet Matrix QG.Geometry.Hamiltonian

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2200000

local notation "Jet" => ValueCoordinates × (RateIndex → ℝ)
local notation "Config" => Component ⊕ AuxiliarySlot
local notation "Index" => Component ⊕ ((Config) × Option Axis)
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Trial" => AuxiliarySlot → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Data" => (Index) → FourierLp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
  {c : Constants} {z : E → Space3 → Jet} {H : E → Space3 → DensityValues}

open private tangent_vectorField_smooth from QG.Scalar.Geometry.Flow.TangentLaws

theorem flight_frame_time_load_recover (B : StationaryEnergy c) {U : Out} {V : In}
    (hU : ∀ (u : amplitudeSpace) (a : Component), ⇑(U u a) =ᵐ[volume] fun k => frameRep u.val k a)
    (hV : ∀ v : Slots, ∀ᵐ k ∂volume,
      frameRep (V v).val k = radialMeshFibreProjection k (fun a => v a k)) :
    ∃ r₀ > (0:ℝ), ∃ C ≥ (1:ℝ), ∀ {y : Amp}, inBall B.radius y → SmoothEnergy y →
    xNorm 2 y ≤ r₀ → let z := flightFrameBase c y (B.lift y)
    (∀ i j, Measurable (flightFrameJetEntry c z i j) ∧
      ∃ M : ℝ, ∀ x, ‖flightFrameJetEntry c z i j x‖ ≤ M) →
    ∀ {l L δ A : ℝ}, 2 ≤ l → 0 ≤ L → 0 < δ → δ ≤ 1 → 0 ≤ A → A * δ ≤ L →
    ∀ (u : Trial), (∀ j, flightFrameBandCut l (u j) = u j) →
    ∀ (i : Config) (a : Axis) (g : FourierLp) (r : ℝ) (w : amplitudeSpace),
    let T := flightFrameLoad c z (flightFrameJetSpectrum l 0 0 u) + r • flightFrameTimeSource i a g
    (∀ j, ∀ᵐ k ∂volume, ‖T (.inr (.inr j,none)) k‖ ≤ A) →
    FlightFrameFourierError c U V l δ L T w →
    ∀ v : Amp, SmoothEnergy v → let q := coordinates 2 (vectorField v)
      |2 * (pairAmp (flightFrameRestore c l w) v).re +
        r * flightFrameTimeReading i a g (q,fderiv ℝ B.w (coordinates 2 y) q)| ≤
          C * L * (xNorm 2 (vectorField v) + xNorm 3 v) := by
  obtain ⟨d,hd,load⟩ := flight_frame_time_load_sum B
  obtain ⟨d',hd',K,hK,elim⟩ := flight_frame_time_eliminate B
  obtain ⟨D,hD,test⟩ := flight_frame_time_load_tests hU hV
  have hK₀ := zero_le_one.trans hK
  have hD₀ := zero_le_one.trans hD
  refine ⟨min d d',lt_min hd hd',(1+K)*D,
    one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right hK₀) hD,?_⟩
  intro y hy hs hSmall z hz l L δ A hl hL hδ hδ' hA hsmall u hu i a g r w T low price
  obtain ⟨b,hb⟩ := flight_frame_time_trial_spectrum hl hu
  obtain ⟨aux,free⟩ := test hl hL hδ hδ' hA hsmall T w low price
  let f := flightFrameJetSpectrum l 0 0 u
  let P := r • flightFrameTimeReading i a g
  let p := coordinates 2 y
  let H := fderiv ℝ (fderiv ℝ B.A) (p,B.w p)
  have hLoad {v : Amp} (hv : SmoothEnergy v) (b' : Auxiliary 2) :
      Integrable (flightFrameTimeLoadSum T v b') ∧
      (∫ x, flightFrameTimeLoadSum T v b' x) =
        H (0,b) (coordinates 2 v,b') + P (coordinates 2 v,b') :=
    load hy hs (le_min_iff.mp hSmall).1 hz b f hb i a g r hv b'
  have hDL := mul_nonneg hD₀ hL
  have penalty {u : Amp} (hu : SmoothEnergy u) := elim hy hs (le_min_iff.mp hSmall).2 b P hDL (by
    intro d hd
    have h := (hLoad x_zero (includeAux 2 d)).2
    rw [coordinates_zero] at h
    rw [← h]
    exact aux d hd) hu
  intro v hv q
  have hGap (k : Space3) (hk : ‖k‖ < 1) : flightFrameRestore c l w k = 0 := by
    have hOut : k ∉ {z : Space3 | 1 ≤ ‖z‖ ∧ ‖z‖ ≤ l^4} := fun h => hk.not_ge h.1
    simp only [flightFrameRestore,toEnergy,weightedAmp,indicator_of_notMem hOut,smul_zero]
  obtain ⟨hi,hpair⟩ := flight_frame_symplectic_read
    ((flight_frame_restore c (one_le_two.trans hl)).1 w) hv hGap
  change Integrable (flightFramePairing (flightFrameRestore c l w) (vectorField v)) at hi
  change 2 * (pairAmp (flightFrameRestore c l w) v).re =
    ∫ x, flightFramePairing (flightFrameRestore c l w) (vectorField v) x at hpair
  have hv' := tangent_vectorField_smooth hv
  obtain ⟨hi',he⟩ := hLoad hv' 0
  have hFree := free v hv
  change |∫ x, flightFramePairing (flightFrameRestore c l w) (vectorField v) x +
    flightFrameTimeLoadSum T (vectorField v) 0 x| ≤ _ at hFree
  rw [integral_add hi hi',← hpair,he] at hFree
  let t := fderiv ℝ B.w p q
  have hsum : P (q,t) = P (q,0) + P (0,t) := by rw [← map_add]; simp
  let R := 2 * (pairAmp (flightFrameRestore c l w) v).re
  let Z := xNorm 2 (vectorField v) + xNorm 3 v
  change |R + P (q,t)| ≤ _
  rw [show R + P (q,t) = R + (H (0,b) (q,0) + P (q,0)) -
    (H (0,b) (q,0) - P (0,t)) by rw [hsum]; ring]
  refine (abs_sub _ _).trans ((add_le_add hFree (penalty hv')).trans ?_)
  calc
    _ ≤ D*L*Z + K*(D*L)*Z := add_le_add le_rfl
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (xNorm_nonneg ..)) (mul_nonneg hK₀ hDL))
    _ = _ := by unfold Z; ring

end QG.Scalar.Fields
