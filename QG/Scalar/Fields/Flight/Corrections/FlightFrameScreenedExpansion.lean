import QG.Scalar.Fields.Flight.Corrections.FlightFrameScreenedPair
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansionScale

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

open QG.Scalar.Geometry
open scoped Convolution ENNReal

open scoped FourierTransform ComplexConjugate

local notation "Op" => FourierLp →L[ℂ] FourierLp

open Boson Boson.TensorTests

local notation "Slots" => Component → FourierLp
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace
local notation "Mate" => FourierLp →L[ℝ] FourierLp
local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace
local notation "Factor" => (FrameOp) × (FrameOp)

variable {ι : Type} [Fintype ι]

local notation "Mat" => Matrix Component Component ℂ

theorem flight_frame_screened_expansion {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {I : Set E} (hI : IsOpen I) (i j : ι → Component) {p : ι → E → Function3}
    {a : ι → Space3 → ℂ} {m : ℕ} (hm : 1 ≤ m) (hp : ∀ r, FlightFrameCoefficient I (p r))
    (ha : ∀ r, ContDiffOn ℝ ∞ (a r) {0}ᶜ) (b c : Component) :
    ∃ U : ℕ → E → Space3 → Space3 → ℂ,
      FlightFrameExpansion I (-(m:ℝ))
        (fun t l => (l:ℂ)^(2*m) • flightFrameScreenedPair m i j (fun r => p r t) a b c) U 0 ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 →
        U 0 t x k = flightFrameScreenedSymbol m i j (fun r => p r t x) a k b c := by
  let S (u v : Component) := flightFrameMomentumOp (fun k => screenCoordinate v k u)
  let Z (l : ℝ) := (l : ℂ) ^ (2 * m)
  let P (r : ι) (t : E) := flightFramePositionOp (fun x => (p r t x : ℂ))
  let M (r : ι) := flightFrameMomentumOp (flightFrameAngularHigh (a r) m)
  let N (r : ι) := flightFrameMomentumOp (fun k => conj (flightFrameAngularHigh (a r) m k))
  let L (r : ι) (t : E) := P r t ∘L flightFrameFlip (M r)
  let R (r : ι) (t : E) := N r ∘L P r t
  let X (r : ι) (t : E) (l : ℝ) :=
    S b (i r) ∘L (Z l • L r t) ∘L S (j r) c +
      S b (j r) ∘L (Z l • R r t) ∘L S (i r) c
  let s (r : ι) (t : E) (x k : Space3) :=
    screenCoordinate (i r) k b *
        ((p r t x : ℂ) * conj (flightFrameAngularSymbol (a r) m (-k))) *
        screenCoordinate c k (j r) +
      screenCoordinate (j r) k b *
        (conj (flightFrameAngularSymbol (a r) m k) * (p r t x : ℂ)) *
        screenCoordinate c k (i r)
  have hSides (u v : Component) {T : E → Op}
      {A : ℕ → E → Space3 → Space3 → ℂ}
      (hA : FlightFrameExpansion I (-(m : ℝ)) (fun t l => Z l • T t) A 0) :
      ∃ B : ℕ → E → Space3 → Space3 → ℂ,
        FlightFrameExpansion I (-(m : ℝ))
          (fun t l => S b u ∘L (Z l • T t) ∘L S v c) B 0 ∧
        ∀ t ∈ I, ∀ x k, k ≠ 0 →
          B 0 t x k = screenCoordinate u k b * A 0 t x k * screenCoordinate c k v := by
    obtain ⟨D, hD, hD₀⟩ := hA.compose (flight_frame_screen_expansion hI c v) hI
    obtain ⟨B, hB, hB₀⟩ := (flight_frame_screen_expansion hI u b).compose hD hI
    refine ⟨B, ?_, ?_⟩
    · simpa only [add_zero, zero_add, zero_mul, mul_zero] using hB
    · intro t ht x k hk
      rw [hB₀ t ht x k hk, hD₀ t ht x k hk]
      simp only [flightFrameLeading, ite_true, mul_assoc]
  have hTerm (r : ι) : ∃ H : ℕ → E → Space3 → Space3 → ℂ,
      FlightFrameExpansion I (-(m : ℝ)) (X r) H 0 ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 → H 0 t x k = s r t x k := by
    obtain ⟨A, B, hA, hB, h₀⟩ := flight_frame_high_pair hI (hp r) (ha r) hm
    obtain ⟨C, hC, hC₀⟩ := hSides (i r) (j r) (T := L r) hA
    obtain ⟨D, hD, hD₀⟩ := hSides (j r) (i r) (T := R r) hB
    refine ⟨fun n t x k => C n t x k + D n t x k, ?_, ?_⟩
    · simpa only [zero_add] using hC.add hD hI
    · intro t ht x k hk
      change C 0 t x k + D 0 t x k = s r t x k
      rw [hC₀ t ht x k hk, hD₀ t ht x k hk, (h₀ t ht x k hk).1, (h₀ t ht x k hk).2]
  choose H hH hH₀ using hTerm
  have hSum := FlightFrameExpansion.sum Finset.univ hI (fun r _ => hH r)
  have hScaled := hSum.scale hI ((2 : ℂ)⁻¹)
  refine ⟨fun n t x k => (2 : ℂ)⁻¹ * ∑ r, H r n t x k,
    hScaled.congr ?_ (fun _ _ _ _ _ _ => rfl) ?_, ?_⟩
  · intro t ht l hl
    change Z l • ((2 : ℂ)⁻¹ • ∑ r,
      (S b (i r) ∘L L r t ∘L S (j r) c + S b (j r) ∘L R r t ∘L S (i r) c)) =
      (2 : ℂ)⁻¹ • ∑ r, X r t l
    rw [smul_comm (Z l) ((2 : ℂ)⁻¹), Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun r _ => by
      simp only [X, smul_add, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul]
  · intro k hk
    simp
  · intro t ht x k hk
    unfold flightFrameScreenedSymbol
    exact congrArg (((2 : ℂ)⁻¹) * ·) (Finset.sum_congr rfl fun r _ => hH₀ r t ht x k hk)

end QG.Scalar.Fields
