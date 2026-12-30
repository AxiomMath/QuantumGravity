import QG.Scalar.Fields.Flight.Columns.FlightFramePacketAct
import QG.Scalar.Fields.Flight.Columns.FlightFrameWindowSeriesAction
import QG.Scalar.Fields.Flight.Corrections.FlightFrameScaledCompare

noncomputable section

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace FourierTransform ContDiff ENNReal ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Scalar.Geometry

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3000000

local notation "FrameOp" => amplitudeSpace →L[ℝ] amplitudeSpace

open scoped Matrix
local notation "Op" => FourierLp →L[ℂ] FourierLp
local notation "Slots" => Component → FourierLp
local notation "Block" => Matrix Component Component (Op)
local notation "Mat" => Matrix Component Component ℂ
local notation "Out" => amplitudeSpace →L[ℂ] (Slots)
local notation "In" => (Slots) →L[ℂ] amplitudeSpace

local notation "Split" => Bool → Block
local notation "Plane" => Bool → Mat

open Boson.TensorTests

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {I K : Set E}
local notation "Symbol" => Space3 → Space3 → ℂ

theorem flight_frame_polynomial_test (hK : IsCompact K) (hKI : K ⊆ I)
    {A : E → ℝ → Block} {H : E → Space3 → Space3 → Mat}
    (h : FlightFrameMatrix I 0 A H 0) (N : ℕ) :
    ∃ G : Component → Component → Fin (N+1) → E → Symbol,
      (∀ i j r, FlightFrameSeparable I (G i j r) 0) ∧
      (∀ i j, ∀ t ∈ I, ∀ x k, k ≠ 0 → G i j 0 t x k = H t x k i j) ∧
      ∀ i, FlightFrameTestBound K (2*(N+1)) (fun t l u =>
        flightFrameAct (A t l) u i - ∑ j, flightFrameWindowSeriesOp l (fun r => G i j r t) (u j)) := by
  choose U hU h₀ using fun i j => h i j
  let G (i j : Component) (r : Fin (N+1)) : E → Symbol := U i j r.val
  refine ⟨G, ?_, ?_, ?_⟩
  · intro i j r
    have hSep := (hU i j).sep r.val
    change FlightFrameSeparable I (G i j r) (if r.val = 0 then (0 : Space3 → ℂ) else 0) at hSep
    simpa only [ite_self] using hSep
  · intro i j t ht x k hk
    exact h₀ i j t ht x k hk
  · intro i
    have hEntry (j : Component) : FlightFrameTestBound K (2*(N+1)) (fun t l u =>
        A t l i j (u j) - flightFramePolynomial (U i j) (N+1) t l (u j)) := by
      obtain ⟨M, C, hC, hBound⟩ := (hU i j).price K hK hKI (N+1)
      exact ⟨M, C, hC, fun t ht l hl p hp hp' u L hL hu => hBound t ht hl p hp hp' (hu j)⟩
    refine (FlightFrameTestBound.sum hEntry).congr ?_
    intro t ht l hl u
    rw [flightFrameAct, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j hj
    have hSeries : flightFrameWindowSeriesOp l (fun r => G i j r t) =
        flightFramePolynomial (U i j) (N+1) t l := by
      unfold flightFrameWindowSeriesOp flightFramePolynomial
      exact Fin.sum_univ_eq_sum_range
        (fun r : ℕ => ((l : ℂ)⁻¹)^(2*r) • flightFrameWindowOp (U i j r t) l) (N+1)
    rw [hSeries]

theorem flight_frame_reflected_test (hK : IsCompact K) (hKI : K ⊆ I)
    {A : E → ℝ → Block} {H : E → Space3 → Space3 → Mat} {n : ℕ} {d : ℝ}
    (h : FlightFrameMatrix I d (fun t l => (l:ℂ)^(2*n) • A t l) H 0) (i : Component) :
    FlightFrameTestBound K (2*n) (fun t l u =>
      flightFrameAct (A t l) (fun j => flightFrameJ (u j)) i) := by
  unfold flightFrameAct
  apply FlightFrameTestBound.sum
  intro j
  obtain ⟨U, hU, _⟩ := h i j
  have hDecay : FlightFrameApproximation K (2*n) (fun t l => A t l i j) 0 :=
    hU.decay hK hKI
  obtain ⟨M, C, hC, hBound⟩ := hDecay
  refine ⟨M, C, hC, ?_⟩
  intro t ht l hl p hp hp' u L hL hu
  have hMate := (hu j).mate flight_frame_J.1.1
  simpa only [Pi.zero_apply, zero_apply, sub_zero] using
    hBound t ht hl (-p) (by simpa only [norm_neg] using hp)
      (by simpa only [norm_neg] using hp') hMate

end QG.Scalar.Fields
