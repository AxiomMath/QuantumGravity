import QG.Scalar.Fields.Flight.Corrections.FlightFrameMatrixPowers
import QG.Scalar.Fields.Flight.Columns.FlightFrameSolveAlgebra

/-! A finite solve on the true auxiliary Hessian. The principal
identity holds off zero, and the residual order is chosen before
the incoming moment bounds. -/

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
open scoped InnerProductSpace

local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I K : Set E} {F G : E → Symbol} {a b : Space3 → ℂ}

variable {d e : ℝ}

local notation "W" => flightFrameWindowOp
local notation "Coefficients" => ℕ → E → Symbol
local notation "Operator" => E → ℝ → Op

variable {A B : E → ℝ → Op} {U V : ℕ → E → Symbol}

open scoped Topology

open scoped Matrix

variable {ι κ ν : Type*}

variable [Fintype ι] [DecidableEq ι]

local notation "Operators" => Matrix ι ι (Op)
local notation "Values" => Matrix ι ι ℂ

variable {L : E → ℝ → Matrix ι ι (Op)} {P : E → Space3 → Space3 → Matrix ι ι ℂ}
  {p : Space3 → Matrix ι ι ℂ}

variable {N : E → ℝ → Matrix ι ι (Op)}
  {Q : E → Space3 → Space3 → Matrix ι ι ℂ} {q : Space3 → Matrix ι ι ℂ}

theorem FlightFrameMatrix.solve (h : FlightFrameMatrix I 2 L P p)
    (g : FlightFrameMatrix I (-2) N Q q) (hI : IsOpen I)
    (hPQ : ∀ t ∈ I, ∀ x k, k ≠ 0 → P t x k * Q t x k = 1)
    (hpq : ∀ k, k ≠ 0 → p k * q k = 1) (m : ℕ) :
    let S := fun t l => flightFrameApproxInverse (L t l) (N t l) (m+1)
    FlightFrameMatrix I (-2) S Q q ∧
    ∀ {K : Set E}, IsCompact K → K ⊆ I → ∀ i j,
      FlightFrameApproximation K (2*(m+1)) (fun t l => (1 - L t l * S t l) i j) 0 := by
  intro S
  let D := fun t l => 1 - L t l * N t l
  have hD : FlightFrameMatrix I 0 D 0 0 := by
    have hMul := h.mul g hI
    rw [add_neg_cancel] at hMul
    refine ((FlightFrameMatrix.one hI).sub hMul hI).congr
      (fun _ _ _ _ => rfl) (fun t ht x k hk => ?_) (fun k hk => ?_)
    · rw [hPQ t ht x k hk,sub_self]
      rfl
    rw [hpq k hk,sub_self]
    rfl
  constructor
  · have hSum (n : ℕ) : FlightFrameMatrix I 0
        (fun t l => ∑ j ∈ Finset.range (n+1), (D t l)^j)
        (fun _ _ _ => 1) (fun _ => 1) := by
      induction n with
      | zero =>
        simp only [Finset.sum_range_succ,Finset.sum_range_zero,pow_zero,zero_add]
        exact FlightFrameMatrix.one hI
      | succ n ih =>
        have hPow := hD.pow hI (n+1)
        simp only [zero_mul,Pi.zero_apply,zero_pow (Nat.succ_ne_zero n)] at hPow
        simpa only [Finset.sum_range_succ,add_zero] using ih.add hPow hI
    have hS := g.mul (hSum m) hI
    simp only [add_zero,mul_one] at hS
    exact hS
  intro K hK hKI i j
  refine (FlightFrameApproximation.of_eq ?_).trans (hD.power_price hI hK hKI (m+1) i j)
  intro t _ l _
  exact congrArg (· i j) (flight_frame_solve_algebra (L t l) (N t l) (m+1)).1

end QG.Scalar.Fields
