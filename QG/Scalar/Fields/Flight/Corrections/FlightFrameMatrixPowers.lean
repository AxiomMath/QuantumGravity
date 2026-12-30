import QG.Scalar.Fields.Flight.Columns.FlightFrameMatrix
import QG.Scalar.Fields.Flight.Corrections.FlightFrameScaledCompare

/-! Each repeated principal error of the elliptic inverse gains
two powers of the incoming scale. -/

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

namespace FlightFrameMatrix

theorem pow (h : FlightFrameMatrix I d L P p) (hI : IsOpen I) (m : ℕ) :
    FlightFrameMatrix I (d*m)
      (fun t l => L t l ^ m) (fun t x k => P t x k ^ m) (fun k => p k ^ m) := by
  induction m with
  | zero =>
    simp only [pow_zero,Nat.cast_zero,mul_zero]
    exact one (ι := ι) hI
  | succ m ih =>
    simp only [pow_succ,Nat.cast_succ,mul_add,mul_one]
    exact ih.mul h hI

omit [Fintype ι] [DecidableEq ι] in
theorem tail (h : FlightFrameMatrix I d L 0 p) :
    ∃ X : E → Space3 → Space3 → Values, FlightFrameMatrix I (d-1)
      (fun t l => (l:ℂ)^2 • L t l) X 0 := by
  choose U hU h₀ using fun i j => h i j
  refine ⟨fun t x k => Matrix.of fun i j => U i j 1 t x k,?_⟩
  intro i j
  exact ⟨_,(hU i j).tail (h₀ i j),fun _ _ _ _ _ => rfl⟩

theorem power_price (h : FlightFrameMatrix I d L 0 p)
    (hI : IsOpen I) (hK : IsCompact K) (hKI : K ⊆ I)
    (m : ℕ) (i j : ι) :
    FlightFrameApproximation K (2*m) (fun t l => (L t l ^ m) i j) 0 := by
  obtain ⟨X,hX⟩ := h.tail
  obtain ⟨V,hV,_⟩ := FlightFrameMatrix.pow hX hI m i j
  have hScaled (t : E) (l : ℝ) :
      (((l:ℂ)^2 • L t l) ^ m) i j = (l:ℂ)^(2*m) • (L t l ^ m) i j := by
    have hPower (z : ℂ) (A : Operators) (n : ℕ) : (z • A)^n = z^n • A^n := by
      induction n with
      | zero => rw [pow_zero,pow_zero,pow_zero,one_smul]
      | succ n ih =>
        rw [pow_succ,ih,pow_succ z,pow_succ A]
        apply Matrix.ext
        intro u v
        simp only [Matrix.mul_apply,Matrix.smul_apply,Finset.smul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        apply ContinuousLinearMap.ext
        intro w
        change z^n • ((A^n) u b (z • A b v w)) = (z^n*z) • ((A^n) u b (A b v w))
        rw [map_smul,smul_smul]
    rw [hPower,pow_mul,Matrix.smul_apply]
  simp only [hScaled] at hV
  exact hV.decay hK hKI

end FlightFrameMatrix

end QG.Scalar.Fields
