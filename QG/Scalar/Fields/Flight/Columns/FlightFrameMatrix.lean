import QG.Scalar.Fields.Flight.Corrections.FlightFramePrincipal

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

def FlightFrameMatrix (I : Set E) (d : ℝ) (L : E → ℝ → Matrix ι κ (Op))
    (P : E → Space3 → Space3 → Matrix ι κ ℂ) (p : Space3 → Matrix ι κ ℂ) : Prop :=
  ∀ i j, FlightFramePrincipal I d (fun t l => L t l i j)
    (fun t x k => P t x k i j) (fun k => p k i j)

namespace FlightFrameMatrix

variable {L : E → ℝ → Matrix ι κ (Op)} {P : E → Space3 → Space3 → Matrix ι κ ℂ}
  {p : Space3 → Matrix ι κ ℂ} {R : E → ℝ → Matrix κ ν (Op)}
  {Q : E → Space3 → Space3 → Matrix κ ν ℂ} {q : Space3 → Matrix κ ν ℂ}
  {T : E → ℝ → Matrix ι κ (Op)} {S : E → Space3 → Space3 → Matrix ι κ ℂ}
  {s : Space3 → Matrix ι κ ℂ}

theorem congr (h : FlightFrameMatrix I d L P p)
    (hA : ∀ t ∈ I, ∀ l, 2 ≤ l → T t l = L t l)
    (hF : ∀ t ∈ I, ∀ x k, k ≠ 0 → S t x k = P t x k)
    (ha : ∀ k, k ≠ 0 → s k = p k) : FlightFrameMatrix I d T S s := by
  intro i j
  exact (h i j).congr (fun t ht l hl => congrArg (· i j) (hA t ht l hl))
    (fun t ht x k hk => congrArg (· i j) (hF t ht x k hk))
    (fun k hk => congrArg (· i j) (ha k hk))

theorem zero (hI : IsOpen I) : FlightFrameMatrix (ι := ι) (κ := κ) I d 0 0 0 :=
  fun _ _ => .zero hI

theorem one [DecidableEq ι] (hI : IsOpen I) :
    FlightFrameMatrix (ι := ι) (κ := ι) I 0 (fun _ _ => 1) (fun _ _ _ => 1) (fun _ => 1) := by
  intro i j
  by_cases hij : i = j
  · simp only [Matrix.one_apply,hij,ite_true]
    exact .one hI
  simp only [Matrix.one_apply,ite_eq_right hij]
  exact .zero hI

theorem mul [Fintype κ] (h : FlightFrameMatrix I d L P p) (g : FlightFrameMatrix I e R Q q)
    (hI : IsOpen I) : FlightFrameMatrix I (d+e)
      (fun t l => L t l * R t l) (fun t x k => P t x k * Q t x k) (fun k => p k * q k) := by
  intro i j
  exact FlightFramePrincipal.sum hI fun b => (h i b).mul (g b j) hI

theorem add (h : FlightFrameMatrix I d L P p) (g : FlightFrameMatrix I d T S s)
    (hI : IsOpen I) : FlightFrameMatrix I d
      (fun t l => L t l + T t l) (fun t x k => P t x k + S t x k) (fun k => p k + s k) :=
  fun i j => (h i j).add (g i j) hI

theorem sub (h : FlightFrameMatrix I d L P p) (g : FlightFrameMatrix I d T S s)
    (hI : IsOpen I) : FlightFrameMatrix I d
      (fun t l => L t l - T t l) (fun t x k => P t x k - S t x k) (fun k => p k - s k) :=
  fun i j => (h i j).sub (g i j) hI

theorem scale (h : FlightFrameMatrix I d L P p) (hI : IsOpen I) (z : ℂ) :
    FlightFrameMatrix I d (fun t l => z • L t l)
      (fun t x k => z • P t x k) (fun k => z • p k) :=
  fun i j => (h i j).scale hI z

theorem flip (h : FlightFrameMatrix I d L P p) (hI : IsOpen I) :
    FlightFrameMatrix I d (fun t l => (L t l).map flightFrameFlip)
      (fun t x k => (P t x (-k)).map conj) (fun k => (p (-k)).map conj) :=
  fun i j => (h i j).flip hI

end FlightFrameMatrix

end QG.Scalar.Fields
