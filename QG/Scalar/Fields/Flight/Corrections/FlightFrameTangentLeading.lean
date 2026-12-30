import QG.Scalar.Fields.Flight.Corrections.FlightFrameTangentSymbol
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpCoefficient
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

local notation "Symbol" => Space3 → Space3 → ℂ

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {I : Set E} {d : ℝ}

variable {ι : Type*}

local notation "Ix" => Bool × ι
local notation "Path" => E × ℝ → Symbol

variable {p q : ι → E → Function3}

theorem flight_frame_tangent_leading [FiniteDimensional ℝ E]
    (hp : ∀ i, FlightFrameCoefficient I (p i))
    (hq : ∀ i, FlightFrameCoefficient I (q i)) (v : (Ix) → ℂ) :
    ∃ U : (Ix) → Path,
      (∀ i, FlightFrameDegree (I ×ˢ (univ : Set ℝ)) 0 (U i) (fun _ => v i)) ∧
      ∀ t ∈ I, ∀ x k, k ≠ 0 → ∀ i, U i (t,0) x k = v i ∧
        U i (t,1) x k = flightFrameTangentEnd p q t x v i ∧
        ∀ s : ℝ, HasDerivAt (fun r : ℝ => U i (t,r) x k)
          (flightFrameTangentSymbol p q t x (fun j => U j (t,s) x k) i) s := by
  let P (j : ι) (z : E × ℝ) (x : Space3) := Real.exp (z.2 * p j z.1 x)
  let Q (i : Ix) (z : E × ℝ) (x : Space3) : ℂ :=
    if i.1 then ((z.2 * q i.2 z.1 x : ℝ) : ℂ) * v (false, i.2) else 0
  let U (i : Ix) (z : E × ℝ) (x _ : Space3) : ℂ :=
    (P i.2 z x : ℂ) * (v i + Q i z x)
  have hP (j : ι) : FlightFrameDegree (I ×ˢ (univ : Set ℝ)) 0
      (fun z x _ => (P j z x : ℂ)) (fun _ => 1) := by
    simpa only [Complex.ofReal_one] using FlightFrameDegree.position ((hp j).mul_parameter.exp)
  have hQ (i : Ix) : FlightFrameDegree (I ×ˢ (univ : Set ℝ)) 0
      (fun z x _ => Q i z x) (fun _ => 0) := by
    by_cases hi : i.1
    · have hPos := FlightFrameDegree.position
        (FlightFrameAtInfinity.vanishing ((hq i.2).mul_parameter))
      refine (hPos.scale (v (false, i.2))).congr ?_ ?_
      · intro z hz x k hk
        simp only [Q, ite_eq_left hi, mul_comm]
      · intro k hk
        simp only [Complex.ofReal_zero, mul_zero]
    · simp only [Q, ite_eq_right hi]
      change FlightFrameDegree (I ×ˢ (univ : Set ℝ)) 0 0 0
      exact FlightFrameDegree.zero
  have hV (i : Ix) : FlightFrameDegree (I ×ˢ (univ : Set ℝ)) 0
      (fun _ _ _ => v i) (fun _ => v i) := by
    refine FlightFrameDegree.momentum contDiffOn_const ?_
    intro r hr k hk
    rw [Real.rpow_zero, one_smul]
  refine ⟨U, ?_, ?_⟩
  · intro i
    simpa only [U, zero_add, add_zero, one_mul] using (hP i.2).mul ((hV i).add (hQ i))
  · intro t ht x k hk i
    refine ⟨?_, ?_, ?_⟩
    · simp [U, P, Q]
    · simp [U, P, Q, flightFrameTangentEnd]
    · intro s
      have hReal : HasDerivAt (fun r : ℝ => Real.exp (r * p i.2 t x))
          (Real.exp (s * p i.2 t x) * p i.2 t x) s := by
        simpa only [one_mul] using ((hasDerivAt_id' s).mul_const (p i.2 t x)).exp
      have hExp : HasDerivAt (fun r : ℝ => (P i.2 (t, r) x : ℂ))
          ((p i.2 t x : ℂ) * (P i.2 (t, s) x : ℂ)) s := by
        simpa only [P, Complex.ofReal_mul, mul_comm] using hReal.ofReal_comp
      have hAffine : HasDerivAt (fun r : ℝ => v i + Q i (t, r) x)
          (if i.1 then (q i.2 t x : ℂ) * v (false, i.2) else 0) s := by
        by_cases hi : i.1
        · simpa only [Q, ite_eq_left hi, one_mul] using
            ((((hasDerivAt_id' s).mul_const (q i.2 t x)).ofReal_comp).mul_const
              (v (false, i.2))).const_add (v i)
        · simpa only [Q, ite_eq_right hi, add_zero] using hasDerivAt_const s (v i)
      have hBase : U (false, i.2) (t, s) x k =
          (P i.2 (t, s) x : ℂ) * v (false, i.2) := by simp [U, Q]
      refine (hExp.mul hAffine).congr_deriv ?_
      rw [flightFrameTangentSymbol, hBase]
      dsimp only [U]
      by_cases hi : i.1
      · simp only [ite_eq_left hi]
        ring
      · simp only [ite_eq_right hi, mul_zero, add_zero, mul_assoc]

end QG.Scalar.Fields
