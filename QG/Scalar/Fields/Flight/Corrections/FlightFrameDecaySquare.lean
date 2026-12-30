import QG.Scalar.Fields.Flight.Corrections.FlightFrameScaledCompare
import QG.Scalar.Fields.Flight.Corrections.FlightFrameExpansionProduct

/-! The second and later Taylor terms in a negative order
correction cannot contribute to its principal symbol. -/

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

variable {ι : Type*} [Fintype ι] {m : ℕ}
  {A : ι → ι → E → Op} {U : ι → ι → ℕ → E → Symbol}

theorem flight_frame_decay_square (hI : IsOpen I) (hm : 1 ≤ m)
    (hA : ∀ i j, FlightFrameExpansion I (-(m:ℝ))
      (fun t l => (l:ℂ)^(2*m) • A i j t) (U i j) 0)
    (hK : IsCompact K) (hKI : K ⊆ I) (i j : ι) :
    FlightFrameApproximation K (2*(m+1)) (fun t _ => ∑ k, A i k t ∘L A k j t) 0 := by
  have hEntry (k : ι) : FlightFrameApproximation K (2*(m+1))
      (fun t _ => A i k t ∘L A k j t) 0 := by
    obtain ⟨X,hX,_⟩ := (hA i k).compose (hA k j) hI
    have hY : FlightFrameExpansion I (-(m:ℝ) + -(m:ℝ))
        (fun t l => (l:ℂ)^(2*(m+m)) • (A i k t ∘L A k j t)) X 0 := by
      refine hX.congr ?_ (fun _ _ _ _ _ _ => rfl) (fun _ _ => by simp)
      intro t _ l _
      rw [ContinuousLinearMap.smul_comp,ContinuousLinearMap.comp_smul,smul_smul,
        ← pow_add,Nat.mul_add]
    exact (hY.decay (m := m+m) (A := fun t _ => A i k t ∘L A k j t) hK hKI).mono (by omega)
  have h := FlightFrameApproximation.sum (Finset.univ : Finset ι)
    (F := fun k t _ => A i k t ∘L A k j t) (G := fun _ => 0) (fun k _ => hEntry k)
  simp only [Pi.zero_apply,Finset.sum_const_zero] at h
  exact h

end QG.Scalar.Fields
