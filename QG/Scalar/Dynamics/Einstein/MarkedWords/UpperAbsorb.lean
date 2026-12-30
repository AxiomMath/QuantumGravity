import QG.Scalar.Dynamics.Einstein.MarkedWords.UpperMixed
import QG.Scalar.Dynamics.Einstein.MarkedWords.MixedPair
import QG.Scalar.Dynamics.Einstein.MarkedWords.SquareAbsorb
import QG.Scalar.Fields.Operators.MarkedWaitDuhamel

noncomputable section

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Scalar.Scattering
open private responseActualMarkLetters from QG.Scalar.Fields.Probes.Moments.ResponseWordSlope
open private response_sharp_kick_of_mixed from QG.Scalar.Dynamics.Einstein.MarkedWords.MixedPair

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- A zero-date upper return bound with a linear generator term gives a
Hilbert bound for the first generator on every literal signed label. -/
theorem response_upper_absorb (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    {p : Packets x} {collision : CollisionData} {f : Factors x} (h : Assigned x f)
    (R : QG.Canonical.RadialProduct.Data p collision f) (hEnd : R.EndGraphBounds false)
    (s : TestsAtMarks) {D K : ℝ} (hD : 0 ≤ D) (hK : 0 ≤ K) :
    ∃ C ≥ (0 : ℝ), ∀ {L : ℝ}, 1 ≤ L → ∀ g : Amp,
      Sum.inr g ∈ s.flatMap (responseActualMarkLetters w L) →
      ∀ {v z : x.H.E} {Y : ℝ}, ‖v‖ ≤ Y → Graph (w.Φ g).operator v z →
        ResponseCutMixedBound x S (x.J (response_wait_without_lower R 0 (x.J.symm z)))
          (D * (‖z‖ + K * L^(23/15 : ℝ) * Y)) → ‖z‖ ≤ C * L^(23/15 : ℝ) * Y := by
  obtain ⟨J, hJ, hFull⟩ := response_upper_wait_mixed S hF h R hEnd
  obtain ⟨A, hA, hKick⟩ := response_sharp_kick_of_mixed w a S B hx s
  have hA₀ := zero_le_one.trans hA
  refine ⟨1 + (A * (D + J)) * (1 + K), by positivity, ?_⟩
  intro L hL g hg v z Y hY hz hUpper
  let P := L^(23/15 : ℝ)
  have hP : 0 ≤ P := Real.rpow_nonneg (zero_le_one.trans hL) _
  have hY₀ := (norm_nonneg v).trans hY
  have hAtZero := hFull 0 z hUpper
  rw [marked_wait_zero x] at hAtZero
  obtain ⟨z', hz', hz'N⟩ := hKick hL g hg hAtZero
  refine response_square_absorb (w.Φ g) (C := A * (D + J)) (by positivity) hK hP hY hz hz' ?_
  have hBudget : ‖z‖ ≤ ‖z‖ + K * P * Y := le_add_of_nonneg_right (by positivity)
  calc
    _ ≤ (A * P) * (D * (‖z‖ + K * P * Y) + J * ‖z‖) := hz'N
    _ ≤ (A * P) * ((D + J) * (‖z‖ + K * P * Y)) := by
      rw [add_mul]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl (mul_le_mul_of_nonneg_left hBudget hJ))
        (mul_nonneg hA₀ hP)
    _ = _ := by ring

end QG.Scalar.Fields
