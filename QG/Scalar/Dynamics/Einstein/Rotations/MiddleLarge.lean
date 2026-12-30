import QG.Scalar.Dynamics.Einstein.Rotations.MiddleSlope
import QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

/-! The middle-band residual at strengths at least the reciprocal dilation. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Canonical
open private response_norm_of_form from QG.Scalar.Fields.Probes.Moments.ResponseThreeBand

set_option autoImplicit false

variable {c : Constants} {x : Realized c}

/-- The laboratory insertion bound controls the large-strength residual on
the actual middle band, uniformly over all choices of the same-scale slope. -/
theorem mid_large_residual
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (h : Assigned x f) (hFactors : FactorBounds f)
    (s : TestsAtMarks) (hs : FixedList s) (e : Canonical.Background x) :
    ∃ C ≥ (0 : ℝ), ∀ (D : ℝ → x.H.E → x.H.E) {L b : ℝ},
      1 ≤ L → 1 / L ≤ |b| → SlopeAt w s L (D L) → ∀ {v z : x.H.E},
      (∀ᵐ r ∂x.F.energy.law v, r ∈ Set.Ioc (L^(9/10 : ℝ)) L) →
      Graph (x.F.energy.power (46/15)) v z →
      ‖Canonical.residual w e s D L b v‖ ≤ C * L^(-(13/50) : ℝ) * ‖z‖ := by
  obtain ⟨q, A, hq, hA, hInsert⟩ := response_mid_slope w a S B hx hF h hFactors s hs
  let K : ℝ := ((s.map fun mark => 4 * mark.1.length + 1).sum + 2 : ℕ)
  have hK : 0 ≤ K := Nat.cast_nonneg _
  let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
  let C := 2 + (K * A) * 2^q + ‖k‖
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  refine ⟨C, hC, fun D {L b} hL hb hD {v z} hBand hz => ?_⟩
  have hLp := zero_lt_one.trans_le hL
  have hSlope (u y : x.H.E) (hu : u ∈ (x.F.energy.power (23/15)).domain)
      (hy : Graph (x.F.energy.power q) (x.F.scaling L u) y) :
      ‖D L u‖ ≤ (K * A) * L^(3/2 : ℝ) * ‖y‖ := by
    rw [← (hD u hu).deriv]
    have hPrice : 0 ≤ A * L^(3/2 : ℝ) * ‖y‖ := by positivity
    have hNorm := responseSlope_norm_le_of_wordInsertions w hLp s u hPrice (hInsert L hL u y hy)
    simpa only [responseExperimentLetters_length, K, mul_assoc] using hNorm
  have hClosed : ∀ᵐ r ∂x.F.energy.law v, L^(9/10 : ℝ) ≤ r ∧ r ≤ L :=
    hBand.mono fun _ hr => ⟨hr.1.le, hr.2⟩
  apply response_norm_of_form (by positivity)
  intro u
  exact response_middleBand_large_residual w e s S hF D hL hb hq
    (mul_nonneg hK hA) hSlope hClosed hz u

end QG.Scalar.Fields
