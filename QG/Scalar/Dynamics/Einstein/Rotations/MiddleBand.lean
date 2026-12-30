import QG.Scalar.Dynamics.Einstein.MarkedWords.MarkTaylor
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleEntry
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleLarge
import QG.Scalar.Dynamics.Einstein.Rotations.MiddleResidual

/-! The middle incident band of the canonical residual at both strengths. -/

noncomputable section

open MeasureTheory Set

namespace QG.Scalar.Fields

open ScalarModel Boson Recognition QG.Spectral QG.Canonical

set_option autoImplicit false

/-- One bound for every signed marked list on the entire middle band.
The same-scale derivative, whenever defined on its required domain,
agrees with the coefficient of the laboratory Taylor polynomial. -/
theorem response_middle_residual {c : Constants} {x : Realized c}
    (w : Field x) (a : Shear c) (S : Sectors x.H) (B : WhiteBasis)
    (hx : x.θ.boundary = a.boundary S B) (hF : x.F = S.fock c.hbar)
    {f : Factors x} (h : Assigned x f) (hFactors : FactorBounds f)
    (s : TestsAtMarks) (hs : FixedList s) (e : Canonical.Background x) :
    ∃ C ≥ (0 : ℝ), ∀ (D : ℝ → x.H.E → x.H.E) {L b : ℝ},
      1 ≤ L → b ≠ 0 → SlopeAt w s L (D L) → ∀ {v z : x.H.E},
      (∀ᵐ r ∂x.F.energy.law v, r ∈ Ioc (L^(9/10 : ℝ)) L) →
      Graph (x.F.energy.power (46/15)) v z →
      ‖Canonical.residual w e s D L b v‖ ≤ C * L^(-(21/100) : ℝ) * ‖z‖ := by
  obtain ⟨A,hA,hLarge⟩ := mid_large_residual w a S B hx hF h hFactors s hs e
  obtain ⟨M,hM,hTaylor⟩ := mid_quantum_taylor_of_lab w S hF h hFactors s
    (mid_laboratory_taylor w a S B hx hF h s)
  let k := iteratedDeriv 2 (Canonical.classicalResponse e s) 0 / 2
  let C := max A (M + ‖k‖)
  refine ⟨C,hA.trans (le_max_left _ _),fun D {L b} hL hb hD {v z} hBand hz => ?_⟩
  rcases le_total (1 / L) |b| with hBig | hSmall
  · refine (hLarge D hL hBig hD hBand hz).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_le hL (by norm_num)) (by positivity)
      (hA.trans (le_max_left _ _))) (norm_nonneg z)
  · have hSmall' := (le_div_iff₀ (zero_lt_one.trans_le hL)).mp hSmall
    have hUpper := hBand.mono fun _ hr => hr.2
    have hLower := hBand.mono fun _ hr => hr.1.le
    exact (mid_taylor_residual w e s D hL hb hSmall' hM hD hLower hz
      (hTaylor hL hUpper)).trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (norm_nonneg z))

end QG.Scalar.Fields
