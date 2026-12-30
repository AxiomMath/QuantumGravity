import QG.Boson.AmpSpace
import QG.Scalar.Measurements.NullFaces.Operators.FaceDyadicEnergy

/-! The rounded dyadic weight is contractively dominated by the original
one-body weight in the localized Green estimate. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson

/-- Rounding the one-body energy upwards decreases its inverse square-root
weight, including at zero with the conventions of the two amplitudes. -/
theorem faceDyadicWeight_le {hbar R : ℝ} (hh : 0 ≤ hbar) (hR : 0 < R) (k : Space3) :
    1 + (Real.sqrt (faceDyadicSymbol hbar R k))⁻¹ ≤ 1 + (Real.sqrt (hbar * ‖k‖))⁻¹ := by
  let x := hbar * ‖k‖
  change 1 + (Real.sqrt (faceDyadicRound R x))⁻¹ ≤ 1 + (Real.sqrt x)⁻¹
  have hx : 0 ≤ x := mul_nonneg hh (norm_nonneg k)
  rcases hx.eq_or_lt with hx₀ | hx₀
  · rw [← hx₀]
    simp [faceDyadicRound]
  · exact add_le_add_right
      (inv_anti₀ (Real.sqrt_pos.2 hx₀) (Real.sqrt_le_sqrt (faceDyadicRound_bounds hR hx).1)) 1

/-- An estimate for the original continuous weight transfers with the same
constant to the weight in the actual dyadic cut. -/
theorem faceDyadicWeight_of_continuous {hbar R : ℝ} (hh : 0 ≤ hbar) (hR : 0 < R)
    {f : Amp} (hf : Amplitude f)
    (h : Amplitude (weightAmp (fun k => 1 + (Real.sqrt (hbar * ‖k‖))⁻¹) f)) :
    Amplitude (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol hbar R k))⁻¹) f) ∧
      normAmp (weightAmp (fun k => 1 + (Real.sqrt (faceDyadicSymbol hbar R k))⁻¹) f) ≤
        normAmp (weightAmp (fun k => 1 + (Real.sqrt (hbar * ‖k‖))⁻¹) f) := by
  let W (k : Space3) : ℝ := 1 + (Real.sqrt (faceDyadicSymbol hbar R k))⁻¹
  let V (k : Space3) : ℝ := 1 + (Real.sqrt (hbar * ‖k‖))⁻¹
  have hW : Measurable W := measurable_const.add ((Real.continuous_sqrt.measurable.comp
    (faceDyadicSymbol_measurable hbar R)).inv)
  have hDom (k : Space3) (i : Component) :
      ‖weightAmp W f k i‖ ≤ ‖weightAmp V f k i‖ := by
    change ‖(W k : ℂ) • f k i‖ ≤ ‖(V k : ℂ) • f k i‖
    rw [norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (by dsimp [W]; positivity), Real.norm_of_nonneg (by dsimp [V]; positivity)]
    exact mul_le_mul_of_nonneg_right (faceDyadicWeight_le hh hR k) (norm_nonneg _)
  have hd : Amplitude (weightAmp W f) := by
    refine ⟨fun i => (h.1 i).mono ?_ (Eventually.of_forall fun k => hDom k i), ?_⟩
    · exact ((Complex.continuous_ofReal.measurable.comp hW).aestronglyMeasurable).smul
        (hf.1 i).aestronglyMeasurable
    · filter_upwards [hf.2] with k hk using screen_smul (W k : ℂ) hk
  refine ⟨hd, ?_⟩
  rw [← ampLp_norm hd, ← ampLp_norm h]
  apply Lp.norm_le_norm_of_ae_le
  simp only [ampLp, dite_eq_left hd, dite_eq_left h]
  filter_upwards [(packFrame_memLp _ hd).coeFn_toLp, (packFrame_memLp _ h).coeFn_toLp] with k hk hl
  rw [hk, hl, PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]
  exact Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (hDom k i) 2)

end QG.Scalar.Laboratory
