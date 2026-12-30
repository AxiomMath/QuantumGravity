import QG.Scalar.Fields.Newton.Cubic.NewtonCellEnergy
import QG.Boson.Cylinder
import QG.Spectral.Powers

/-! Graph bounds for the adjoint of the upper-cell phase error. -/

noncomputable section

open Filter MeasureTheory

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Recognition Boson Fields QG.Spectral

set_option autoImplicit false

/-- The rounded free phase differs from the free phase by a multiplier
whose adjoint maps every vector into each nonnegative energy graph. -/
theorem broad_round_graph {H : Hilbert} (E : Spectrum H) (hE : E.nonnegative)
    (c : Constants) (M : Canonical.RadialDelay.UpperMesh) {q : ℝ} (hq : 0 ≤ q) :
    ∃ K ≥ (0 : ℝ), ∀ t : ℝ, ∀ v : H.E,
      let f := forward c.hbar t - (forward c.hbar t ∘ Complex.re ∘ newtonCellEnergy c M)
      E.graphBound q (E.bounded (star f) v) (K * |t| * ‖v‖) := by
  obtain ⟨C, hC, hWidth⟩ := newtonCellEnergy_width c M ⌈q⌉₊
  have hbar : 0 < c.hbar := c.quantum
  refine ⟨C / c.hbar, div_nonneg hC hbar.le, ?_⟩
  intro t v f
  have hPhase := forwardBB c.hbar t
  have hRound := bb_comp hPhase
    (Complex.continuous_re.measurable.comp (measurable_newtonCellEnergy c M))
  have hf : IsBoundedBorel (star f) := by
    apply bbStar
    simpa only [f, neg_one_smul, sub_eq_add_neg] using bbAdd hPhase (bbSmul (-1) hRound)
  have hDom : ∀ᵐ e ∂E.law v,
      ‖(powerSymbol q * star f) e‖ ≤ (C / c.hbar * |t|) * ‖(1 : ℝ → ℂ) e‖ := by
    filter_upwards [positiveAE hE v] with e he
    have he₁ : 1 ≤ 1 + e := le_add_of_nonneg_right he
    have hPower : (1 + e)^q ≤ (1 + e)^⌈q⌉₊ := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le he₁ (Nat.le_ceil q)
    have hPhaseError : ‖f e‖ ≤ (|t| / c.hbar) * ‖(e : ℂ) - newtonCellEnergy c M e‖ := by
      change ‖forward c.hbar t e - forward c.hbar t (newtonCellEnergy c M e).re‖ ≤ _
      rw [forwardWave]
      calc
        _ ≤ |(-t / c.hbar)| * |e - (newtonCellEnergy c M e).re| := wave_sub_bound _ _ _
        _ = (|t| / c.hbar) * |((e : ℂ) - newtonCellEnergy c M e).re| := by
          rw [abs_div, abs_neg, abs_of_pos hbar, Complex.sub_re, Complex.ofReal_re]
        _ ≤ _ := mul_le_mul_of_nonneg_left (Complex.abs_re_le_norm _) (by positivity)
    rw [Pi.mul_apply, norm_mul, Pi.star_apply, norm_star, Pi.one_apply, norm_one, mul_one,
      powerSymbol, Complex.norm_real,
      Real.norm_of_nonneg (zero_le_one.trans (Real.one_le_rpow he₁ hq))]
    calc
      _ ≤ (1 + e)^⌈q⌉₊ * ((|t| / c.hbar) * ‖(e : ℂ) - newtonCellEnergy c M e‖) :=
        mul_le_mul hPower hPhaseError (norm_nonneg _) (by positivity)
      _ = (|t| / c.hbar) * ((1 + e)^⌈q⌉₊ * ‖(e : ℂ) - newtonCellEnergy c M e‖) := by ring
      _ ≤ (|t| / c.hbar) * C := mul_le_mul_of_nonneg_left (hWidth e he) (by positivity)
      _ = _ := by ring
  obtain ⟨w, hw, hwNorm⟩ := graphOfDomination ((powerMeas q).mul hf.1) bbOne.1
    (graphOne E v) (mul_nonneg (div_nonneg hC hbar.le) (abs_nonneg t)) hDom
  exact ⟨w, (graphProduct hf.1 (powerMeas q) (graphBounded E hf v)).mpr hw, hwNorm⟩

end QG.Scalar.Dynamics.Radiation
