import QG.Spectral.Powers

noncomputable section

open Set MeasureTheory

namespace QG.Scalar.Integration.RegisteredQuiet

open ScalarModel Recognition QG.Spectral

set_option autoImplicit false

/-- A graph bound for a positive ordinary-energy tail, from the shifted power. -/
theorem ordinary_tail {H : Hilbert} (E : Spectrum H) {m : ℕ} {t : ℝ} (ht : 0 < t)
    {v w : H.E} (hg : Graph (E.power m) v w) : ‖E.P (Ici t) v‖ ≤ (t^m)⁻¹ * ‖w‖ := by
  have hI : MeasurableSet (Ici t) := measurableSet_Ici
  have htPow : 0 < t^m := pow_pos ht m
  obtain ⟨u, hu, hub⟩ := graphOfDomination (indBB hI).1 (powerMeas m) hg
    (inv_nonneg.mpr htPow.le) (C := (t^m)⁻¹) (by
      apply ae_of_all
      intro e
      by_cases he : e ∈ Ici t
      · have hte : t ≤ e := he
        have hp : 0 ≤ 1 + e := by linarith
        have hle : t ≤ 1 + e := by linarith
        simp only [ind, indicator_of_mem he, Pi.one_apply, norm_one, powerSymbol,
          Real.rpow_natCast, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg hp m)]
        calc
          1 = (t^m)⁻¹ * t^m := (inv_mul_cancel₀ htPow.ne').symm
          _ ≤ (t^m)⁻¹ * (1 + e)^m :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.le hle _) (inv_nonneg.mpr htPow.le)
      · simp only [ind, indicator_of_notMem he, norm_zero]
        positivity)
  have hu' := graphBounded E (indBB hI) v
  rw [boundedInd E hI] at hu'
  rwa [graphUnique hu hu'] at hub

end QG.Scalar.Integration.RegisteredQuiet
