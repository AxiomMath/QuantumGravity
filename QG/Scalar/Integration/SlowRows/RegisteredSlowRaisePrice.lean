import QG.Scalar.Integration.SlowRows.RegisteredSlowRaise

/-! The two directions contribute one block price each on an exact count slice. -/

noncomputable section

open MeasureTheory Set ContinuousLinearMap
open scoped Classical

namespace QG.Scalar.Integration.RegisteredSplitting

open ScalarModel ScalarModel.BH Boson Recognition
open private radialDyad_pos radialDyad_one_le from QG.Scalar.Integration.Operations.DyadicClockMesh

set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000

private def slowRaiseRate (k p : ℕ) (C : ℝ) (m : ℕ) : ℝ :=
  C * (1 + Real.log (r k)) ^ p *
    ((r k)⁻¹ * ((m : ℝ) ^ (3/2 : ℝ) + r k ^ (1/512 : ℝ) * m))

private theorem slow_raise_rate_nonneg (k p : ℕ) {C : ℝ} (hC : 0 ≤ C) (m : ℕ) :
    0 ≤ slowRaiseRate k p C m := by
  have hr := radialDyad_pos k
  have hlog := Real.log_nonneg (radialDyad_one_le k)
  unfold slowRaiseRate
  positivity

private theorem slow_raise_rate_mono (k p : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    Monotone (slowRaiseRate k p C) := by
  intro i j hij
  have hr := radialDyad_pos k
  have hlog := Real.log_nonneg (radialDyad_one_le k)
  have hij' : (i : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hij
  unfold slowRaiseRate
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (Real.rpow_le_rpow (Nat.cast_nonneg _) hij' (by norm_num))
    (mul_le_mul_of_nonneg_left hij' (Real.rpow_nonneg hr.le _))

/-- Cap and price for the finite raising row plus its whole adjoint. For the
reverse block the lower source count is priced using monotonicity. -/
theorem slow_raise_price (k d p : ℕ) (N : Spectrum completedHilbert)
    (T : ℕ → Op completedHilbert) {C : ℝ} (hC : 0 ≤ C) (hd : d ≤ 3)
    (hT : ∀ m : ℕ, N.P {((m+d : ℕ) : ℝ)} * T m * N.P {(m : ℝ)} = T m)
    (hNorm : ∀ m : ℕ, ‖T m‖ ≤ C * (1 + Real.log (r k)) ^ p *
      ((r k)⁻¹ * ((m : ℝ) ^ (3/2 : ℝ) + r k ^ (1/512 : ℝ) * m))) :
    SlowPrice k N (slowRaise k d T + (slowRaise k d T).adjoint) (2 * C) p := by
  refine ⟨slow_raise_cap k d N T hT, slow_raise_shift k d N T hd hT, ?_⟩
  intro n _ v hv
  obtain ⟨hF, hR⟩ := slow_raise_slice k d N T hT n v hv
  have hNonneg := mul_nonneg (slow_raise_rate_nonneg k p hC n) (norm_nonneg v)
  have hForward : ‖slowRaise k d T v‖ ≤ slowRaiseRate k p C n * ‖v‖ := by
    rw [hF]
    split
    · exact ((T n).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hNorm n) (norm_nonneg v))
    · simpa only [norm_zero] using hNonneg
  have hReverse : ‖(slowRaise k d T).adjoint v‖ ≤ slowRaiseRate k p C n * ‖v‖ := by
    rw [hR]
    split
    · refine ((T (n - d)).adjoint.le_opNorm v).trans ?_
      rw [LinearIsometryEquiv.norm_map adjoint]
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg v)
      exact (hNorm (n - d)).trans (slow_raise_rate_mono k p hC (Nat.sub_le n d))
    · simpa only [norm_zero] using hNonneg
  rw [add_apply]
  calc
    _ ≤ ‖slowRaise k d T v‖ + ‖(slowRaise k d T).adjoint v‖ := norm_add_le _ _
    _ ≤ slowRaiseRate k p C n * ‖v‖ + slowRaiseRate k p C n * ‖v‖ :=
      add_le_add hForward hReverse
    _ = _ := by unfold slowRaiseRate; ring

end QG.Scalar.Integration.RegisteredSplitting
