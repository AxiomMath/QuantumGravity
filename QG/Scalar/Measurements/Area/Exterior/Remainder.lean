import QG.Scalar.Measurements.Area.Traces.ScalarPhase

/-! Taylor remainder estimates for the two real radial Fourier kernels. -/

noncomputable section
open Filter MeasureTheory Set
open scoped BigOperators

namespace QG.Scalar.Measurements.Area.Exterior
open QG.ScalarModel

open private expTerm hasSum_expTerm expTerm_norm_summable
  from QG.Scalar.Measurements.Area.Traces.ScalarPhase

/-- The real cosine slot and the real sine slot. -/
def slotProjection (odd : Bool) : ℂ →L[ℝ] ℝ :=
  if odd then Complex.imCLM else Complex.reCLM

private theorem slotProjection_norm (odd : Bool) (z : ℂ) : ‖slotProjection odd z‖ ≤ ‖z‖ := by
  cases odd
  · exact Complex.abs_re_le_norm z
  · exact Complex.abs_im_le_norm z

/-- The first `n` terms of the signed radial plane wave. -/
def slotTaylor (odd : Bool) (n : ℕ) (x p : ℝ) : ℝ :=
  slotProjection odd (∑ m ∈ Finset.range n, expTerm (Complex.I*(p*x : ℝ)) m)

def slotKernel (odd : Bool) (x p : ℝ) : ℝ := slotProjection odd (cis (p*x))

private theorem exp_tail_factorial (z : ℂ) (n : ℕ) :
    ‖Complex.exp z - ∑ m ∈ Finset.range n, expTerm z m‖ ≤
      (‖z‖^n / (n.factorial : ℝ)) * Real.exp ‖z‖ := by
  have hS := hasSum_expTerm z
  have hShift := (summable_nat_add_iff n).mpr (expTerm_norm_summable z)
  rw [← hS.tsum_eq, ← hS.summable.sum_add_tsum_nat_add n, add_sub_cancel_left]
  refine (norm_tsum_le_tsum_norm hShift).trans ?_
  let c : ℝ := ‖z‖^n / (n.factorial : ℝ)
  have hB : HasSum (fun m : ℕ => c * (‖z‖^m/(m.factorial : ℝ))) (c * Real.exp ‖z‖) := by
    rw [Real.exp_eq_exp_ℝ]
    exact (NormedSpace.expSeries_div_hasSum_exp ‖z‖).mul_left c
  rw [← hB.tsum_eq]
  refine hShift.tsum_mono hB.summable fun m => ?_
  have hDen : ((m.factorial : ℝ) * n.factorial) ≤ ((m+n).factorial : ℝ) := by
    exact_mod_cast Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add m n)
  change ‖expTerm z (m+n)‖ ≤ c * (‖z‖^m/(m.factorial : ℝ))
  unfold expTerm
  rw [norm_div, norm_pow, norm_natCast]
  calc
    _ ≤ ‖z‖^(m+n) / ((m.factorial : ℝ)*n.factorial) :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) hDen
    _ = _ := by unfold c; rw [pow_add]; ring

theorem slotKernel_sub_taylor_bound (odd : Bool) (n : ℕ) {D x p : ℝ}
    (hx : |x| ≤ D) (hp : 0 ≤ p) :
    ‖slotKernel odd x p - slotTaylor odd n x p‖ ≤
      (D^n/(n.factorial : ℝ)) * (p^n*Real.exp (D*p)) := by
  let z : ℂ := Complex.I*(p*x : ℝ)
  unfold slotKernel slotTaylor cis
  rw [← map_sub]
  have hZ : ‖z‖ ≤ D*p := by
    simp only [z, norm_mul, Complex.norm_I, one_mul, Complex.norm_real]
    rw [Real.norm_of_nonneg hp, Real.norm_eq_abs, mul_comm D]
    exact mul_le_mul_of_nonneg_left hx hp
  have hDp := (norm_nonneg z).trans hZ
  have hMon : (‖z‖^n/(n.factorial : ℝ))*Real.exp ‖z‖ ≤
      ((D*p)^n/(n.factorial : ℝ))*Real.exp (D*p) := by
    gcongr
  exact (slotProjection_norm odd _).trans ((exp_tail_factorial z n).trans
    (hMon.trans_eq (by rw [mul_pow]; ring)))

/-- Integrated remainder in the ordinary radial measure `dp`. The
density `f` includes the factor `sqrt p` of the measured amplitude. -/
def slotResidual (odd : Bool) (n : ℕ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ p in Ioi (0 : ℝ), f p * (slotKernel odd x p - slotTaylor odd n x p)

theorem slotResidual_bound (odd : Bool) (n : ℕ) {D x : ℝ} {f : ℝ → ℝ}
    (hx : |x| ≤ D)
    (hW : IntegrableOn (fun p : ℝ => ‖f p‖*(p^n*Real.exp (D*p))) (Ioi 0)) :
    ‖slotResidual odd n f x‖ ≤
      (D^n/(n.factorial : ℝ)) * (∫ p in Ioi (0 : ℝ), ‖f p‖*(p^n*Real.exp (D*p))) := by
  rw [← integral_const_mul]
  apply norm_integral_le_of_norm_le (hW.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with p hp
  have hB := slotKernel_sub_taylor_bound odd n hx (le_of_lt hp)
  rw [norm_mul, mul_left_comm]
  exact mul_le_mul_of_nonneg_left hB (norm_nonneg _)

end QG.Scalar.Measurements.Area.Exterior
