import QG.Scalar.BlackHoles.Records.Outgoing.ClockParseval
import QG.Scalar.BlackHoles.Records.Histories.DialWidth

/-! Finite-order Fourier moments for switched Hilbert-valued paths. -/

open Set MeasureTheory

namespace QG.Scalar.Measurements.Stations

set_option autoImplicit false

/-- Parseval through order `d` for a path and its jets supported inside the
period. The derivative energy is integrated over all time. -/
theorem stationWaveFourierJets {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {a b : ℝ} (hab : a < b) {d : ℕ} {f : ℝ → E}
    (hf : ContDiff ℝ (↑d : WithTop ℕ∞) f)
    (hs : ∀ j ≤ d, tsupport (iteratedDeriv j f) ⊆ Ioo a b) (j : ℕ) (hj : j ≤ d) :
    HasSum (fun n : ℤ => (Records.dialCenteredFreq (b-a) n)^(2*j) *
      ‖Records.clockColumnCoeffOn hab f n‖^2) (∫ t : ℝ, ‖iteratedDeriv j f t‖^2) := by
  have hzero (i : ℕ) (hi : i ≤ d) (x : ℝ) (hx : x ∉ Ioo a b) :
      iteratedDeriv i f x = 0 :=
    Function.notMem_support.mp (fun h => hx (hs i hi (subset_tsupport _ h)))
  have hcontinuous (i : ℕ) (hi : i ≤ d) : Continuous (iteratedDeriv i f) :=
    hf.continuous_iteratedDeriv i (by exact_mod_cast hi)
  have hderiv (i : ℕ) (hi : i < d) (x : ℝ) :
      HasDerivAt (iteratedDeriv i f) (iteratedDeriv (i+1) f x) x := by
    rw [iteratedDeriv_succ]
    exact (hf.differentiable_iteratedDeriv i (by exact_mod_cast hi) x).hasDerivAt
  have hmoment (i : ℕ) (hi : i ≤ d) (n : ℤ) :
      ‖Records.clockColumnCoeffOn hab (iteratedDeriv i f) n‖^2 =
        (Records.dialCenteredFreq (b-a) n)^(2*i) * ‖Records.clockColumnCoeffOn hab f n‖^2 := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Records.clockColumnCoeffOn_deriv hab (hderiv i (Nat.lt_of_succ_le hi))
        (hcontinuous (i+1) hi)
        (hzero i (Nat.le_of_succ_le hi) a (fun h => (lt_irrefl a) h.1))
        (hzero i (Nat.le_of_succ_le hi) b (fun h => (lt_irrefl b) h.2)),
        norm_smul, mul_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, ih (Nat.le_of_succ_le hi),
        show 2*(i+1) = 2+2*i by omega, pow_add, mul_assoc]
  have hcompact : HasCompactSupport (iteratedDeriv j f) :=
    isCompact_Icc.of_isClosed_subset (isClosed_tsupport _) ((hs j hj).trans Ioo_subset_Icc_self)
  have hmem : MemLp (iteratedDeriv j f) 2 (volume.restrict (Ioc a b)) :=
    ((hcontinuous j hj).memLp_of_hasCompactSupport (μ := volume) hcompact).restrict _
  have hintegral : (∫ t in a..b, ‖iteratedDeriv j f t‖^2) = ∫ t : ℝ, ‖iteratedDeriv j f t‖^2 := by
    apply intervalIntegral.integral_eq_integral_of_support_subset
    intro t ht
    have ht' : t ∈ Function.support (iteratedDeriv j f) := fun h => ht (by simp [h])
    exact Ioo_subset_Ioc_self (hs j hj (subset_tsupport _ ht'))
  simpa only [hmoment j hj, hintegral] using Records.hasSum_sq_clockColumnCoeffOn hab hmem

end QG.Scalar.Measurements.Stations
