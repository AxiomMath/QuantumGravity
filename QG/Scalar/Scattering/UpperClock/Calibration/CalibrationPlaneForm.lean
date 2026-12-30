import QG.Scalar.Scattering.UpperClock.Calibration.CalibrationPlaneMask

/-! The continuous trilinear form of the radially masked plane cubic. -/

noncomputable section
open MeasureTheory Set Metric

namespace QG.Scalar.Scattering.ParticleCalibration
open ScalarModel Boson Boson.WhiteSymbol
open private shearShell shearShell_measurable
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShearKernel
open private trialEinsteinCubicBound trialEinsteinCubicBound_pos
  trialEinsteinCubicCoefficient_measurable trialEinsteinCubicCoefficient_bound
  from QG.Scalar.Scattering.UpperClock.Energy.UpperTrialEinsteinShear

private def PlaneMask.legBound (P : PlaneMask) (c : Constants) : Space3 → ℝ :=
  (closedBall (0 : Space3) P.hi).indicator
    (fun _ => trialEinsteinCubicBound c * (3 * |P.hi|) / P.lo ^ 3)

private theorem PlaneMask.legBound_memLp (P : PlaneMask) (c : Constants) :
    MemLp (P.legBound c) 2 volume :=
  memLp_indicator_const _ measurableSet_closedBall.nullMeasurableSet _
    (Or.inr measure_closedBall_lt_top.ne)

private theorem PlaneMask.legBound_nonneg (P : PlaneMask) (c : Constants) (x : Space3) :
    0 ≤ P.legBound c x := by
  have hC := trialEinsteinCubicBound_pos c
  have hlo := P.positive
  exact indicator_nonneg (fun _ _ => by positivity) x

private theorem PlaneMask.symbol_measurable (P : PlaneMask) (c : Constants) (a : Spins 3) :
    Measurable (fun k => P.symbol c k a) :=
  (Complex.continuous_ofReal.measurable.comp P.measurable).mul
    ((trialEinsteinCubicCoefficient_measurable c a).indicator shearShell_measurable)

private theorem PlaneMask.symbol_bound (P : PlaneMask) (c : Constants) (k : Shell 3)
    (a : Spins 3) (i : Fin 3) : ‖P.symbol c k a‖ ≤ P.legBound c (k i) := by
  by_cases hv : P.value k = 0
  · simpa only [PlaneMask.symbol, hv, Complex.ofReal_zero, zero_mul, norm_zero] using
      P.legBound_nonneg c (k i)
  by_cases hk : k ∈ shearShell
  · have hs := P.support k hv
    have hB := mem_closedBall_zero_iff.mpr (hs i).2
    have hC := (trialEinsteinCubicBound_pos c).le
    have hlo := P.positive
    have hN : ∑ j, ‖k j‖ ≤ 3 * |P.hi| :=
      (Finset.sum_le_sum fun j _ => (hs j).2.trans (le_abs_self _)).trans_eq (by simp)
    have hP : P.lo ^ 3 ≤ ∏ j, ‖k j‖ := by
      simpa using Finset.prod_le_prod₀ (s := (Finset.univ : Finset (Fin 3)))
        (f := fun _ => P.lo) (g := fun j => ‖k j‖) (fun _ _ => hlo.le) (fun j _ => (hs j).1)
    rw [PlaneMask.symbol, trialEinsteinPlaneCubic, indicator_of_mem hk, norm_mul,
      Complex.norm_real, Real.norm_eq_abs, PlaneMask.legBound, indicator_of_mem hB]
    calc
      _ ≤ ‖trialEinsteinCubicCoefficient c k a‖ :=
        mul_le_of_le_one_left (norm_nonneg _) (P.bound k)
      _ ≤ trialEinsteinCubicBound c * (∑ j, ‖k j‖) / ∏ j, ‖k j‖ :=
        trialEinsteinCubicCoefficient_bound c k hk.2 a
      _ ≤ _ :=
        (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hN hC)
          ((by positivity : 0 ≤ P.lo ^ 3).trans hP)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) hP)
  · simpa only [PlaneMask.symbol, trialEinsteinPlaneCubic, indicator_of_notMem hk,
      mul_zero, norm_zero] using P.legBound_nonneg c (k i)

private def maskedSpin (P : PlaneMask) (c : Constants) (v : Fin 3 → realFrameSpace)
    (a : Spins 3) (p : Space3 × Space3) : ℂ :=
  spinTriple (a 0) (a 1) (a 2) (fun k => P.symbol c k a)
    (frameRep (v 0)) (frameRep (v 1)) (frameRep (v 2)) p

private theorem maskedSpin_integrable (P : PlaneMask) (c : Constants)
    (v : Fin 3 → realFrameSpace) (a : Spins 3) : Integrable (maskedSpin P c v a) := by
  unfold maskedSpin
  exact spinTriple_integrable (K := fun k => P.symbol c k a) (M := P.legBound c)
    (a 0) (a 1) (a 2) (P.symbol_measurable c a)
    (P.legBound_memLp c) (fun k => P.symbol_bound c k a 1)
    (frameRep_real (v 0)).1 (frameRep_real (v 1)).1 (frameRep_real (v 2)).1

/-- The masked original cubic on three commuting real-frame legs. -/
def PlaneMask.form (P : PlaneMask) (c : Constants) :
    ContinuousMultilinearMap ℝ (fun _ : Fin 3 => ↥realFrameSpace) ℝ :=
  trialShearStrongForm (P.symbol_measurable c) (P.legBound_memLp c) (P.legBound_nonneg c)
    (fun k a => by split <;> exact P.symbol_bound c k a _)

theorem PlaneMask.form_apply (P : PlaneMask) (c : Constants) (v : Fin 3 → realFrameSpace) :
    P.form c v =
      (∑ a : Spins 3, ∫ p, spinTriple (a 0) (a 1) (a 2) (fun k => P.symbol c k a)
        (frameRep (v 0)) (frameRep (v 1)) (frameRep (v 2)) p).re :=
  trialShearStrongForm_apply _ _ _ _ v

end QG.Scalar.Scattering.ParticleCalibration
