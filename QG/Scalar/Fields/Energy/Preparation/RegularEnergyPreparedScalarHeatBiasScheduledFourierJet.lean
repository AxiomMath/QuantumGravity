import QG.Scalar.Geometry.Dirichlet.Fourier
import Mathlib.Analysis.Calculus.ContDiff.Bounds

/-! Uniform derivative prices of the original `L²` Fourier kernel. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Canonical.BH.RegularFlow QG.Scalar.Geometry

open private moment_zero derivWeight_memLp kernelDeriv kernel_hasFDerivAt
  from QG.Scalar.Geometry.Dirichlet.Fourier

set_option maxHeartbeats 1000000

private theorem scheduledFourier_derivWeight_norm_le {w : Space3 → ℂ} {j : ℕ} (i : Axis)
    (hw : MemLp (QG.Scalar.Geometry.moment j (derivWeight i w)) 2 volume) (h : MemLp (QG.Scalar.Geometry.moment (j + 1) w) 2 volume) :
    ‖hw.toLp _‖ ≤ ‖h.toLp _‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [hw.coeFn_toLp, h.coeFn_toLp] with k hk hk'
  simp only [hk, hk', QG.Scalar.Geometry.moment, derivWeight, norm_smul, norm_mul, Complex.norm_real, Complex.norm_I,
    mul_one, Real.norm_of_nonneg (pow_nonneg (norm_nonneg k) _), pow_succ,
    Real.norm_of_nonneg (norm_nonneg k)]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (PiLp.norm_apply_le k i) (norm_nonneg _))
    (pow_nonneg (norm_nonneg k) _)).trans_eq (mul_assoc _ _ _).symm

/-- One polynomial Fourier moment bounds each phase derivative of the
actual Lebesgue `L²` kernel, uniformly over all real spatial shifts.
The constant `3^n` comes from the three Cartesian components and does
not depend on the mesh, frequency cutoff, or aperture. -/
theorem regularHeatScheduled_fourierKernel_jet_le (n : ℕ) {w : Space3 → ℂ}
    (hw : ∀ j ≤ n + 2, MemLp (QG.Scalar.Geometry.moment j w) 2 volume) (x : Space3) :
    ‖iteratedFDeriv ℝ n (fourierKernel w) x‖ ≤
      (3 : ℝ) ^ n * ‖(hw n (by omega)).toLp _‖ := by
  induction n generalizing w with
  | zero =>
    have h0 : MemLp w 2 volume := by simpa only [moment_zero] using hw 0 (by omega)
    rw [norm_iteratedFDeriv_zero, fourierKernel_norm h0, pow_zero, one_mul]
    have hw0 := hw 0 (by omega)
    simpa only [moment_zero] using (le_refl ‖hw0.toLp _‖)
  | succ n ih =>
    have h0 : MemLp w 2 volume := by simpa only [moment_zero] using hw 0 (by omega)
    have hDiff : fderiv ℝ (fourierKernel w) = kernelDeriv w :=
      funext fun y => (kernel_hasFDerivAt h0 (hw 1 (by omega)) (hw 2 (by omega)) y).fderiv
    let L (i : Axis) := ContinuousLinearMap.smulRightL ℝ Space3 FourierLp (EuclideanSpace.proj i)
    have hL (i : Axis) : ‖L i‖ ≤ 1 := by
      refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
      rw [show L i v = (EuclideanSpace.proj i).smulRight v from rfl,
        ContinuousLinearMap.norm_smulRight_apply, one_mul]
      have hp : ‖EuclideanSpace.proj (𝕜 := ℝ) i‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun z => by
          simpa only [EuclideanSpace.coe_proj, one_mul] using PiLp.norm_apply_le z i
      exact mul_le_of_le_one_left (norm_nonneg _) hp
    let W (i : Axis) := fourierKernel (derivWeight i w)
    have hMem (i : Axis) (j : ℕ) (hj : j ≤ n + 2) :
        MemLp (QG.Scalar.Geometry.moment j (derivWeight i w)) 2 volume :=
      derivWeight_memLp h0 (hw (j + 1) (by omega)) i
    have hReg (i : Axis) : ContDiff ℝ n (W i) := kernel_contDiff n (hMem i)
    have hEq : kernelDeriv w = ∑ i : Axis, L i ∘ W i := by
      funext y
      rw [Finset.sum_apply]
      rfl
    rw [← norm_iteratedFDeriv_fderiv, hDiff, hEq, iteratedFDeriv_sum_apply]
    · refine (norm_sum_le _ _).trans ?_
      have hBound (i : Axis) :
          ‖iteratedFDeriv ℝ n (L i ∘ W i) x‖ ≤ (3 : ℝ) ^ n * ‖(hw (n + 1) (by omega)).toLp _‖ := by
        have hFirst := ((L i).norm_iteratedFDeriv_comp_left (x := x) (hReg i).contDiffAt le_rfl).trans
          (mul_le_of_le_one_left (norm_nonneg _) (hL i))
        exact hFirst.trans ((ih (hMem i)).trans (mul_le_mul_of_nonneg_left
          (scheduledFourier_derivWeight_norm_le i (hMem i n (by omega)) (hw (n + 1) (by omega))) (by positivity)))
      calc
        _ ≤ ∑ _ : Axis, (3 : ℝ) ^ n * ‖(hw (n + 1) (by omega)).toLp _‖ :=
          Finset.sum_le_sum fun i _ => hBound i
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, pow_succ]
          ring
    · exact fun i _ => ((L i).contDiff.comp (hReg i)).contDiffAt

end QG.Scalar.Fields
