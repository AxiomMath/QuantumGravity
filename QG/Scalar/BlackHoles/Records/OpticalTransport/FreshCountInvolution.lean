import QG.Canonical.AppliedControls
import QG.Recognition.ScalarLaws
import QG.Recognition.Fourier
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-! The installed branch identifies the paid reference action on a two-cycle. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ENNReal

namespace QG.Scalar.Records
open ScalarModel Recognition

private theorem bounded_sub_apply {H : Hilbert} (S : Spectrum H) {f g : ℝ → ℂ}
    (hf : IsBoundedBorel f) (hg : IsBoundedBorel g) (v : H.E) :
    S.bounded (f - g) v = S.bounded f v - S.bounded g v := by
  let _ := (fromSpectral S).finite v
  have hbb : IsBoundedBorel (f - g) := by
    simpa only [neg_one_smul, sub_eq_add_neg] using bbAdd hf (bbSmul (-1) hg)
  rw [boundedEval S hbb, boundedEval S hf, boundedEval S hg]
  have h := ((fromSpectral S).repr v).add (bbLp _ hf) (bbLp _ (bbSmul (-1) hg))
  rw [((fromSpectral S).repr v).smul _ (bbLp _ hg)] at h
  change (fromSpectral S).eval (f + (-1 : ℂ) • g) v =
    (fromSpectral S).eval f v + (-1 : ℂ) • (fromSpectral S).eval g v at h
  simpa only [neg_one_smul, sub_eq_add_neg] using h

private theorem bounded_smul_apply {H : Hilbert} (S : Spectrum H) (a : ℂ) {f : ℝ → ℂ}
    (hf : IsBoundedBorel f) (v : H.E) : S.bounded (a • f) v = a • S.bounded f v := by
  let _ := (fromSpectral S).finite v
  rw [boundedEval S (bbSmul a hf), boundedEval S hf]
  exact ((fromSpectral S).repr v).smul a (bbLp _ hf)

private theorem clipped_log_bounded :
    IsBoundedBorel (fun y : ℝ => ((min (2 * Real.pi) (max 0 y) : ℝ) : ℂ)) := by
  refine ⟨by fun_prop, 2 * Real.pi, fun y => ?_⟩
  rw [Complex.norm_real, Real.norm_of_nonneg (le_min (by positivity) (le_max_left _ _))]
  exact min_le_left _ _

private theorem principal_two_cycle_scalar {y : ℝ} (hy : y ∈ Set.Ico 0 (2 * Real.pi))
    (hf : forward 1 1 y * forward 1 1 y = 1) :
    ((min (2 * Real.pi) (max 0 y) : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * (1 - forward 1 1 y) := by
  have he : Complex.exp ((-(2 * y) : ℝ) * Complex.I) = 1 := by
    rw [← hf, forward, ← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hc : Real.cos (2 * y) = 1 := by
    have h' := congrArg Complex.re he
    simpa only [Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.one_re] using h'
  obtain ⟨n, hn⟩ := (Real.cos_eq_one_iff _).mp hc
  have hp : 0 < 2 * Real.pi := by positivity
  have hn₀ : 0 ≤ n := by
    have h' : (0 : ℝ) ≤ (n : ℝ) := by
      have hh : 0 ≤ (n : ℝ) * (2 * Real.pi) := hn.symm ▸ mul_nonneg zero_le_two hy.1
      exact nonneg_of_mul_nonneg_right (by simpa only [mul_comm] using hh) hp
    exact_mod_cast h'
  have hn₂ : n < 2 := by
    have h' : (n : ℝ) < 2 := by
      have hh : (n : ℝ) * (2 * Real.pi) < 2 * (2 * Real.pi) :=
        hn.trans_lt (mul_lt_mul_of_pos_left hy.2 two_pos)
      exact lt_of_mul_lt_mul_right hh hp.le
    exact_mod_cast h'
  have hcases : n = 0 ∨ n = 1 := by omega
  rcases hcases with rfl | rfl
  · norm_num at hn
    have hy0 : y = 0 := by linarith
    rw [hy0]
    simp [Real.pi_pos.le, forward]
  · norm_num at hn
    have hyp : y = Real.pi := by linarith
    have hf' : forward 1 1 Real.pi = -1 := by
      unfold forward
      simp only [one_mul, div_one, neg_mul, mul_comm Complex.I (Real.pi : ℂ), Complex.exp_neg,
        Complex.exp_pi_mul_I, inv_neg, inv_one]
    rw [hyp, hf', max_eq_right Real.pi_pos.le,
      min_eq_right (show Real.pi ≤ 2 * Real.pi by linarith [Real.pi_pos])]
    ring

/-- On an actual two-cycle of the installed reference exponential, its
specified positive branch has the explicit involution action. -/
theorem installed_log_of_two_cycle {H : Hilbert} (S : Spectrum H)
    (hbranch : S.P (Set.Ico 0 (2 * Real.pi)) = 1) (v : H.E)
    (hcycle : S.bounded (forward 1 1) (S.bounded (forward 1 1) v) = v) :
    Canonical.AppliedControls.logValue S v = (Real.pi / 2 : ℂ) • (v - S.bounded (forward 1 1) v) := by
  let _ := S.finite v
  let b := Set.Ico (0 : ℝ) (2 * Real.pi)
  have hb : MeasurableSet b := measurableSet_Ico
  have hm := S.mass v b hb
  change (S.law v).real b = ‖S.P b v‖ ^ 2 at hm
  rw [show S.P b = 1 from hbranch, one_apply_eq_self, ← lawMass S] at hm
  have hm' : S.law v b = S.law v Set.univ :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hm
  have hbe : ∀ᵐ y ∂S.law v, y ∈ b := by
    rw [ae_iff]
    change S.law v bᶜ = 0
    rw [measure_compl hb (measure_ne_top _ _), hm', tsub_self]
  let f := forward 1 1
  have hf : IsBoundedBorel f := forwardBB _ _
  have hzero : IsBoundedBorel (f * f - 1) := by
    simpa only [neg_one_smul, sub_eq_add_neg] using bbAdd (bbMul hf hf) (bbSmul (-1) bbOne)
  have hz : S.bounded (f * f - 1) v = 0 := by
    rw [bounded_sub_apply S (bbMul hf hf) bbOne, ← boundedMul S hf hf, hcycle,
      boundedOne, sub_self]
  have hze : f * f - 1 =ᵐ[S.law v] 0 := by
    apply (graphZero S hzero.1).mp
    rw [S.agrees _ hzero]
    exact ⟨Submodule.mem_top, hz⟩
  let a : ℂ := Real.pi / 2
  have hf' : IsBoundedBorel ((1 : ℝ → ℂ) - f) := by
    simpa only [neg_one_smul, sub_eq_add_neg] using bbAdd bbOne (bbSmul (-1) hf)
  unfold Canonical.AppliedControls.logValue
  calc
    _ = S.bounded (a • (1 - f)) v := by
      apply boundedCongr S clipped_log_bounded (bbSmul a hf')
      filter_upwards [hbe, hze] with y hy hfy
      change f y * f y - 1 = 0 at hfy
      exact principal_two_cycle_scalar hy (sub_eq_zero.mp hfy)
    _ = _ := by
      rw [bounded_smul_apply S a hf', bounded_sub_apply S bbOne hf, boundedOne]

end QG.Scalar.Records
