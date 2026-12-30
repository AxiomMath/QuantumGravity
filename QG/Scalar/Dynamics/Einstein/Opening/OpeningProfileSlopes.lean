import QG.Scalar.Fields.Newton.Profiles.NewtonProfileTaylor

/-! `sp:II:dy:rotate-hessian`. The derivative of the logarithmic factor is paid by its own
charge. The second factor costs only the fractional stage power in the affine change of
variables. -/

noncomputable section

open Filter Set
open scoped ContDiff Topology

namespace QG.Scalar.Dynamics.Einstein

open Fields
open private plateau_jets logTransition_smooth logTransition_left logTransition_right
  affineTransition_smooth affineTransition_left affineTransition_right affineFactor_eq
  logFactor_eventually_comp logTransition logArgument logArgument_smooth logArgument_jet
  affineTransition from QG.Scalar.Fields.Newton.Profiles.NewtonProfileJets

set_option autoImplicit false

theorem opening_profile_slopes {δ a : ℝ} (hδ : 0 < δ) (ha : 0 < a) :
    ∃ C ≥ (0:ℝ), ∀ j ≥ (2:ℝ),
      (∀ q, |deriv (newtonColourLogFactor δ a j) q| * |q| ≤ C) ∧
      (∀ z, |deriv (newtonColourAffineFactor δ j) z| ≤ C * j^(1/64:ℝ)) := by
  obtain ⟨K,hK,logBound⟩ :=
    plateau_jets 1 logTransition_smooth (show (-1/2 : ℝ) ≤ -1/4 by norm_num)
      (fun {_} => logTransition_left) (fun {_} => logTransition_right)
  obtain ⟨M,hM,affineBound⟩ :=
    plateau_jets 1 affineTransition_smooth (show (1/4 : ℝ) ≤ 1 by norm_num)
      (fun {_} => affineTransition_left) (fun {_} => affineTransition_right)
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have hK₀ := zero_le_one.trans hK
  have hM₀ := zero_le_one.trans hM
  let C := max (K/Real.log 2) (M/δ^2)
  have hC : 0 ≤ C := (div_nonneg hK₀ h₂.le).trans (le_max_left ..)
  refine ⟨C,hC,?_⟩
  intro j hj
  have h₁ : 1 < j := by linarith
  constructor
  · intro q
    by_cases hq : q = 0
    · simpa only [hq, abs_zero, mul_zero] using hC
    have hInner : DifferentiableAt ℝ (logArgument δ a j) q :=
      ((logArgument_smooth hδ ha j).contDiffAt
        (isClosed_singleton.isOpen_compl.mem_nhds hq)).differentiableAt (by simp)
    have hOuter := logTransition_smooth.differentiable (by simp)
    have hLog := logArgument_jet hδ ha h₁ hq 0
    simp only [zero_add, iteratedDeriv_one, Nat.factorial_zero, Nat.cast_one, pow_one] at hLog
    have hBound := logBound 1 le_rfl (logArgument δ a j q)
    rw [iteratedDeriv_one] at hBound
    rw [← Real.norm_eq_abs, (logFactor_eventually_comp hq).deriv_eq,
      deriv_comp q (hOuter _) hInner, norm_mul, hLog]
    calc
      _ ≤ K * (1 / Real.log j * |q|⁻¹) * |q| :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hBound
          (by positivity [Real.log_pos h₁])) (abs_nonneg _)
      _ = K / Real.log j := by field_simp [abs_ne_zero.mpr hq]
      _ ≤ K / Real.log 2 := div_le_div_of_nonneg_left hK₀ h₂ (Real.log_le_log (by norm_num) hj)
      _ ≤ C := le_max_left ..
  · intro z
    let b := j^(1/64:ℝ) / δ^2
    have hb : 0 ≤ b := by unfold b; positivity
    have hFixed := affineBound 1 le_rfl (b*z)
    rw [affineFactor_eq, ← Real.norm_eq_abs, ← iteratedDeriv_one]
    change ‖iteratedDeriv 1 (fun y => affineTransition (b*y)) z‖ ≤ _
    rw [iteratedDeriv_comp_const_mul (affineTransition_smooth.of_le (by simp)) b,
      pow_one, norm_mul, Real.norm_of_nonneg hb]
    calc
      _ ≤ b*M := mul_le_mul_of_nonneg_left hFixed hb
      _ = M/δ^2*j^(1/64:ℝ) := by unfold b; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right ..) (by positivity)

end QG.Scalar.Dynamics.Einstein
