import QG.Scalar.Laboratory.Communication.WorkingSpace.LevelMass

/-! Exact Fourier extraction of every occupation vector of the reference
oscillator, on the ordinary Lebesgue interval. -/

noncomputable section

open MeasureTheory Set
open scoped Classical InnerProductSpace

namespace QG.Scalar.Measurements.Laboratory

open ScalarModel Approximation Oscillator Recognition Spectral
open private anglePhase intervalCharacter_integral
  from QG.Scalar.BlackHoles.Binding.Receipts.ReceiptPrecursorExchangeKernel

set_option autoImplicit false

variable {K : Hilbert} (B : Resolution 1 0) (J : K.E ≃ₗᵢ[ℂ] Osc (1 + 0))

theorem levelKet_continuous (n : ℕ) :
    Continuous (fun t => levelCoeff n t • ket one_pos B J (levelLabel B n t)) := by
  have hKet : Continuous (fun t => ket one_pos B J (levelLabel B n t)) := by
    simpa only [Function.comp_def, QG.Approximation.ket] using
      (continuous_disp one_pos B J).comp ((levelLabel_continuous B n).prodMk
        (continuous_const : Continuous (fun _ : ℝ => occupationBasis one_pos J 0)))
  exact (levelCoeff_continuous n).smul hKet

private theorem levelKet_projection (n : ℕ) (m : Occupation (1 + 0)) (t : ℝ) :
    ⟪occupationBasis one_pos J m, levelCoeff n t • ket one_pos B J (levelLabel B n t)⟫_ℂ =
      ((((2 * Real.pi)⁻¹ * (levelAmplitude n n)⁻¹ : ℝ) : ℂ) * (levelAmplitude n (m 0) : ℂ)) *
      Complex.exp (((m 0 : ℤ) - n : ℤ) * Complex.I * (t : ℂ)) := by
  have hm : m = fun _ => m 0 := by
    ext i
    change Fin 1 at i
    rw [show i = 0 from Subsingleton.elim ..]
  have hProj := level_projectionCoeff B J n (m 0) t
  rw [← hm] at hProj
  rw [inner_smul_right, ← HilbertBasis.repr_apply_apply]
  change (levelCoeff n t) * projectionCoeff one_pos B J (levelLabel B n t) m = _
  rw [hProj, levelCoeff]
  have hPhase : anglePhase (-(n : ℝ) * t) * anglePhase t ^ m 0 =
      Complex.exp (((m 0 : ℤ) - n : ℤ) * Complex.I * (t : ℂ)) := by
    rw [anglePhase, anglePhase, ← Complex.exp_nat_mul, ← Complex.exp_add]
    push_cast
    congr 1
    ring
  rw [← hPhase]
  ring

/-- The circle isolates exactly level n, with an ordinary integral rather
than a set average. This includes the vacuum level. -/
theorem levelKet_integral (n : ℕ) :
    (∫ t in Icc (0 : ℝ) (2 * Real.pi),
      levelCoeff n t • ket one_pos B J (levelLabel B n t)) =
      occupationBasis one_pos J (fun _ => n) := by
  have hLen : 0 < 2 * Real.pi := mul_pos (by norm_num) Real.pi_pos
  have hInt : IntegrableOn (fun t => levelCoeff n t • ket one_pos B J (levelLabel B n t))
      (Icc (0 : ℝ) (2 * Real.pi)) := (levelKet_continuous B J n).integrableOn_Icc
  apply eqByTotal (basisTotal (occupationBasis one_pos J))
  intro m
  rw [← integral_inner hInt, integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hLen.le]
  simp_rw [levelKet_projection]
  rw [intervalIntegral.integral_const_mul, intervalCharacter_integral]
  by_cases hm : m 0 = n
  · have he : m = (fun _ => n) := by
      ext i
      change Fin 1 at i
      rw [show i = 0 from Subsingleton.elim ..]
      exact hm
    have hn : ((m 0 : ℤ) - n : ℤ) = 0 := sub_eq_zero.mpr (by exact_mod_cast hm)
    rw [ite_eq_left hn, hm, he, inner_self_eq_norm_sq_to_K, (occupationBasis one_pos J).orthonormal.1]
    have hAmp : (levelAmplitude n n : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (levelAmplitude_diagonal_pos n).ne'
    have hPi : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hLen.ne'
    push_cast
    field_simp
  · have he : m ≠ (fun _ => n) := fun h => hm (congrFun h 0)
    have hn : ((m 0 : ℤ) - n : ℤ) ≠ 0 := fun h => hm (by exact_mod_cast (sub_eq_zero.mp h))
    rw [ite_eq_right hn, mul_zero, (occupationBasis one_pos J).orthonormal.2 he]

end QG.Scalar.Measurements.Laboratory
