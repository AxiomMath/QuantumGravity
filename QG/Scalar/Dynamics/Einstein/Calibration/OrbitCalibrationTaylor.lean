import QG.Scalar.Scattering.UpperClock.Energy.UpperTrialTaylorPosition

/-! Signed Taylor integration with the constant-one incoming multiplier. -/

noncomputable section

open Filter MeasureTheory Set
open scoped InnerProductSpace

namespace QG.Scalar.Dynamics.Einstein

open ScalarModel Scattering
open private trialSignedScalar from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarization

set_option autoImplicit false

private theorem integrate_taylor_slots {n : ℕ}
    (A : ContinuousMultilinearMap ℝ (fun _ : Fin n => TrialColumnSpace) ℂ)
    (f : Fin n → Space3 → TrialColumnSpace) (hi : ∀ i, Integrable (f i)) :
    Integrable (fun k : Shell n => A (fun i => f i (k i))) ∧
      (∫ k : Shell n, A (fun i => f i (k i))) = A (fun i => ∫ q, f i q) := by
  classical
  let F (i : Fin n) : Space3 → TrialColumnSpace := (hi i).aestronglyMeasurable.mk (f i)
  have hm (i : Fin n) : StronglyMeasurable (F i) := (hi i).aestronglyMeasurable.stronglyMeasurable_mk
  have he (i : Fin n) : f i =ᵐ[volume] F i := (hi i).aestronglyMeasurable.ae_eq_mk
  have hF (i : Fin n) : Integrable (F i) := (hi i).congr (he i)
  have hEval : ∀ᵐ k : Shell n ∂volume, ∀ i, f i (k i) = F i (k i) :=
    ae_all_iff.mpr fun i =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => (volume : Measure Space3)) i).ae (he i)
  have hEq : (fun k : Shell n => A (fun i => f i (k i))) =ᵐ[volume]
      fun k => A (fun i => F i (k i)) := by
    filter_upwards [hEval] with k hk
    exact congrArg A (funext hk)
  have hI : Integrable (fun k : Shell n => A (fun i => F i (k i))) := by
    have hMajor := (Integrable.fin_nat_prod (fun i => (hF i).norm)).const_mul ‖A‖
    refine hMajor.mono ?_ (Eventually.of_forall fun k => ?_)
    · let V (i : Fin n) (k : Shell n) : Fin n → TrialColumnSpace := Pi.single i (F i (k i))
      have hV (i : Fin n) : StronglyMeasurable (V i) :=
        (Isometry.single i).continuous.comp_stronglyMeasurable
          ((hm i).comp_measurable (measurable_pi_apply i))
      have hSum (k : Shell n) : (fun i => F i (k i)) = ∑ i, V i k := by
        funext i
        simp [V]
      simp_rw [hSum]
      exact (A.cont.comp_stronglyMeasurable
        (Finset.stronglyMeasurable_fun_sum _ fun i _ => hV i)).aestronglyMeasurable
    · rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg A)
        (Finset.prod_nonneg fun i _ => norm_nonneg (F i (k i))))]
      exact A.le_opNorm (fun i => F i (k i))
  refine ⟨hI.congr hEq.symm, ?_⟩
  calc
    _ = ∫ k : Shell n, A (fun i => F i (k i)) := integral_congr_ae hEq
    _ = A (fun i => ∫ q, F i q) := trialMultilinearIntegral volume A F hm hF
    _ = A (fun i => ∫ q, f i q) :=
      congrArg A (funext fun i => integral_congr_ae (he i).symm)

private theorem oneMultiplier_mem_Icc (_ : Space3) : (1 : ℝ) ∈ Icc 0 1 :=
  ⟨zero_le_one, le_rfl⟩

variable {g θ' : Space3 → ℝ} (hg : Measurable g) (hθ'm : Measurable θ')
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')
    (c : Constants) {n : ℕ} (d : Spins n)
    {A : ContinuousMultilinearMap ℝ (fun _ : Fin n => TrialColumnSpace) ℂ}
    {ε : Fin n → Bool} (hA : ∀ i, TrialSlotEigen A i (ε i))
    (x : Fin n → Space3 → ℂ) (b : Space3)

include hA

private theorem taylor_position_integrand_eq (k : Shell n) :
    A (fun i => (x i (k i) * cis ⟪b,k i⟫_ℝ) •
      trialTaylorColumn hg measurable_const hθ'm oneMultiplier_mem_Icc hθ' hS c (d i) (k i)) =
      cis ⟪b, ∑ i, if ε i then k i else -k i⟫_ℝ *
        ((∏ i, trialSignedScalar (ε i) (x i (k i))) *
          trialLocalizedTaylorCoeff hg measurable_const hθ'm oneMultiplier_mem_Icc hθ' hS A c d k) := by
  simp only [mul_smul]
  rw [trialPolarized_scalars hA,
    trialLocalizedTaylorCoeff_phase hg measurable_const hθ'm oneMultiplier_mem_Icc hθ' hS A hA c d k b]
  ring

variable (hi : ∀ i, Integrable (fun k : Space3 => (x i k * cis ⟪b,k⟫_ℝ) •
  trialTaylorColumn hg measurable_const hθ'm oneMultiplier_mem_Icc hθ' hS c (d i) k))

include hi

/-- Integrability of each phased column gives absolute integrability
of the signed Taylor integrand on the product of the incoming momentum spaces. -/
theorem orbit_calibration_taylor_position_integrable :
    Integrable (fun k : Shell n => cis ⟪b, ∑ i, if ε i then k i else -k i⟫_ℝ *
      ((∏ i, trialSignedScalar (ε i) (x i (k i))) *
        trialLocalizedTaylorCoeff hg measurable_const hθ'm oneMultiplier_mem_Icc hθ' hS A c d k)) :=
  (integrate_taylor_slots A _ hi).1.congr
    (Eventually.of_forall (taylor_position_integrand_eq hg hθ'm hθ' hS c d hA x b))

/-- With constant-one input multiplier, integrating the phased columns
inside the Taylor form equals the single signed position integral. -/
theorem orbit_calibration_taylor_position :
    A (fun i => ∫ k : Space3, (x i k * cis ⟪b,k⟫_ℝ) •
      trialTaylorColumn hg measurable_const hθ'm oneMultiplier_mem_Icc hθ' hS c (d i) k) =
    ∫ k : Shell n, cis ⟪b, ∑ i, if ε i then k i else -k i⟫_ℝ *
      ((∏ i, trialSignedScalar (ε i) (x i (k i))) *
        trialLocalizedTaylorCoeff hg measurable_const hθ'm oneMultiplier_mem_Icc hθ' hS A c d k) :=
  (integrate_taylor_slots A _ hi).2.symm.trans
    (integral_congr_ae (Eventually.of_forall (taylor_position_integrand_eq hg hθ'm hθ' hS c d hA x b)))

end QG.Scalar.Dynamics.Einstein
