import QG.Scalar.Scattering.UpperClock.TrialRows.UpperTrialMultilinearIntegral

/-! Exact expansion of each signed Taylor term in the common position variable. -/

noncomputable section
open Filter MeasureTheory Set Metric
open scoped InnerProductSpace

namespace QG.Scalar.Scattering
open ScalarModel
open private trialSignedScalar from QG.Scalar.Scattering.UpperClock.Calibration.UpperTrialPolarization
open private measurable_cis_delay norm_cis_delay from QG.Scalar.Scattering.Delay.DelayPairPosition

variable {g θ θ' : Space3 → ℝ} (hg : Measurable g) (hθm : Measurable θ)
    (hθ'm : Measurable θ') (hθ : ∀ k, θ k ∈ Icc 0 1)
    (hθ' : ∀ k, θ' k ∈ Icc 0 1) (hS : HasCompactSupport θ')

/-- Each tapered energy column is uniformly bounded on its full
momentum domain, including the complement of the physical annulus. -/
theorem trialTaylorColumn_bounded (hgi : Integrable g) (hθc : Continuous θ)
    {R : ℝ} (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    (c : Constants) (d : Component) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k, ‖trialTaylorColumn hg hθm hθ'm hθ hθ' hS c d k‖ ≤ C := by
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Space3) R).exists_bound_of_continuousOn
    (trialTaylorColumn_continuous hg hθm hθ'm hθ hθ' hS hgi hθc c d).continuousOn
  refine ⟨max C 0, le_max_right _ _, fun k => ?_⟩
  by_cases hk : θ k = 0
  · rw [trialTaylorColumn_zero hg hθm hθ'm hθ hθ' hS c d hk, norm_zero]
    exact le_max_right _ _
  · exact (hC k (by simpa [mem_closedBall, dist_zero_right] using hIn k hk)).trans (le_max_left _ _)

/-- On integrable incoming components, the full polarized Taylor
evaluation equals one Cartesian integral with the signed total
phase. The columns and one-leg weights are the physical ones. -/
theorem trialLocalizedTaylorCoeff_position (hgi : Integrable g) (hθc : Continuous θ)
    {R : ℝ} (hIn : ∀ k, θ k ≠ 0 → ‖k‖ ≤ R)
    (c : Constants) {n : ℕ} (d : Spins n)
    {A : ContinuousMultilinearMap ℝ (fun _ : Fin n => TrialColumnSpace) ℂ}
    {ε : Fin n → Bool} (hA : ∀ i, TrialSlotEigen A i (ε i))
    (x : Fin n → Space3 → ℂ) (hxm : ∀ i, Measurable (x i))
    (hxi : ∀ i, Integrable (x i)) (b : Space3) :
    A (fun i => ∫ k : Space3, (x i k * cis ⟪b,k⟫_ℝ) •
      trialTaylorColumn hg hθm hθ'm hθ hθ' hS c (d i) k) =
      ∫ k : Shell n, cis ⟪b, ∑ i, if ε i then k i else -k i⟫_ℝ *
        ((∏ i, trialSignedScalar (ε i) (x i (k i))) *
          trialLocalizedTaylorCoeff hg hθm hθ'm hθ hθ' hS A c d k) := by
  let f (i : Fin n) (k : Space3) := (x i k * cis ⟪b,k⟫_ℝ) •
    trialTaylorColumn hg hθm hθ'm hθ hθ' hS c (d i) k
  have htc (i : Fin n) := Continuous.stronglyMeasurable
    (trialTaylorColumn_continuous hg hθm hθ'm hθ hθ' hS hgi hθc c (d i))
  have hsm (i : Fin n) : StronglyMeasurable (fun k : Space3 => x i k * cis ⟪b,k⟫_ℝ) :=
    ((hxm i).mul (measurable_cis_delay (by fun_prop))).stronglyMeasurable
  have hfi (i : Fin n) : Integrable (f i) := by
    obtain ⟨C, -, hC⟩ := trialTaylorColumn_bounded hg hθm hθ'm hθ hθ' hS hgi hθc hIn c (d i)
    have hx : Integrable (fun k : Space3 => x i k * cis ⟪b,k⟫_ℝ) :=
      (hxi i).mul_bdd (measurable_cis_delay (by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun _ => (norm_cis_delay _).le)
    exact hx.smul_bdd C (htc i).aestronglyMeasurable (Eventually.of_forall hC)
  have hfm (i : Fin n) : StronglyMeasurable (f i) := (hsm i).smul (htc i)
  change A (fun i => ∫ k, f i k) = _
  rw [← trialMultilinearIntegral volume A f hfm hfi]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro k
  change A (fun i => f i (k i)) = _
  simp only [f, mul_smul]
  rw [trialPolarized_scalars hA, trialLocalizedTaylorCoeff_phase hg hθm hθ'm hθ hθ' hS A hA c d k b]
  ring

end QG.Scalar.Scattering
