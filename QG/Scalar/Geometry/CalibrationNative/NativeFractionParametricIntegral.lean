import QG.Scalar.BlackHoles.Barriers.RadialWaves.TrialWaveHighFrequencyMeasurableJets

/-! Differentiation in the finite coherent plane with merely measurable spatial sections. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Geometry.NativeFractionSurvivorJets

universe u

/-- Differentiating a dominated integral requires smoothness in the finite
parameter plane and measurability in the integration variable. -/

theorem iteratedFDeriv_integral_of_sections {Y E V : Type u} [MeasurableSpace Y] {μ : Measure Y}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V] [CompleteSpace V]
    [MeasurableSpace V] [BorelSpace V]
    (k : ℕ) {f : Y → E → V} {U : Set E} (hU : IsOpen U)
    (hF : ∀ y, ContDiff ℝ k (f y)) (hMeas : ∀ p ∈ U, Measurable (fun y => f y p))
    {W : ℕ → Y → ℝ} (hW : ∀ i ≤ k, Integrable (W i) μ)
    (hPrice : ∀ i ≤ k, ∀ p ∈ U, ∀ y, ‖iteratedFDeriv ℝ i (f y) p‖ ≤ W i y) :
    ∀ p ∈ U, iteratedFDeriv ℝ k (fun b => ∫ y, f y b ∂μ) p = ∫ y, iteratedFDeriv ℝ k (f y) p ∂μ := by
  induction k generalizing V W with
  | zero =>
    intro p hp
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    let I := (continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.toContinuousLinearMap
    have hInt : Integrable (fun y => f y p) μ :=
      (hW 0 le_rfl).mono' (hMeas p hp).aestronglyMeasurable
        (Eventually.of_forall fun y => by simpa using hPrice 0 le_rfl p hp y)
    exact (I.integral_comp_comm hInt).symm
  | succ k ih =>
    let f' (y : Y) := fderiv ℝ (f y)
    have hDiff (y : Y) (p : E) (_ : p ∈ U) : DifferentiableAt ℝ (f y) p :=
      (hF y).differentiable (by exact_mod_cast (Nat.succ_ne_zero k)) p
    have hPart (y : Y) : ContDiff ℝ k (f' y) :=
      (hF y).fderiv_right (by exact_mod_cast (le_rfl : k + 1 ≤ k + 1))
    have hPartMeas (p : E) (hp : p ∈ U) : Measurable (fun y => f' y p) :=
      QG.Scalar.Barriers.trialWave_measurable_fderiv_of_sections hU hMeas hDiff hp
    have hPartPrice (i : ℕ) (hi : i ≤ k) (p : E) (hp : p ∈ U) (y : Y) :
        ‖iteratedFDeriv ℝ i (f' y) p‖ ≤ W (i + 1) y := by
      rw [show f' y = fderiv ℝ (f y) by rfl, norm_iteratedFDeriv_fderiv]
      exact hPrice (i + 1) (Nat.succ_le_succ hi) p hp y
    have hEq (p : E) (hp : p ∈ U) :
        fderiv ℝ (fun b => ∫ y, f y b ∂μ) p = ∫ y, f' y p ∂μ := by
      have hInt : Integrable (fun y => f y p) μ :=
        (hW 0 (Nat.zero_le _)).mono' (hMeas p hp).aestronglyMeasurable
          (Eventually.of_forall fun y => by simpa using hPrice 0 (Nat.zero_le _) p hp y)
      apply HasFDerivAt.fderiv
      apply hasFDerivAt_integral_of_dominated_of_fderiv_le (s := U) (bound := W 1)
        (hU.mem_nhds hp) (Eventually.mono (hU.mem_nhds hp) fun b hb => (hMeas b hb).aestronglyMeasurable)
        hInt (hPartMeas p hp).aestronglyMeasurable
      · exact Eventually.of_forall fun y b hb => by simpa using hPartPrice 0 (Nat.zero_le _) b hb y
      · exact hW 1 (Nat.succ_le_succ (Nat.zero_le _))
      · exact Eventually.of_forall fun y b hb => (hDiff y b hb).hasFDerivAt
    intro p hp
    have hNear : (fderiv ℝ (fun b => ∫ y, f y b ∂μ)) =ᶠ[𝓝 p] fun b => ∫ y, f' y b ∂μ :=
      Eventually.mono (hU.mem_nhds hp) hEq
    rw [iteratedFDeriv_succ_eq_comp_right, Function.comp_apply,
      (hNear.iteratedFDeriv (𝕜 := ℝ) k).eq_of_nhds,
      ih hPart hPartMeas (fun i hi => hW (i + 1) (Nat.succ_le_succ hi)) hPartPrice p hp]
    let I := (continuousMultilinearCurryRightEquiv' ℝ k E V).symm.toLinearIsometry
    refine (I.integral_comp_comm (μ := μ) (fun y => iteratedFDeriv ℝ k (f' y) p)).symm.trans ?_
    exact integral_congr_ae (Eventually.of_forall fun y => by
      simp only [I, LinearIsometryEquiv.coe_toLinearIsometry,
        iteratedFDeriv_succ_eq_comp_right, Function.comp_apply, f'])

end QG.Scalar.Geometry.NativeFractionSurvivorJets
