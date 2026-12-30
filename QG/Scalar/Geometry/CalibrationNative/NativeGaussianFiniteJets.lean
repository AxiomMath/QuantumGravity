import QG.Scalar.Geometry.CalibrationNative.NativeGaussianJets

/-! All finite jets of the corrected middle Gaussian comparison. -/

noncomputable section
open MeasureTheory Filter
open scoped Topology NNReal ContDiff
namespace QG.Scalar.Geometry.NativeGaussianFiniteJets
open NativeGaussianComparison NativeGaussianJets

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 500000

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [IsProbabilityMeasure μ]

set_option backward.isDefEq.respectTransparency false in
theorem iteratedFDeriv_average (k : ℕ) {B : E → V} (hB : ContDiff ℝ k B) {M : ℕ → ℝ}
    (hM : ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i B x‖ ≤ M i) (ε : ℝ) :
    iteratedFDeriv ℝ k (NativeGaussianComparison.average μ ε B) = NativeGaussianComparison.average μ ε (iteratedFDeriv ℝ k B) := by
  induction k with
  | zero =>
    funext x
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_def, NativeGaussianComparison.average]
    have hi₀ : Integrable (fun ξ => B (x + ε • ξ)) μ :=
      (integrable_const (μ := μ) (M 0)).mono' (hB.continuous.comp
        (show Continuous (fun ξ : E => x + ε • ξ) by fun_prop)).aestronglyMeasurable
        (Eventually.of_forall fun ξ => by simpa using hM 0 le_rfl (x + ε • ξ))
    exact ((continuousMultilinearCurryFin0 ℝ E V).symm.toContinuousLinearEquiv.toContinuousLinearMap.integral_comp_comm hi₀).symm
  | succ k ih =>
    funext x
    have hBk : ContDiff ℝ k B := hB.of_le (by exact_mod_cast Nat.le_succ k)
    have hb : ContDiff ℝ 1 (iteratedFDeriv ℝ k B) :=
      hB.iteratedFDeriv_right (by exact_mod_cast (show 1 + k ≤ k + 1 by omega))
    have hBound (x : E) : ‖fderiv ℝ (iteratedFDeriv ℝ k B) x‖ ≤ M (k + 1) := by
      rw [norm_fderiv_iteratedFDeriv]
      exact hM _ le_rfl _
    have hD := average_hasFDerivAt (μ := μ) hb (hM k (Nat.le_succ k)) hBound ε x
    rw [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply,
      ih hBk (fun i hi => hM i (hi.trans (Nat.le_succ k))), hD.fderiv]
    let e := (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) V).symm
    change e (∫ ξ, fderiv ℝ (iteratedFDeriv ℝ k B) (x + ε • ξ) ∂μ) =
      ∫ ξ, e (fderiv ℝ (iteratedFDeriv ℝ k B) (x + ε • ξ)) ∂μ
    let resultGroup : NormedAddCommGroup (ContinuousMultilinearMap ℝ (fun _ : Fin (k + 1) => E) V) :=
      ContinuousMultilinearMap.normedAddCommGroup
    let inputGroup : NormedAddCommGroup (E [×k]→L[ℝ] V) := ContinuousMultilinearMap.normedAddCommGroup'
    let derivativeGroup : NormedAddCommGroup (E →L[ℝ] E [×k]→L[ℝ] V) := ContinuousLinearMap.toNormedAddCommGroup
    let toJet : (E →L[ℝ] E [×k]→L[ℝ] V) ≃ₗᵢ[ℝ] (E [×k + 1]→L[ℝ] V) := e
    exact (@LinearIsometry.integral_comp_comm E (E →L[ℝ] E [×k]→L[ℝ] V)
      (E [×k + 1]→L[ℝ] V) _ μ ℝ _ derivativeGroup _ resultGroup _ _ _ _ _
      toJet.toLinearIsometry (fun ξ => fderiv ℝ (iteratedFDeriv ℝ k B) (x + ε • ξ))).symm

omit [CompleteSpace V] in
private theorem continuous_average {B : E → V} (hB : Continuous B)
    {M : ℝ} (hM : ∀ x, ‖B x‖ ≤ M) (ε : ℝ) :
    Continuous (average μ ε B) := by
  rw [continuous_iff_continuousAt]
  intro x
  apply continuousAt_of_dominated (bound := fun _ => M)
  · exact .of_forall fun p => (hB.comp (show Continuous (fun ξ : E => p + ε • ξ) by fun_prop)).aestronglyMeasurable
  · exact .of_forall fun p => .of_forall fun ξ => hM _
  · exact integrable_const _
  · exact .of_forall fun ξ =>
      (hB.comp (continuous_id.add continuous_const)).continuousAt

/-- The Gaussian comparison requires only the orders actually used at
the finite mesh stage. -/
theorem contDiff_average (k : ℕ) {B : E → V} (hB : ContDiff ℝ k B)
    {M : ℕ → ℝ} (hM : ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i B x‖ ≤ M i) (ε : ℝ) :
    ContDiff ℝ k (average μ ε B) := by
  apply contDiff_nat_iff_continuous_differentiable.mpr
  have hEq (i : ℕ) (hi : i ≤ k) :=
    iteratedFDeriv_average (μ := μ) i (hB.of_le (by exact_mod_cast hi))
      (fun j hj => hM j (hj.trans hi)) ε
  constructor
  · intro i hi
    rw [hEq i hi]
    exact continuous_average (hB.continuous_iteratedFDeriv (by exact_mod_cast hi)) (hM i hi) ε
  · intro i hi
    rw [hEq i hi.le]
    intro x
    have hBi : ContDiff ℝ 1 (iteratedFDeriv ℝ i B) :=
      hB.iteratedFDeriv_right (by exact_mod_cast (show 1 + i ≤ k by omega))
    have hNext (z : E) : ‖fderiv ℝ (iteratedFDeriv ℝ i B) z‖ ≤ M (i + 1) := by
      rw [norm_fderiv_iteratedFDeriv]
      exact hM _ hi _
    exact (average_hasFDerivAt (μ := μ) hBi (hM i hi.le) hNext ε x).differentiableAt

variable [CompleteSpace E]

/-- The exact corrected symbol has a quadratic Gaussian bias at every
finite derivative order, with the global derivative suprema displayed. -/
theorem heatCorrected_average_iteratedFDeriv_le (k : ℕ) (B C : E → V)
    {M : ℕ → ℝ≥0} {N : ℕ → ℝ}
    (hB : ContDiff ℝ (k + 2 : ℕ) B) (hC : ContDiff ℝ k C)
    (hM : ∀ i ≤ k + 2, ∀ x, ‖iteratedFDeriv ℝ i B x‖ ≤ M i)
    (hN : ∀ i ≤ k, ∀ x, ‖iteratedFDeriv ℝ i C x‖ ≤ N i)
    (h₁ : Integrable (fun ξ : E => ‖ξ‖) μ)
    (h₂ : Integrable (fun ξ : E => ‖ξ‖ ^ 2) μ)
    (hZero : ∫ ξ : E, ξ ∂μ = 0) (ε : ℝ) (x : E) :
    let Q := NativeGaussianComparison.average μ ε (fun z => B z - ε ^ 2 • C z)
    ContDiff ℝ k Q ∧ ‖iteratedFDeriv ℝ k (fun z => Q z - B z) x‖ ≤
      ε ^ 2 * ((M (k + 2) : ℝ) * (∫ ξ : E, ‖ξ‖ ^ 2 ∂μ) + N k) := by
  let S (z : E) := B z - ε ^ 2 • C z
  have hBn : ContDiff ℝ k B := hB.of_le (by exact_mod_cast (show k ≤ k + 2 by omega))
  have hS : ContDiff ℝ k S := hBn.sub (contDiff_const.smul hC)
  have hEq (n : ℕ) (hn : n ≤ k) : iteratedFDeriv ℝ n S =
      fun z => iteratedFDeriv ℝ n B z - ε ^ 2 • iteratedFDeriv ℝ n C z := by
    funext z
    change iteratedFDeriv ℝ n (B - (fun _ : E => ε ^ 2) • C) z = _
    rw [iteratedFDeriv_sub_apply (hBn.contDiffAt.of_le (by exact_mod_cast hn))
      ((contDiff_const.smul hC).contDiffAt.of_le (by exact_mod_cast hn))]
    change _ - iteratedFDeriv ℝ n (ε ^ 2 • C) z = _
    rw [iteratedFDeriv_const_smul_apply (hC.contDiffAt.of_le (by exact_mod_cast hn))]
  have hPrice (n : ℕ) (hn : n ≤ k) (z : E) : ‖iteratedFDeriv ℝ n S z‖ ≤ M n + ε ^ 2 * N n := by
    rw [hEq n hn]
    refine (norm_sub_le _ _).trans (add_le_add (hM n (by omega) z) ?_)
    rw [norm_smul, Real.norm_of_nonneg (sq_nonneg ε)]
    exact mul_le_mul_of_nonneg_left (hN n hn z) (sq_nonneg ε)
  have hD : ContDiff ℝ 2 (iteratedFDeriv ℝ k B) := hB.iteratedFDeriv_right (by exact_mod_cast (show 2 + k ≤ k + 2 by omega))
  have hLip : LipschitzWith (M (k + 2)) (fderiv ℝ (iteratedFDeriv ℝ k B)) := by
    have hNext : ContDiff ℝ 1 (iteratedFDeriv ℝ (k + 1) B) := hB.iteratedFDeriv_right (by exact_mod_cast (show 1 + (k + 1) ≤ k + 2 by omega))
    have hNextLip : LipschitzWith (M (k + 2)) (iteratedFDeriv ℝ (k + 1) B) :=
      lipschitzWith_of_nnnorm_fderiv_le (hNext.differentiable one_ne_zero) fun z => by
        rw [← NNReal.coe_le_coe, coe_nnnorm, norm_fderiv_iteratedFDeriv]
        exact hM (k + 2) le_rfl z
    rw [fderiv_iteratedFDeriv (n := k)]
    simpa only [one_mul] using
      (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) => E) V).isometry.lipschitzWith.comp hNextLip
  have hSmooth : ContDiff ℝ k (NativeGaussianComparison.average μ ε S) :=
    contDiff_average k hS hPrice ε
  refine ⟨hSmooth, ?_⟩
  change ‖iteratedFDeriv ℝ k (NativeGaussianComparison.average μ ε S - B) x‖ ≤ _
  rw [iteratedFDeriv_sub_apply hSmooth.contDiffAt hBn.contDiffAt,
    iteratedFDeriv_average (μ := μ) k hS hPrice ε, hEq k le_rfl]
  exact heatCorrected_average_le (iteratedFDeriv ℝ k B) (iteratedFDeriv ℝ k C)
    (hD.differentiable (by norm_num)) hLip
    (hC.continuous_iteratedFDeriv le_rfl) (hN k le_rfl) h₁ h₂ hZero ε x

end QG.Scalar.Geometry.NativeGaussianFiniteJets
