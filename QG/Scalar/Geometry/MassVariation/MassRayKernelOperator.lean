import QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse

/-! The physical Hessian kernel depends continuously and linearly on
the coefficient multipliers in their exact spatial Lebesgue norms. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology InnerProductSpace ENNReal

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Canonical

set_option maxHeartbeats 1100000
set_option synthInstance.maxSize 2048
set_option maxRecDepth 2048

@[reducible] local instance hessOperatorNormed : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] local instance hessOperatorInner : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

local instance hessOperatorComplete : CompleteSpace WeakAuxiliary := PiLp.completeSpace 2 (fun _ : AuxiliarySlot => ScalarCompletion 0)

open private dense_includeCompactWeak includeCompactWeak compactAuxSubmodule weakTestDensity
  weakTestDensity_apply extend_bilinear from QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse

local instance hessOperatorCoeffFact (i j : AuxiliaryJet) : Fact (1 ≤ coefficientExponent i j) :=
  ⟨by
    rcases i with i | i <;> rcases j with j | j <;> norm_num [coefficientExponent]
    rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top
      (ENNReal.div_ne_top (by norm_num) (by norm_num))]
    norm_num [ENNReal.toReal_div]⟩

abbrev WeakHessianCoefficients :=
  ∀ i j : AuxiliaryJet, Lp ℝ (coefficientExponent i j) (volume : Measure Space3)

def WeakHessianCoefficients.kernel (K : WeakHessianCoefficients) : AuxiliaryKernel :=
  fun i j => ⇑(K i j)

private theorem coeff_control (K : WeakHessianCoefficients) :
    AuxiliaryKernelBound K.kernel ‖K‖ := by
  intro i j
  refine ⟨Lp.memLp (K i j), ?_⟩
  change lpNorm (⇑(K i j)) _ _ ≤ _
  rw [← toReal_eLpNorm, ← Lp.norm_def]
  exact (norm_le_pi_norm (K i) j).trans (norm_le_pi_norm K i)

private theorem integrable_compactKernel (K : WeakHessianCoefficients) (u v : compactAuxSubmodule) :
    Integrable (fun x => weakTestDensity K.kernel x u.val v.val) := by
  simpa only [weakTestDensity_apply] using (auxiliaryKernel_control (coeff_control K)
    u.property v.property).1

private def compactKernelEval (K : WeakHessianCoefficients) (u : compactAuxSubmodule) :
    compactAuxSubmodule →ₗ[ℝ] ℝ where
  toFun := fun v => ∫ x, weakTestDensity K.kernel x u.val v.val
  map_add' := fun v w => by
    simpa only [Submodule.coe_add, map_add, Pi.add_apply] using
      integral_add (integrable_compactKernel K u v) (integrable_compactKernel K u w)
  map_smul' := fun r v => by
    simp only [Submodule.coe_smul, map_smul, RingHom.id_apply, smul_eq_mul, integral_const_mul]

private def compactKernelForm (K : WeakHessianCoefficients) :
    compactAuxSubmodule →ₗ[ℝ] compactAuxSubmodule →ₗ[ℝ] ℝ where
  toFun := compactKernelEval K
  map_add' := fun u v => LinearMap.ext fun w => by
    simpa only [compactKernelEval, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, map_add,
      LinearMap.add_apply, Pi.add_apply] using
      integral_add (integrable_compactKernel K u w) (integrable_compactKernel K v w)
  map_smul' := fun r u => LinearMap.ext fun v => by
    simp only [compactKernelEval, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_smul, map_smul,
      RingHom.id_apply, LinearMap.smul_apply, smul_eq_mul, integral_const_mul]

private theorem compactKernelForm_apply (K : WeakHessianCoefficients) (u v : compactAuxSubmodule) :
    compactKernelForm K u v = ∫ x, auxiliaryKernelDensity K.kernel (testAux u.val) (testAux v.val) x := by
  change (∫ x, weakTestDensity K.kernel x u.val v.val) = _
  simp only [weakTestDensity_apply]

private theorem kernelDensity_add (K L : WeakHessianCoefficients) (u v : Aux) :
    auxiliaryKernelDensity (K + L).kernel u v =ᵐ[volume]
      auxiliaryKernelDensity K.kernel u v + auxiliaryKernelDensity L.kernel u v := by
  have h (i j : AuxiliaryJet) := Lp.coeFn_add (K i j) (L i j)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with x hx
  simp only [auxiliaryKernelDensity, WeakHessianCoefficients.kernel, Pi.add_apply]
  simp only [Pi.add_apply] at hx
  simp only [hx, add_mul, Finset.sum_add_distrib]

private theorem kernelDensity_smul (r : ℝ) (K : WeakHessianCoefficients) (u v : Aux) :
    auxiliaryKernelDensity (r • K).kernel u v =ᵐ[volume]
      r • auxiliaryKernelDensity K.kernel u v := by
  have h (i j : AuxiliaryJet) := Lp.coeFn_smul r (K i j)
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (h i)] with x hx
  simp only [auxiliaryKernelDensity, WeakHessianCoefficients.kernel, Pi.smul_apply, smul_eq_mul]
  simp only [Pi.smul_apply, smul_eq_mul] at hx
  simp only [hx, Finset.mul_sum, mul_assoc]

private def kernelOperatorBound : ℝ := (Fintype.card AuxiliaryJet : ℝ)^2 * testSobolevConstant^2

private theorem kernelOperatorBound_nonneg : 0 ≤ kernelOperatorBound := by
  unfold kernelOperatorBound
  positivity

private theorem compactKernelForm_bound (K : WeakHessianCoefficients) (u v : compactAuxSubmodule) :
    ‖compactKernelForm K u v‖ ≤
      (kernelOperatorBound * ‖K‖) * ‖includeCompactWeak u‖ * ‖includeCompactWeak v‖ := by
  change _ ≤ _ * ‖includeWeakAux u.val‖ * ‖includeWeakAux v.val‖
  rw [compactKernelForm_apply, Real.norm_eq_abs, includeWeakAux_norm, includeWeakAux_norm]
  exact (auxiliaryKernel_control (coeff_control K) u.property v.property).2

private def kernelBilin (K : WeakHessianCoefficients) : WeakAuxiliary →L[ℝ] WeakAuxiliary →L[ℝ] ℝ :=
  (extend_bilinear includeCompactWeak dense_includeCompactWeak (compactKernelForm K)
    (mul_nonneg kernelOperatorBound_nonneg (norm_nonneg _)) (compactKernelForm_bound K)).choose

private theorem kernelBilin_apply_compact (K : WeakHessianCoefficients) (u v : compactAuxSubmodule) :
    kernelBilin K (includeCompactWeak u) (includeCompactWeak v) = compactKernelForm K u v :=
  (extend_bilinear includeCompactWeak dense_includeCompactWeak (compactKernelForm K)
    (mul_nonneg kernelOperatorBound_nonneg (norm_nonneg _)) (compactKernelForm_bound K)).choose_spec u v

private theorem kernelBilin_bound (K : WeakHessianCoefficients) (u v : WeakAuxiliary) :
    ‖kernelBilin K u v‖ ≤ (kernelOperatorBound * ‖K‖) * ‖u‖ * ‖v‖ := by
  refine dense_includeCompactWeak.induction_on₂
    (p := fun u v => ‖kernelBilin K u v‖ ≤ (kernelOperatorBound * ‖K‖) * ‖u‖ * ‖v‖)
    (isClosed_le (((kernelBilin K).continuous.comp continuous_fst).clm_apply continuous_snd).norm
      ((continuous_const.mul continuous_fst.norm).mul continuous_snd.norm)) ?_ u v
  intro u v
  rw [kernelBilin_apply_compact]
  exact compactKernelForm_bound K u v

private def kernelLinearOperator (K : WeakHessianCoefficients) : WeakAuxiliary →L[ℝ] WeakAuxiliary :=
  continuousLinearMapOfBilin (𝕜 := ℝ) (kernelBilin K)

private theorem kernelLinearOperator_apply (K : WeakHessianCoefficients) (u v : WeakAuxiliary) :
    ⟪kernelLinearOperator K u, v⟫_ℝ = kernelBilin K u v :=
  continuousLinearMapOfBilin_apply _ _ _

private theorem norm_kernelLinearOperator (K : WeakHessianCoefficients) :
    ‖kernelLinearOperator K‖ ≤ kernelOperatorBound * ‖K‖ := by
  refine ContinuousLinearMap.opNorm_le_bound (f := kernelLinearOperator K)
    (mul_nonneg kernelOperatorBound_nonneg (norm_nonneg K)) fun u => ?_
  have h := ContinuousLinearMap.opNorm_le_bound (f := kernelBilin K u)
    (mul_nonneg (mul_nonneg kernelOperatorBound_nonneg (norm_nonneg K)) (norm_nonneg u))
    (kernelBilin_bound K u)
  change ‖(toDual ℝ WeakAuxiliary).symm (kernelBilin K u)‖ ≤ _
  rw [LinearIsometryEquiv.norm_map]
  exact h

private theorem eq_weakOperator_of_tests {S T : WeakAuxiliary →L[ℝ] WeakAuxiliary}
    (h : ∀ u v : compactAuxSubmodule,
      ⟪S (includeCompactWeak u), includeCompactWeak v⟫_ℝ =
        ⟪T (includeCompactWeak u), includeCompactWeak v⟫_ℝ) : S = T := by
  ext u : 1
  apply (ext_inner_right ℝ)
  intro v
  refine dense_includeCompactWeak.induction_on₂
    (p := fun u v => ⟪S u, v⟫_ℝ = ⟪T u, v⟫_ℝ)
    (isClosed_eq ((S.continuous.comp continuous_fst).inner continuous_snd)
      ((T.continuous.comp continuous_fst).inner continuous_snd)) h u v

/-- Assemble the Hessian as a bounded linear function of the
L∞, L³ and L^(3/2) multipliers on the exact weak auxiliary space. -/
def weakHessianOperator : WeakHessianCoefficients →L[ℝ] WeakAuxiliary →L[ℝ] WeakAuxiliary :=
  LinearMap.mkContinuous
    { toFun := kernelLinearOperator
      map_add' := fun K L => by
        apply eq_weakOperator_of_tests
        intro u v
        rw [add_apply, inner_add_left, kernelLinearOperator_apply,
          kernelLinearOperator_apply, kernelLinearOperator_apply,
          kernelBilin_apply_compact, kernelBilin_apply_compact, kernelBilin_apply_compact,
          compactKernelForm_apply, compactKernelForm_apply, compactKernelForm_apply,
          integral_congr_ae (kernelDensity_add K L _ _)]
        exact integral_add (auxiliaryKernel_control (coeff_control K) u.property v.property).1
          (auxiliaryKernel_control (coeff_control L) u.property v.property).1
      map_smul' := fun r K => by
        apply eq_weakOperator_of_tests
        intro u v
        rw [smul_apply, inner_smul_left]
        simp only [starRingEnd_apply, RingHom.id_apply, star_trivial]
        rw [kernelLinearOperator_apply, kernelLinearOperator_apply,
          kernelBilin_apply_compact, kernelBilin_apply_compact, compactKernelForm_apply,
          compactKernelForm_apply, integral_congr_ae (kernelDensity_smul r K _ _)]
        exact integral_const_mul r _ }
    kernelOperatorBound norm_kernelLinearOperator

theorem weakHessianOperator_apply_compact (K : WeakHessianCoefficients)
    (u v : TestAux) (hu : compactAux u) (hv : compactAux v) :
    ⟪weakHessianOperator K (includeWeakAux u), includeWeakAux v⟫_ℝ =
      ∫ x, auxiliaryKernelDensity K.kernel (testAux u) (testAux v) x := by
  change ⟪kernelLinearOperator K (includeCompactWeak ⟨u,hu⟩),
      includeCompactWeak ⟨v,hv⟩⟫_ℝ = _
  rw [kernelLinearOperator_apply, kernelBilin_apply_compact, compactKernelForm_apply]

theorem weakHessianOperator_matches_entrance {c : Constants} {y : Amp} {a : Aux} {C : ℝ}
    (hs : Energy.Stationary c y 0 a) (hy : SmoothEnergy y)
    (hi : InverseBound (Energy.action c y 0) a C)
    (K : WeakHessianCoefficients)
    (hK : ∀ i j, K.kernel i j =ᵐ[volume] canonicalHessianKernel c y a i j) :
    ∃ T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary, T.toContinuousLinearMap = weakHessianOperator K ∧
      ∀ z, ‖T.symm z‖ ≤ C * ‖z‖ := by
  obtain ⟨T, hT, hInv⟩ := weakAuxiliaryInverse_of_InverseBound hs hy hi
  refine ⟨T, ?_, hInv⟩
  apply eq_weakOperator_of_tests
  intro u v
  change ⟪T (includeWeakAux u.val), includeWeakAux v.val⟫_ℝ =
    ⟪weakHessianOperator K (includeWeakAux u.val), includeWeakAux v.val⟫_ℝ
  rw [hT _ _ u.property v.property, weakHessianOperator_apply_compact K _ _ u.property v.property,
    canonical_mixed_hessian_eq_kernel hs hy u.property v.property]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (hK i)] with x hx
  simp only [auxiliaryKernelDensity, hx]

end QG.Scalar.Geometry.Dirichlet
