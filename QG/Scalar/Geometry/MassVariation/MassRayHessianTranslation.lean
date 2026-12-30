import QG.Scalar.Geometry.MassVariation.MassRayKernelOperator
import QG.Scalar.Geometry.Dirichlet.AuxOrbit
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! Translate the actual weak Hessian and retain its inverse in the
physical weak Dirichlet coordinates. -/

noncomputable section
open Set Filter MeasureTheory InnerProductSpace
open scoped Topology InnerProductSpace ENNReal ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

set_option maxHeartbeats 1000000
set_option maxRecDepth 2048
set_option synthInstance.maxSize 2048

@[reducible] local instance hessShiftNormed : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] local instance hessShiftInner : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

local instance hessShiftComplete : CompleteSpace WeakAuxiliary := PiLp.completeSpace 2 (fun _ : AuxiliarySlot => ScalarCompletion 0)

local instance hessShiftCoeffFact (i j : AuxiliaryJet) : Fact (1 ≤ coefficientExponent i j) :=
  ⟨by
    rcases i with i | i <;> rcases j with j | j <;> norm_num [coefficientExponent]
    rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top
      (ENNReal.div_ne_top (by norm_num) (by norm_num))]
    norm_num [ENNReal.toReal_div]⟩

open private jetsShift restrictShift scalarJets_shift from QG.Scalar.Geometry.Dirichlet.AuxOrbit
open private eq_weakOperator_of_tests from QG.Scalar.Geometry.MassVariation.MassRayKernelOperator
open private compactAux_iff from QG.Scalar.Geometry.Dirichlet.InverseHilbert
open private compactAuxSubmodule from QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse

private def scalarOrderZeroShift (x : Space3) : ScalarCompletion 0 →ₗᵢ[ℝ] ScalarCompletion 0 :=
  restrictShift (scalarSpace 0) (jetsShift 0 x) fun u => by
    refine (dense_scalar 0).induction_on u ?_ ?_
    · exact (Submodule.isClosed_topologicalClosure _).preimage
        ((jetsShift 0 x).continuous.comp continuous_subtype_val)
    · intro f
      change jetsShift 0 x (scalarJets 0 f) ∈ scalarSpace 0
      rw [← scalarJets_shift]
      exact (includeScalar 0 (shiftTest x f)).property

private theorem scalarOrderZeroShift_test (x : Space3) (f : Test) :
    scalarOrderZeroShift x (includeScalar 0 f) = includeScalar 0 (shiftTest x f) :=
  Subtype.ext (scalarJets_shift 0 x f).symm

private theorem scalarOrderZeroShift_cancel (x : Space3) (u : ScalarCompletion 0) :
    scalarOrderZeroShift (-x) (scalarOrderZeroShift x u) = u := by
  refine (dense_scalar 0).induction_on u
    (isClosed_eq ((scalarOrderZeroShift (-x)).continuous.comp (scalarOrderZeroShift x).continuous)
      continuous_id) ?_
  intro f
  rw [scalarOrderZeroShift_test, scalarOrderZeroShift_test]
  congr 1
  ext z
  simp only [shiftTest_apply, add_assoc, neg_add_cancel, add_zero]

private def scalarOrderZeroShiftEquiv (x : Space3) : ScalarCompletion 0 ≃ₗᵢ[ℝ] ScalarCompletion 0 :=
  LinearIsometryEquiv.ofSurjective (scalarOrderZeroShift x) fun u =>
    ⟨scalarOrderZeroShift (-x) u, by simpa only [neg_neg] using scalarOrderZeroShift_cancel (-x) u⟩

/-- Spatial translation acts isometrically on the full weak auxiliary space. -/
def weakAuxiliaryShift (x : Space3) : WeakAuxiliary ≃ₗᵢ[ℝ] WeakAuxiliary :=
  LinearIsometryEquiv.piLpCongrRight 2 fun _ => scalarOrderZeroShiftEquiv x

theorem weakAuxiliaryShift_test (x : Space3) (u : TestAux) :
    weakAuxiliaryShift x (includeWeakAux u) = includeWeakAux (shiftTestAux x u) := by
  apply PiLp.ext
  rintro ⟨(_ | _), (_ | _)⟩ <;> apply scalarOrderZeroShift_test

theorem weakAuxiliaryShift_cancel (x : Space3) (u : WeakAuxiliary) :
    weakAuxiliaryShift (-x) (weakAuxiliaryShift x u) = u := by
  apply PiLp.ext
  intro i
  exact scalarOrderZeroShift_cancel x (u i)

private theorem compactAux_shift (x : Space3) (u : TestAux) (hu : compactAux u) :
    compactAux (shiftTestAux x u) := by
  obtain ⟨hu, hn, hY, hN⟩ := (compactAux_iff _).mp hu
  have hshift {f : Test} (h : HasCompactSupport ⇑f) : HasCompactSupport ⇑(shiftTest x f) := by
    rw [show (shiftTest x f : Function3) = fun r => f (r + x) from funext (shiftTest_apply x f)]
    exact h.comp_homeomorph (Homeomorph.addRight x)
  exact (compactAux_iff _).mpr ⟨hshift hu, hshift hn, fun i => hshift (hY i), fun i => hshift (hN i)⟩

/-- Coefficients of the actual moved weak Hessian, pulled back to the
same physical coordinate space. -/
def weakHessianCoefficientShift (x : Space3) (K : WeakHessianCoefficients) : WeakHessianCoefficients :=
  fun i j => Lp.compMeasurePreserving (· + x) (measurePreserving_add_right volume x) (K i j)

theorem weakHessianCoefficientShift_ae (x : Space3) (K : WeakHessianCoefficients) (i j : AuxiliaryJet) :
    (weakHessianCoefficientShift x K).kernel i j =ᵐ[volume] fun r => K.kernel i j (r + x) :=
  Lp.coeFn_compMeasurePreserving (K i j) (measurePreserving_add_right volume x)

private theorem shiftedKernel_test (K : WeakHessianCoefficients)
    (u v : TestAux) (x : Space3) :
    (∫ r, auxiliaryKernelDensity (weakHessianCoefficientShift x K).kernel (testAux u) (testAux v) r) =
      ∫ r, auxiliaryKernelDensity K.kernel
        (testAux (shiftTestAux (-x) u)) (testAux (shiftTestAux (-x) v)) r := by
  rw [← integral_add_right_eq_self (μ := volume)
    (auxiliaryKernelDensity K.kernel (testAux (shiftTestAux (-x) u)) (testAux (shiftTestAux (-x) v))) x]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr fun i => ae_all_iff.mpr (weakHessianCoefficientShift_ae x K i)]
    with r hr
  have he (u : TestAux) (i : AuxiliaryJet) :
      auxiliaryJet (testAux (shiftTestAux (-x) u)) i (r + x) = auxiliaryJet (testAux u) i r := by
    rw [testAux_shiftTestAux]
    change auxiliaryJetAt (shiftAuxFields (-x) (testAux u)) (r+x) i = auxiliaryJetAt (testAux u) r i
    rw [auxiliaryJetAt_shift, add_assoc, add_neg_cancel, add_zero]
  simp only [auxiliaryKernelDensity, hr, he]

private theorem inner_weakAuxiliaryShift (x : Space3) (u v : WeakAuxiliary) :
    ⟪weakAuxiliaryShift x u, v⟫_ℝ = ⟪u, weakAuxiliaryShift (-x) v⟫_ℝ := by
  have h := (weakAuxiliaryShift x).inner_map_map u (weakAuxiliaryShift (-x) v)
  have hc : weakAuxiliaryShift x (weakAuxiliaryShift (-x) v) = v := by
    simpa only [neg_neg] using weakAuxiliaryShift_cancel (-x) v
  simpa only [hc] using h

/-- The physical translated Hessian is conjugation of the actual
weak operator by the spatial translation group. -/
theorem weakHessianOperator_coefficientShift (K : WeakHessianCoefficients) (x : Space3) :
    weakHessianOperator (weakHessianCoefficientShift x K) =
      (weakAuxiliaryShift x).toContinuousLinearEquiv.toContinuousLinearMap ∘L
        weakHessianOperator K ∘L
        (weakAuxiliaryShift (-x)).toContinuousLinearEquiv.toContinuousLinearMap := by
  apply eq_weakOperator_of_tests
  intro u v
  change ⟪weakHessianOperator (weakHessianCoefficientShift x K) (includeWeakAux u.val),
      includeWeakAux v.val⟫_ℝ =
    ⟪weakAuxiliaryShift x (weakHessianOperator K (weakAuxiliaryShift (-x) (includeWeakAux u.val))),
      includeWeakAux v.val⟫_ℝ
  rw [inner_weakAuxiliaryShift, weakAuxiliaryShift_test, weakAuxiliaryShift_test,
    weakHessianOperator_apply_compact _ _ _ u.property v.property,
    weakHessianOperator_apply_compact _ _ _ (compactAux_shift _ _ u.property)
      (compactAux_shift _ _ v.property),
    shiftedKernel_test]

set_option backward.isDefEq.respectTransparency false in
/-- An exact coefficient derivative in the three multiplier norms
is also the operator-norm derivative of the physical weak Hessian. -/
theorem weakHessianOperator_hasFDerivAt_shift {K : WeakHessianCoefficients} {x : Space3}
    {K' : Space3 →L[ℝ] WeakHessianCoefficients}
    (h : HasFDerivAt (fun s => weakHessianCoefficientShift s K) K' x) :
    HasFDerivAt (fun s => weakHessianOperator (weakHessianCoefficientShift s K))
      (weakHessianOperator ∘L K') x :=
  (weakHessianOperator.hasFDerivAt (x := weakHessianCoefficientShift x K)).comp x h

private def translatedWeakHessianEquiv (T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary)
    (x : Space3) : WeakAuxiliary ≃L[ℝ] WeakAuxiliary :=
  ((weakAuxiliaryShift (-x)).toContinuousLinearEquiv.trans T).trans
    (weakAuxiliaryShift x).toContinuousLinearEquiv

private theorem translatedWeakHessianEquiv_operator (K : WeakHessianCoefficients)
    (T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary) (hT : T.toContinuousLinearMap = weakHessianOperator K)
    (x : Space3) :
    (translatedWeakHessianEquiv T x).toContinuousLinearMap =
      weakHessianOperator (weakHessianCoefficientShift x K) := by
  rw [weakHessianOperator_coefficientShift, ← hT]
  rfl

/-- Conjugation preserves the inverse estimate at every physical translate. -/
theorem weakHessianInverse_shift (K : WeakHessianCoefficients)
    (T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary) (hT : T.toContinuousLinearMap = weakHessianOperator K)
    (x : Space3) (z : WeakAuxiliary) :
    (weakHessianOperator (weakHessianCoefficientShift x K)).inverse (weakAuxiliaryShift x z) =
      weakAuxiliaryShift x (T.symm z) := by
  rw [← translatedWeakHessianEquiv_operator K T hT x, ContinuousLinearMap.inverse_equiv]
  apply (translatedWeakHessianEquiv T x).injective
  change (translatedWeakHessianEquiv T x) ((translatedWeakHessianEquiv T x).symm
      (weakAuxiliaryShift x z)) =
    weakAuxiliaryShift x (T (weakAuxiliaryShift (-x) (weakAuxiliaryShift x (T.symm z))))
  rw [ContinuousLinearEquiv.apply_symm_apply, weakAuxiliaryShift_cancel,
    ContinuousLinearEquiv.apply_symm_apply]

set_option backward.isDefEq.respectTransparency false in
/-- Regularity in the coefficient multiplier norms and in the weak
forcing gives regularity of the translation orbit of the weak solution. -/
theorem weakHessianInverse_contDiffAt_shift (K : WeakHessianCoefficients)
    (T : WeakAuxiliary ≃L[ℝ] WeakAuxiliary) (hT : T.toContinuousLinearMap = weakHessianOperator K)
    {n : ℕ∞} {x : Space3}
    (hK : ContDiffAt ℝ n (fun s => weakHessianCoefficientShift s K) x)
    (z : WeakAuxiliary) (hz : ContDiffAt ℝ n (fun s => weakAuxiliaryShift s z) x) :
    ContDiffAt ℝ n (fun s => weakAuxiliaryShift s (T.symm z)) x := by
  have hOp : ContDiffAt ℝ n (fun s => weakHessianOperator (weakHessianCoefficientShift s K)) x :=
    (weakHessianOperator.contDiff.contDiffAt (x := weakHessianCoefficientShift x K)).comp x hK
  have hInv := contDiffAt_map_inverse (n := n) (translatedWeakHessianEquiv T x)
  rw [translatedWeakHessianEquiv_operator K T hT x] at hInv
  have h := (hInv.comp x hOp).clm_apply hz
  simpa only [Function.comp_apply, weakHessianInverse_shift K T hT] using h

end QG.Scalar.Geometry.Dirichlet
