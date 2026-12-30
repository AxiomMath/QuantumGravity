import QG.Scalar.Geometry.MassVariation.MassRayHessianTranslation
import Mathlib.Analysis.Normed.Operator.Extend

/-! Represent spatial value and gradient loads in the original weak
Dirichlet test space and commute their representation with translations. -/

noncomputable section
open Filter MeasureTheory InnerProductSpace
open scoped ENNReal NNReal InnerProductSpace ContDiff

namespace QG.Scalar.Geometry.Dirichlet
open QG.ScalarModel QG.Geometry QG.Approximation

set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 2048

@[reducible] private local instance weakLoadNormedSpace : NormedSpace ℝ WeakAuxiliary :=
  PiLp.normedSpace (𝕜 := ℝ) (p := 2) (β := fun _ : AuxiliarySlot => ScalarCompletion 0)

@[reducible] private local instance weakLoadInnerProduct : InnerProductSpace ℝ WeakAuxiliary :=
  PiLp.innerProductSpace (𝕜 := ℝ) (fun _ : AuxiliarySlot => ScalarCompletion 0)

private local instance weakLoadCompleteSpace : CompleteSpace WeakAuxiliary := PiLp.completeSpace 2 (fun _ : AuxiliarySlot => ScalarCompletion 0)

open private compactAuxSubmodule includeCompactWeak dense_includeCompactWeak weakTestJet
  weakTestJet_apply from QG.Scalar.Geometry.MassVariation.MassRayWideWeakInverse
open private holder_nnreal from QG.Scalar.Geometry.Dirichlet.PerturbHolder
open private inner_weakAuxiliaryShift compactAux_shift from QG.Scalar.Geometry.MassVariation.MassRayHessianTranslation

/-- Load exponents dual to the weak value and gradient test norms. -/
def loadExponent : AuxiliaryJet → ℝ≥0∞
  | .inl _ => 6 / 5
  | .inr _ => 2

instance loadExponent_ge_one (i : AuxiliaryJet) : Fact (1 ≤ loadExponent i) := by
  constructor
  rcases i with i | i <;> norm_num [loadExponent]
  rw [← ENNReal.toReal_le_toReal ENNReal.one_ne_top (ENNReal.div_ne_top (by norm_num) (by norm_num))]
  norm_num [ENNReal.toReal_div]

abbrev WeakAuxiliaryLoad := ∀ i : AuxiliaryJet, Lp ℝ (loadExponent i) (volume : Measure Space3)

private theorem holder_six_fifths_six : ENNReal.HolderTriple (6 / 5) 6 1 := by
  have he : ((6 / 5 : ℝ≥0) : ℝ≥0∞) = (6 / 5 : ℝ≥0∞) := by
    rw [ENNReal.coe_div (by norm_num : (5 : ℝ≥0) ≠ 0), ENNReal.coe_ofNat, ENNReal.coe_ofNat]
  rw [← he]
  exact_mod_cast holder_nnreal (6/5) 6 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)

private def weakLoadDensity (F : WeakAuxiliaryLoad) (x : Space3) : TestAux →ₗ[ℝ] ℝ :=
  ∑ i, F i x • weakTestJet x i

private theorem weakLoadDensity_apply (F : WeakAuxiliaryLoad) (x : Space3) (a : TestAux) :
    weakLoadDensity F x a = ∑ i, F i x * auxiliaryJet (testAux a) i x := by
  simp only [weakLoadDensity, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, weakTestJet_apply]

private theorem load_slot_holder (F : WeakAuxiliaryLoad) {a : TestAux} (ha : compactAux a)
    (i : AuxiliaryJet) :
    Integrable (fun x => F i x * auxiliaryJet (testAux a) i x) ∧
      |∫ x, F i x * auxiliaryJet (testAux a) i x| ≤
        ‖F‖ * (testSobolevConstant * dirichlet (testAux a)) := by
  have hvar : QG.ScalarModel.variation (testAux a) := ha
  have normF (j : AuxiliaryJet) : lpNorm (F j) (loadExponent j) volume ≤ ‖F‖ := by
    rw [← toReal_eLpNorm, ← Lp.norm_def]
    exact norm_le_pi_norm F j
  rcases i with q | ⟨q,k⟩
  · let _ := holder_six_fifths_six
    have hu := auxField_sobolev hvar (auxiliarySlot_mem (testAux a) q)
    have hF : MemLp (F (.inl q)) (6 / 5) volume := Lp.memLp _
    have h := spatial_holder_pair hF hu.1
    exact ⟨h.1, h.2.trans (mul_le_mul (normF (.inl q))
      (hu.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (dirichlet_nonneg _)))
      lpNorm_nonneg (norm_nonneg _))⟩
  · have hu := hvar _ (auxiliarySlot_mem (testAux a) q)
    have hF : MemLp (F (.inr (q,k))) 2 volume := Lp.memLp _
    have h := spatial_holder_pair hF (compact_partialD_memLp (hu.2 1) hu.1 2 k)
    exact ⟨h.1, h.2.trans (mul_le_mul (normF (.inr (q,k)))
      ((auxField_partialD_le_dirichlet hvar (auxiliarySlot_mem (testAux a) q) k).trans
        (le_mul_of_one_le_left (dirichlet_nonneg _) (le_max_left _ _)))
      lpNorm_nonneg (norm_nonneg _))⟩

private theorem weakLoadDensity_integrable (F : WeakAuxiliaryLoad) (a : compactAuxSubmodule) :
    Integrable (fun x => weakLoadDensity F x a.val) := by
  simp_rw [weakLoadDensity_apply]
  exact integrable_finsetSum _ fun i _ => (load_slot_holder F a.property i).1

private def compactLoadForm (F : WeakAuxiliaryLoad) : compactAuxSubmodule →ₗ[ℝ] ℝ where
  toFun a := ∫ x, weakLoadDensity F x a.val
  map_add' a b := by
    simpa only [Submodule.coe_add, map_add] using
      integral_add (weakLoadDensity_integrable F a) (weakLoadDensity_integrable F b)
  map_smul' r a := by
    simp only [Submodule.coe_smul, map_smul, RingHom.id_apply, smul_eq_mul, integral_const_mul]

private def weakLoadBound : ℝ := Fintype.card AuxiliaryJet * testSobolevConstant

private theorem weakLoadBound_nonneg : 0 ≤ weakLoadBound := by
  unfold weakLoadBound
  exact mul_nonneg (Nat.cast_nonneg _) testSobolevConstant_pos.le

private theorem compactLoadForm_bound (F : WeakAuxiliaryLoad) (a : compactAuxSubmodule) :
    ‖compactLoadForm F a‖ ≤ (weakLoadBound * ‖F‖) * ‖includeCompactWeak a‖ := by
  change ‖∫ x, weakLoadDensity F x a.val‖ ≤ _ * ‖includeWeakAux a.val‖
  rw [includeWeakAux_norm]
  simp_rw [weakLoadDensity_apply]
  rw [integral_finsetSum _ fun i _ => (load_slot_holder F a.property i).1]
  calc
    _ ≤ ∑ i, ‖∫ x, F i x * auxiliaryJet (testAux a.val) i x‖ := norm_sum_le _ _
    _ ≤ ∑ _ : AuxiliaryJet, ‖F‖ * (testSobolevConstant * dirichlet (testAux a.val)) :=
      Finset.sum_le_sum fun i _ => by simpa only [Real.norm_eq_abs] using (load_slot_holder F a.property i).2
    _ = _ := by simp only [weakLoadBound, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

private def weakLoadFunctional (F : WeakAuxiliaryLoad) : WeakAuxiliary →L[ℝ] ℝ :=
  (compactLoadForm F).extendOfNorm includeCompactWeak

private theorem weakLoadFunctional_apply (F : WeakAuxiliaryLoad) (a : compactAuxSubmodule) :
    weakLoadFunctional F (includeCompactWeak a) = ∫ x, weakLoadDensity F x a.val :=
  LinearMap.extendOfNorm_eq dense_includeCompactWeak ⟨_, compactLoadForm_bound F⟩ a

private theorem weakLoadFunctional_norm (F : WeakAuxiliaryLoad) :
    ‖weakLoadFunctional F‖ ≤ weakLoadBound * ‖F‖ :=
  LinearMap.opNorm_extendOfNorm_le dense_includeCompactWeak
    (mul_nonneg weakLoadBound_nonneg (norm_nonneg _)) (compactLoadForm_bound F)

private theorem weakLoadFunctional_add (F G : WeakAuxiliaryLoad) :
    weakLoadFunctional (F + G) = weakLoadFunctional F + weakLoadFunctional G := by
  ext a : 1
  refine dense_includeCompactWeak.induction_on a
    (isClosed_eq (weakLoadFunctional (F + G)).continuous
      (weakLoadFunctional F + weakLoadFunctional G).continuous) ?_
  intro a
  rw [add_apply, weakLoadFunctional_apply, weakLoadFunctional_apply,
    weakLoadFunctional_apply, ← integral_add (weakLoadDensity_integrable F a) (weakLoadDensity_integrable G a)]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr fun i => Lp.coeFn_add (F i) (G i)] with x hx
  simp only [weakLoadDensity_apply, Pi.add_apply, hx, add_mul, Finset.sum_add_distrib]

private theorem weakLoadFunctional_smul (c : ℝ) (F : WeakAuxiliaryLoad) :
    weakLoadFunctional (c • F) = c • weakLoadFunctional F := by
  ext a : 1
  refine dense_includeCompactWeak.induction_on a
    (isClosed_eq (weakLoadFunctional (c • F)).continuous (c • weakLoadFunctional F).continuous) ?_
  intro a
  rw [smul_apply, weakLoadFunctional_apply, weakLoadFunctional_apply, ← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr fun i => Lp.coeFn_smul c (F i)] with x hx
  simp only [weakLoadDensity_apply, Pi.smul_apply, hx, smul_eq_mul, Finset.mul_sum, mul_assoc]

/-- The unique weak Riesz vector for spatial L^(6/5) value loads and
L² gradient loads. Each exponent refers to spatial Lebesgue measure. -/
def weakAuxiliaryLoad : WeakAuxiliaryLoad →L[ℝ] WeakAuxiliary :=
  (toDual ℝ WeakAuxiliary).symm.toContinuousLinearEquiv.toContinuousLinearMap ∘L
    LinearMap.mkContinuous
      { toFun := weakLoadFunctional
        map_add' := weakLoadFunctional_add
        map_smul' := weakLoadFunctional_smul }
      weakLoadBound weakLoadFunctional_norm

/-- Evaluation of a weak load on any compact auxiliary variation. -/
theorem weakAuxiliaryLoad_test (F : WeakAuxiliaryLoad) (a : TestAux) (ha : compactAux a) :
    ⟪weakAuxiliaryLoad F, includeWeakAux a⟫_ℝ =
      ∫ x, ∑ i, F i x * auxiliaryJet (testAux a) i x := by
  change ⟪(toDual ℝ WeakAuxiliary).symm (weakLoadFunctional F), includeCompactWeak ⟨a,ha⟩⟫_ℝ = _
  rw [toDual_symm_apply, weakLoadFunctional_apply]
  simp only [weakLoadDensity_apply]

/-- Translate the two types of load coefficients in their Lebesgue spaces. -/
def weakAuxiliaryLoadShift (x : Space3) (F : WeakAuxiliaryLoad) : WeakAuxiliaryLoad :=
  fun i => Lp.compMeasurePreserving (· + x) (measurePreserving_add_right volume x) (F i)

private theorem shiftedLoad_test (F : WeakAuxiliaryLoad) (a : TestAux) (x : Space3) :
    (∫ r, ∑ i, weakAuxiliaryLoadShift x F i r * auxiliaryJet (testAux a) i r) =
      ∫ r, ∑ i, F i r * auxiliaryJet (testAux (shiftTestAux (-x) a)) i r := by
  rw [← integral_add_right_eq_self (μ := volume) (fun r =>
    ∑ i, F i r * auxiliaryJet (testAux (shiftTestAux (-x) a)) i r) x]
  apply integral_congr_ae
  filter_upwards [ae_all_iff.mpr fun i => Lp.coeFn_compMeasurePreserving
    (F i) (measurePreserving_add_right volume x)] with r hr
  have he (i : AuxiliaryJet) :
      auxiliaryJet (testAux (shiftTestAux (-x) a)) i (r + x) = auxiliaryJet (testAux a) i r := by
    rw [testAux_shiftTestAux]
    change auxiliaryJetAt (shiftAuxFields (-x) (testAux a)) (r+x) i = auxiliaryJetAt (testAux a) r i
    rw [auxiliaryJetAt_shift, add_assoc, add_neg_cancel, add_zero]
  simp only [weakAuxiliaryLoadShift, hr, he, Function.comp_def]

/-- Translation of the spatial load is translation of its weak Riesz vector. -/
theorem weakAuxiliaryLoad_shift (F : WeakAuxiliaryLoad) (x : Space3) :
    weakAuxiliaryLoad (weakAuxiliaryLoadShift x F) = weakAuxiliaryShift x (weakAuxiliaryLoad F) := by
  apply (ext_inner_right ℝ)
  intro v
  refine dense_includeCompactWeak.induction_on v
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)) ?_
  intro a
  change ⟪weakAuxiliaryLoad (weakAuxiliaryLoadShift x F), includeWeakAux a.val⟫_ℝ =
    ⟪weakAuxiliaryShift x (weakAuxiliaryLoad F), includeWeakAux a.val⟫_ℝ
  rw [inner_weakAuxiliaryShift, weakAuxiliaryShift_test, weakAuxiliaryLoad_test _ _ a.property,
    weakAuxiliaryLoad_test _ _ (compactAux_shift _ _ a.property), shiftedLoad_test]

/-- A smooth orbit of volumetric loads supplies the same finite order
of weak translation regularity required by the actual Hessian inverse. -/
theorem weakAuxiliaryLoad_contDiff_shift {s : ℕ} {F : WeakAuxiliaryLoad}
    (hF : ContDiff ℝ s (fun x => weakAuxiliaryLoadShift x F)) :
    ContDiff ℝ s (fun x => weakAuxiliaryShift x (weakAuxiliaryLoad F)) := by
  simp_rw [← weakAuxiliaryLoad_shift]
  exact weakAuxiliaryLoad.contDiff.comp hF

end QG.Scalar.Geometry.Dirichlet
