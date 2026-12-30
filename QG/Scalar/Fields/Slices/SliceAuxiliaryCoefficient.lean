import QG.Scalar.Fields.Slices.SliceCompactLoad

/-! Continuity of the exact strong elliptic test load in its spatial
Schwartz coefficients. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology InnerProductSpace BoundedContinuousFunction

namespace QG.Scalar.Fields
open ScalarModel QG.Geometry QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet

private abbrev SpatialValue := Space3 →ᵇ ℝ
private abbrev SpatialL1 := Space3 →₁[volume] ℝ

private theorem spatialL1_mul_integrable (q : SpatialL1) (f : SpatialValue) :
    Integrable (fun r => q r * f r) :=
  (L1.integrable_coeFn q).mul_bdd f.continuous.aestronglyMeasurable
    (ae_of_all _ fun r => f.norm_coe_le_norm r)

private def spatialL1Load (q : SpatialL1) : SpatialValue →L[ℝ] ℝ :=
  weightedValue q (L1.integrable_coeFn q)

private theorem spatialL1Load_norm_le (q : SpatialL1) : ‖spatialL1Load q‖ ≤ ‖q‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg q)
  intro f
  change ‖∫ r, q r * f r‖ ≤ ‖q‖ * ‖f‖
  calc
    _ ≤ ∫ r, ‖q r * f r‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ r, ‖q r‖ * ‖f‖ :=
      integral_mono (spatialL1_mul_integrable q f).norm ((L1.integrable_coeFn q).norm.mul_const _)
        (fun r => by rw [norm_mul]; exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm r) (norm_nonneg _))
    _ = _ := by rw [integral_mul_const, L1.norm_eq_integral_norm]

private def spatialL1LoadCLM : SpatialL1 →L[ℝ] (SpatialValue →L[ℝ] ℝ) :=
  LinearMap.mkContinuous
    { toFun := spatialL1Load
      map_add' := fun q v => by
        ext f
        change (∫ r, (q + v) r * f r) = (∫ r, q r * f r) + ∫ r, v r * f r
        rw [← integral_add (spatialL1_mul_integrable q f) (spatialL1_mul_integrable v f)]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_add q v] with r hr
        rw [hr, Pi.add_apply, add_mul]
      map_smul' := fun s q => by
        ext f
        change (∫ r, (s • q) r * f r) = s * ∫ r, q r * f r
        rw [← integral_const_mul]
        apply integral_congr_ae
        filter_upwards [Lp.coeFn_smul s q] with r hr
        rw [hr, Pi.smul_apply, smul_eq_mul, mul_assoc] }
    1 (fun q => (spatialL1Load_norm_le q).trans_eq (one_mul _).symm)

private def ellipticTestCLM : Test →L[ℝ] Test :=
  ContinuousLinearMap.id ℝ Test - testLap + testLap.comp testLap

private theorem ellipticTestCLM_apply (q : Test) : ellipticTestCLM q = ellipticTest q := rfl

private def ellipticWeightedTest : Test →L[ℝ] (SpatialValue →L[ℝ] ℝ) :=
  spatialL1LoadCLM.comp ((SchwartzMap.toLpCLM ℝ ℝ 1 volume).comp ellipticTestCLM)

/-- The strong auxiliary residual load produced by moving the elliptic
test operator onto the spatial coefficients. -/
def ellipticAuxiliaryCoefficientLoad (a : AuxiliarySlot → Test) : Auxiliary 2 →L[ℝ] ℝ :=
  ∑ i, (ellipticWeightedTest (a i)).comp (scalarDerivativeBCF [] (by simp) ∘L slot i)

/-- Continuity in the source time follows from continuity of its
Schwartz coefficients, through the bounded spatial L¹ pairing. -/
theorem continuous_ellipticAuxiliaryCoefficientLoad :
    Continuous ellipticAuxiliaryCoefficientLoad :=
  continuous_finsetSum _ fun i _ =>
    ((ellipticWeightedTest.continuous.comp (continuous_apply i)).clm_comp_const _)

private theorem scalarL2_real_inner_integral (q b : Test) :
    ⟪scalarL2 q, scalarL2 b⟫_ℝ = ∫ r, q r * b r := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [q.coeFn_toLp 2 volume, b.coeFn_toLp 2 volume] with r hq hb
  change ⟪q.toLp 2 volume r, b.toLp 2 volume r⟫_ℝ = _
  rw [hq,hb,Real.inner_apply,mul_comm]

theorem ellipticAuxiliaryCoefficientLoad_test (a : AuxiliarySlot → Test) (b : TestAux) :
    ellipticAuxiliaryCoefficientLoad a (includeAux 2 b) =
      ∑ i : AuxiliarySlot, ∫ r, a i r * testSlot i (ellipticAux b) r := by
  simp only [ellipticAuxiliaryCoefficientLoad, sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  let q := ellipticTest (a i)
  let v := scalarDerivativeBCF [] (by simp) (slot i (includeAux 2 b))
  change (∫ r, (ellipticTestCLM (a i)).toLp 1 volume r * v r) = _
  rw [ellipticTestCLM_apply]
  have h : (∫ r, q.toLp 1 volume r * v r) = ∫ r, q r * v r := by
    apply integral_congr_ae
    filter_upwards [q.coeFn_toLp 1 volume] with r hr
    rw [hr]
  rw [h]
  have hv (r : Space3) : v r = testSlot i b r := by
    dsimp only [v]
    rw [slot_test, scalarDerivativeBCF_test]
    rfl
  simp_rw [hv]
  have hi : testSlot i (ellipticAux b) = ellipticTest (testSlot i b) := by
    rcases i with ⟨(_ | _), (_ | _)⟩ <;> rfl
  rw [hi, ← scalarL2_real_inner_integral, ← scalarL2_real_inner_integral, real_inner_comm,
    ← ellipticTest_pairing, ← ellipticTest_pairing]
  exact Finset.sum_congr rfl fun j _ => real_inner_comm _ _

end QG.Scalar.Fields
