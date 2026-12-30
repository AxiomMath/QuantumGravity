import QG.Scalar.Scattering.Collision.Angular.SubleadingElasticRow
import QG.Scalar.Scattering.Collision.Angular.AngularSchur

/-! Realization of the scalar elastic series as a bounded fibre operator. -/

noncomputable section

open Filter Function MeasureTheory NormedSpace Set
open scoped ComplexConjugate InnerProductSpace

namespace QG.Scalar.Scattering

open ScalarModel
open private BoundedFibreKernel.scale BoundedFibreKernel.operator_scale
  BoundedFibreKernel.operator_hasSum from QG.Scalar.Scattering.Collision.Angular.AngularOperator
open private elasticTerm elasticTerm_norm elasticPower_column_integrable
  elasticPower_column_le from QG.Scalar.Scattering.Collision.Angular.SubleadingElastic

private local instance : IsFiniteMeasure phaseTwo :=
  ⟨by rw [phaseTwo_univ_eq]; exact ENNReal.ofReal_lt_top⟩

/-- The exact scalar row as a bounded kernel on the two-body angular fibre. -/
def subleadingElasticFibre (c : Constants) (A : CollisionData) {ξ : ℝ} (hξ : 0 < ξ) :
    BoundedFibreKernel Angle where
  value := subleadingElasticRow c A ξ
  measurable := subleadingElasticRow_measurable c A ξ
  bound := (subleadingElasticRow_bounded c A hξ).choose
  bound_nonneg := (subleadingElasticRow_bounded c A hξ).choose_spec.1
  entry_le := (subleadingElasticRow_bounded c A hξ).choose_spec.2

theorem subleadingElasticFibre_isSelfAdjoint (c : Constants) (A : CollisionData) {ξ : ℝ}
    (hξ : 0 < ξ) : IsSelfAdjoint ((subleadingElasticFibre c A hξ).operator phaseTwo) := by
  rw [isSelfAdjoint_iff, ContinuousLinearMap.star_eq_adjoint]
  refine BoundedFibreKernel.operator_adjoint phaseTwo _ _ fun b a => ?_
  change subleadingElasticRow c A ξ a b = conj (subleadingElasticRow c A ξ b a)
  rw [subleadingElasticRow_comm c A ξ a b]
  simp only [subleadingElasticRow, Complex.conj_ofReal]

private def elasticFibrePower (K : BoundedFibreKernel Angle) (j : ℕ) : BoundedFibreKernel Angle where
  value := subleadingElasticPower K.value j
  measurable := subleadingElasticPower_measurable K.measurable j
  bound := K.bound * (phaseTwo.real univ * K.bound)^j
  bound_nonneg :=
    mul_nonneg K.bound_nonneg (pow_nonneg (mul_nonneg ENNReal.toReal_nonneg K.bound_nonneg) j)
  entry_le := subleadingElasticPower_norm_le K.entry_le j

private theorem elasticFibrePower_operator (K : BoundedFibreKernel Angle) (j : ℕ) :
    (elasticFibrePower K j).operator phaseTwo = (K.operator phaseTwo)^(j+1) := by
  induction j with
  | zero =>
    rw [zero_add, pow_one]
    exact BoundedFibreKernel.operator_congr phaseTwo rfl
  | succ j ih =>
    have h : (K.comp phaseTwo (elasticFibrePower K j)).value = (elasticFibrePower K (j+1)).value :=
      rfl
    rw [← BoundedFibreKernel.operator_congr phaseTwo h, BoundedFibreKernel.operator_comp, ih]
    exact (pow_succ' (K.operator phaseTwo) (j+1)).symm

private def elasticFibreTerm (K : BoundedFibreKernel Angle) (j : ℕ) : BoundedFibreKernel Angle where
  value b a := elasticTerm K.value b a j
  measurable := measurable_const.mul (subleadingElasticPower_measurable K.measurable j)
  bound := K.bound * ((phaseTwo.real univ * K.bound)^j / j.factorial)
  bound_nonneg := mul_nonneg K.bound_nonneg
    (div_nonneg (pow_nonneg (mul_nonneg ENNReal.toReal_nonneg K.bound_nonneg) j) (by positivity))
  entry_le := subleadingElasticSeries_term_bound K.entry_le j

private theorem elasticFibreTerm_operator (K : BoundedFibreKernel Angle) (j : ℕ) :
    (elasticFibreTerm K j).operator phaseTwo =
      (Complex.I^j / ((j+1).factorial : ℂ)) • (K.operator phaseTwo)^(j+1) := by
  let a : ℂ := Complex.I^j / ((j+1).factorial : ℂ)
  have h : (BoundedFibreKernel.scale a (elasticFibrePower K j)).value = (elasticFibreTerm K j).value := rfl
  rw [← BoundedFibreKernel.operator_congr phaseTwo h, BoundedFibreKernel.operator_scale,
    elasticFibrePower_operator]

/-- The explicitly summed scalar angular kernel. -/
def subleadingElasticFibreSeries (K : BoundedFibreKernel Angle) : BoundedFibreKernel Angle where
  value := subleadingElasticSeries K.value
  measurable := subleadingElasticSeries_measurable K.measurable
  bound := K.bound * Real.exp (phaseTwo.real univ * K.bound)
  bound_nonneg := mul_nonneg K.bound_nonneg (Real.exp_pos _).le
  entry_le := subleadingElasticSeries_norm_le K.entry_le

theorem subleadingElasticFibreSeries_operator_hasSum (K : BoundedFibreKernel Angle) :
    HasSum (fun j : ℕ => (Complex.I^j / ((j+1).factorial : ℂ)) • (K.operator phaseTwo)^(j+1))
      ((subleadingElasticFibreSeries K).operator phaseTwo) := by
  have hSum : HasSum (fun j => (elasticFibreTerm K j).operator phaseTwo)
      ((subleadingElasticFibreSeries K).operator phaseTwo) :=
    BoundedFibreKernel.operator_hasSum phaseTwo
      (subleadingElasticSeries_majorant_hasSum K.bound).summable
      (fun b a => (subleadingElasticSeries_summable_norm K.entry_le b a).of_norm.hasSum)
  simpa only [elasticFibreTerm_operator] using hSum

/-- The nonconstant operator exponential is the scalar series times i. -/
theorem subleadingElasticFibreSeries_exp (K : BoundedFibreKernel Angle) :
    exp (Complex.I • K.operator phaseTwo) - 1 =
      Complex.I • (subleadingElasticFibreSeries K).operator phaseTwo := by
  let T := K.operator phaseTwo
  have he : HasSum (fun j : ℕ => (Complex.I^(j+1) / ((j+1).factorial : ℂ)) • T^(j+1))
      (exp (Complex.I • T) - 1) := by
    have h := (hasSum_nat_add_iff' 1).2 (exp_series_hasSum_exp' (𝕂 := ℂ) (Complex.I • T))
    simpa only [Finset.sum_range_one, Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero,
      one_smul, smul_pow, smul_smul, one_mul, div_eq_inv_mul, mul_comm] using h
  apply he.unique
  have hs := (subleadingElasticFibreSeries_operator_hasSum K).const_smul Complex.I
  convert hs using 1
  funext j
  rw [smul_smul, pow_succ' Complex.I, mul_div_assoc]

/-- Divide the exponential pairing by i to obtain the scalar double integral. -/
theorem subleadingElasticFibreSeries_pairing (K : BoundedFibreKernel Angle)
    (u v : Lp ℂ 2 phaseTwo) :
    ⟪v,(exp (Complex.I • K.operator phaseTwo)-1) u⟫_ℂ / Complex.I =
      ∫ b, ∫ a, conj (v b) * subleadingElasticSeries K.value b a * u a ∂phaseTwo ∂phaseTwo := by
  let J := subleadingElasticFibreSeries K
  rw [subleadingElasticFibreSeries_exp, smul_apply, inner_smul_right,
    mul_div_cancel_left₀ _ Complex.I_ne_zero, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [J.operator_ae_eq phaseTwo u] with b hb
  rw [RCLike.inner_apply']
  change conj (v b) * J.operator phaseTwo u b = _
  rw [hb]
  change conj (v b) * (∫ a, subleadingElasticSeries K.value b a * u a ∂phaseTwo) = _
  simp only [integral_const_mul, mul_assoc]

private theorem elasticFibreSeries_column_le (K : BoundedFibreKernel Angle) {L : ℝ}
    (hL : 0 ≤ L) (hSmall : L ≤ 1/2)
    (hCol : ∀ a, (∫ b, ‖K.value b a‖ ∂phaseTwo) ≤ L) (a : Angle) :
    (∫ b, ‖(subleadingElasticFibreSeries K).value b a‖ ∂phaseTwo) ≤ 2*L := by
  let F (j : ℕ) (b : Angle) := ‖(elasticFibreTerm K j).value b a‖
  have hMeas (j : ℕ) : Measurable (F j) :=
    (((elasticFibreTerm K j).measurable).comp
      (measurable_id.prodMk measurable_const : Measurable (fun b : Angle => (b,a)))).norm
  have hInt (j : ℕ) : Integrable (F j) phaseTwo :=
    Integrable.of_bound (hMeas j).aestronglyMeasurable (elasticFibreTerm K j).bound
      (Eventually.of_forall fun b => by rw [norm_norm]; exact (elasticFibreTerm K j).entry_le b a)
  have hEntry (j : ℕ) (b : Angle) : F j b ≤ ‖subleadingElasticPower K.value j b a‖ := by
    change ‖elasticTerm K.value b a j‖ ≤ _
    rw [elasticTerm_norm]
    apply div_le_self (norm_nonneg _)
    exact_mod_cast Nat.one_le_of_lt (Nat.factorial_pos _)
  have hGeom : HasSum (fun j : ℕ => L^(j+1)) (L*(1-L)⁻¹) := by
    simpa only [pow_succ'] using (hasSum_geometric_of_lt_one hL (by linarith)).mul_left L
  have hTerm (j : ℕ) : (∫ b, F j b ∂phaseTwo) ≤ L^(j+1) :=
    (integral_mono (hInt j) (elasticPower_column_integrable K.measurable K.entry_le j a)
      (hEntry j)).trans (elasticPower_column_le K.measurable K.entry_le hL hCol j a)
  have hTermSum : Summable (fun j => ∫ b, F j b ∂phaseTwo) :=
    hGeom.summable.of_nonneg_of_le (fun j => integral_nonneg fun b => norm_nonneg _) hTerm
  have hMaj := subleadingElasticSeries_majorant_hasSum K.bound
  have hIntSum : Integrable (fun b => ∑' j, F j b) phaseTwo :=
    Integrable.of_bound (Measurable.tsum hMeas).aestronglyMeasurable _
      (Eventually.of_forall fun b => tsum_of_norm_bounded hMaj fun j => by
        rw [norm_norm]
        exact (elasticFibreTerm K j).entry_le b a)
  have hSerInt : Integrable (fun b => ‖(subleadingElasticFibreSeries K).value b a‖) phaseTwo := by
    let J := subleadingElasticFibreSeries K
    have hm := (J.measurable.comp
      (measurable_id.prodMk measurable_const : Measurable (fun b : Angle => (b,a)))).norm
    exact Integrable.of_bound hm.aestronglyMeasurable J.bound
      (Eventually.of_forall fun b => by rw [norm_norm]; exact J.entry_le b a)
  calc
    _ ≤ ∫ b, ∑' j, F j b ∂phaseTwo := by
      refine integral_mono hSerInt hIntSum fun b => ?_
      exact norm_tsum_le_tsum_norm (subleadingElasticSeries_summable_norm K.entry_le b a)
    _ = ∑' j, ∫ b, F j b ∂phaseTwo :=
      (integral_tsum_of_summable_integral_norm hInt
        (by simpa only [F, norm_norm] using hTermSum)).symm
    _ ≤ L*(1-L)⁻¹ := hGeom.tsum_eq ▸ hTermSum.tsum_le_tsum hTerm hGeom.summable
    _ ≤ 2*L := by
      have hInv : (1-L)⁻¹ ≤ (2 : ℝ) := by
        simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1/2) (show 1/2 ≤ 1-L by linarith)
      exact (mul_le_mul_of_nonneg_left hInv hL).trans_eq (mul_comm _ _)

private theorem elasticFibre_operator_integral_norm_le (K : BoundedFibreKernel Angle) {C : ℝ}
    (hCol : ∀ a, (∫ b, ‖K.value b a‖ ∂phaseTwo) ≤ C) (u : Lp ℂ 2 phaseTwo) :
    (∫ b, ‖K.operator phaseTwo u b‖ ∂phaseTwo) ≤ C * ∫ a, ‖u a‖ ∂phaseTwo := by
  have hu : Integrable u phaseTwo := (Lp.memLp u).integrable (by norm_num)
  let F (b a : Angle) := ‖K.value b a‖ * ‖u a‖
  have hF : Integrable (uncurry F) (phaseTwo.prod phaseTwo) := by
    refine ((hu.norm.const_mul K.bound).comp_snd phaseTwo).mono'
      (K.measurable.norm.aestronglyMeasurable.mul hu.norm.aestronglyMeasurable.comp_snd)
      (Eventually.of_forall fun z => ?_)
    dsimp only [F, uncurry]
    rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (K.entry_le _ _) (norm_nonneg _)
  have hKu : Integrable (K.operator phaseTwo u) phaseTwo := (Lp.memLp _).integrable (by norm_num)
  calc
    _ ≤ ∫ b, ∫ a, F b a ∂phaseTwo ∂phaseTwo := by
      refine integral_mono_ae hKu.norm hF.integral_prod_left ?_
      filter_upwards [K.operator_ae_eq phaseTwo u] with b hb
      rw [hb]
      simpa only [BoundedFibreKernel.act, norm_mul, F] using
        (norm_integral_le_integral_norm (μ := phaseTwo) (fun a => K.value b a * u a))
    _ = ∫ a, (∫ b, ‖K.value b a‖ ∂phaseTwo)*‖u a‖ ∂phaseTwo := by
      rw [integral_integral_swap hF]
      simp only [F, integral_mul_const]
    _ ≤ ∫ a, C * ‖u a‖ ∂phaseTwo := by
      refine integral_mono ?_ (hu.norm.const_mul C) fun a =>
        mul_le_mul_of_nonneg_right (hCol a) (norm_nonneg _)
      simpa only [uncurry_apply_pair, F, integral_mul_const] using hF.integral_prod_right
    _ = _ := integral_const_mul _ _

/-- A small column integral bound controls the L¹ norm of the nonconstant
elastic exponential for real times of absolute value at most one. -/
theorem subleadingElasticFibre_exp_integral_norm_le (K : BoundedFibreKernel Angle)
    {L t : ℝ} (hL : 0 ≤ L) (hSmall : L ≤ 1/2) (ht : |t| ≤ 1)
    (hCol : ∀ a, (∫ b, ‖K.value b a‖ ∂phaseTwo) ≤ L) (u : Lp ℂ 2 phaseTwo) :
    (∫ b, ‖(exp (t • (Complex.I • K.operator phaseTwo))-1) u b‖ ∂phaseTwo) ≤
      2*L*(∫ a, ‖u a‖ ∂phaseTwo) := by
  let Kt := BoundedFibreKernel.scale (t : ℂ) K
  have hScaledCol (a : Angle) : (∫ b, ‖Kt.value b a‖ ∂phaseTwo) ≤ L := by
    simp only [Kt, BoundedFibreKernel.scale, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      integral_const_mul]
    exact (mul_le_mul_of_nonneg_left (hCol a) (abs_nonneg t)).trans
      (mul_le_of_le_one_left hL ht)
  have hScale : Complex.I • Kt.operator phaseTwo = t • (Complex.I • K.operator phaseTwo) := by
    dsimp only [Kt]
    rw [BoundedFibreKernel.operator_scale]
    calc
      _ = (t : ℂ) • (Complex.I • K.operator phaseTwo) := smul_comm _ _ _
      _ = _ := IsScalarTower.algebraMap_smul ℂ t _
  let J := subleadingElasticFibreSeries Kt
  rw [← hScale, subleadingElasticFibreSeries_exp, smul_apply]
  have hAE : (fun b => ‖(Complex.I • J.operator phaseTwo u : Lp ℂ 2 phaseTwo) b‖) =ᵐ[phaseTwo]
      (fun b => ‖J.operator phaseTwo u b‖) := by
    filter_upwards [Lp.coeFn_smul Complex.I (J.operator phaseTwo u)] with b hb
    rw [hb, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
  rw [integral_congr_ae hAE]
  exact elasticFibre_operator_integral_norm_le J (elasticFibreSeries_column_le Kt hL hSmall hScaledCol) u

end QG.Scalar.Scattering
