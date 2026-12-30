import QG.Canonical.Returns
import QG.Recognition.Square
import Mathlib.Probability.Distributions.Gaussian.Multivariate

/-! The centered Gaussian with covariance given by the return-wave charge. -/

noncomputable section
open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace Matrix

namespace QG.Scalar.Fields

open ScalarModel

private theorem sq_integrable {r : Amp} (hr : Amplitude r) :
    Integrable (sq r) volume :=
  integrable_finsetSum _ fun i _ => Recognition.sqInt (hr.1 i)

private theorem continuous_at4 (i : Index) :
    Continuous (fun p : Four => at4 p i) := by
  refine Fin.cases ?_ (fun j => ?_) i
  · exact continuous_fst
  · exact (PiLp.continuous_apply 2 (fun _ : Axis => ℝ) j).comp continuous_snd

private theorem continuous_quantum (c : Constants) : Continuous (quantum c) := by
  change Continuous (fun k : Space3 => c.hbar • (‖k‖, k))
  have h : Continuous (fun k : Space3 => (‖k‖, k)) :=
    (continuous_norm : Continuous (fun k : Space3 => ‖k‖)).prodMk continuous_id
  exact (continuous_const (y := c.hbar)).smul h

private theorem quantum_at4_le (c : Constants) (k : Space3) (i : Index) :
    ‖at4 (quantum c k) i‖ ≤ c.hbar * ‖k‖ := by
  refine Fin.cases ?_ (fun j => ?_) i
  · change ‖c.hbar * ‖k‖‖ ≤ _
    rw [Real.norm_of_nonneg (mul_nonneg c.quantum.le (norm_nonneg _))]
  · change ‖c.hbar * k j‖ ≤ _
    rw [norm_mul, Real.norm_of_nonneg c.quantum.le]
    exact mul_le_mul_of_nonneg_left (PiLp.norm_apply_le k j) c.quantum.le

private theorem sq_weighted_energy (c : Constants) (r : Amp) (k : Space3) :
    sq (xWeight 1 (toEnergy c r)) k = bracket k ^ 2 * (c.hbar * ‖k‖) * sq r k := by
  simp only [ScalarModel.sq, xWeight, toEnergy, weightedAmp, pow_one, Pi.smul_apply, norm_smul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _),
    Real.norm_of_nonneg (show 0 ≤ bracket k from Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt (mul_nonneg c.quantum.le (norm_nonneg _)), Finset.mul_sum, mul_assoc]

private theorem charge_envelope_integrable (c : Constants) {r : Amp} (hr : Amplitude r)
    (henergy : SmoothEnergy (toEnergy c r)) :
    Integrable (fun k => (c.hbar * ‖k‖) ^ 2 * sq r k) volume := by
  have hm : AEStronglyMeasurable (fun k : Space3 => (c.hbar * ‖k‖) ^ 2 * sq r k) volume :=
    ((continuous_const.mul continuous_norm).pow 2).aestronglyMeasurable.mul
      (sq_integrable hr).aestronglyMeasurable
  apply ((sq_integrable (henergy 1)).const_mul c.hbar).mono' hm
  refine ae_of_all _ fun k => ?_
  have hsq : 0 ≤ sq r k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hsq), sq_weighted_energy]
  have hb : ‖k‖ ≤ bracket k ^ 2 := by
    rw [bracket, Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (‖k‖ - 1 / 2)]
  calc
    _ = (c.hbar * ‖k‖) * (c.hbar * ‖k‖) * sq r k := by ring
    _ ≤ (c.hbar * bracket k ^ 2) * (c.hbar * ‖k‖) * sq r k :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hb c.quantum.le)
          (mul_nonneg c.quantum.le (norm_nonneg _))) hsq
    _ = _ := by ring

private def chargeIntegrand (c : Constants) (r : Amp) (i j : Index) (k : Space3) : ℝ :=
  at4 (quantum c k) i * at4 (quantum c k) j * sq r k

theorem charge_second_moment (c : Constants) {r : Amp} (hr : Amplitude r)
    (henergy : SmoothEnergy (toEnergy c r)) (i j : Index) :
    Integrable (fun k => at4 (quantum c k) i * at4 (quantum c k) j * sq r k) volume := by
  have hm (i : Index) : AEStronglyMeasurable (fun k => at4 (quantum c k) i) volume :=
    ((continuous_at4 i).comp (continuous_quantum c)).aestronglyMeasurable
  apply (charge_envelope_integrable c hr henergy).mono'
    (((hm i).mul (hm j)).mul (sq_integrable hr).aestronglyMeasurable)
  refine ae_of_all _ fun k => ?_
  have hsq : 0 ≤ sq r k := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change ‖at4 (quantum c k) i * at4 (quantum c k) j * sq r k‖ ≤ _
  rw [norm_mul, norm_mul, Real.norm_of_nonneg hsq, pow_two]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul (quantum_at4_le c k i) (quantum_at4_le c k j) (norm_nonneg _)
      (mul_nonneg c.quantum.le (norm_nonneg _))) hsq

private theorem charge_sum_integrand (c : Constants) (r : Amp) (u : Index → ℝ) (k : Space3) :
    (∑ i, u i * at4 (quantum c k) i) ^ 2 * sq r k =
      ∑ i, ∑ j, u i * (u j * chargeIntegrand c r i j k) := by
  simp only [pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  unfold chargeIntegrand
  ring

private def chargeMatrix (c : Constants) (r : Amp) : Matrix Index Index ℝ :=
  Matrix.of fun i j => ∫ k, chargeIntegrand c r i j k

private theorem chargeMatrix_quadratic (c : Constants) {r : Amp} (hr : Amplitude r)
    (henergy : SmoothEnergy (toEnergy c r)) (u : Index → ℝ) :
    u ⬝ᵥ (chargeMatrix c r *ᵥ u) =
      ∫ k, (∑ i, u i * at4 (quantum c k) i) ^ 2 * sq r k := by
  have hInt (i j : Index) :
      Integrable (fun k => u i * (u j * chargeIntegrand c r i j k)) volume :=
    ((charge_second_moment c hr henergy i j).const_mul (u j)).const_mul (u i)
  calc
    _ = ∑ i, ∑ j, u i * (u j * ∫ k, chargeIntegrand c r i j k) := by
      simp only [Matrix.mulVec, dotProduct, chargeMatrix, Matrix.of_apply, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      ring
    _ = ∫ k, ∑ i, ∑ j, u i * (u j * chargeIntegrand c r i j k) := by
      simp_rw [← integral_const_mul]
      rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hInt i j))]
      apply Finset.sum_congr rfl
      intro i _
      exact (integral_finsetSum _ (fun j _ => hInt i j)).symm
    _ = _ := integral_congr_ae (ae_of_all _ fun k => (charge_sum_integrand c r u k).symm)

private theorem chargeMatrix_posSemidef (c : Constants) {r : Amp} (hr : Amplitude r)
    (henergy : SmoothEnergy (toEnergy c r)) : (chargeMatrix c r).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun u => ?_
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, chargeMatrix, Matrix.of_apply, chargeIntegrand]
    simp only [mul_comm (at4 (quantum c _) j) (at4 (quantum c _) i)]
  · have hu : star u = u := funext fun i => star_trivial (u i)
    rw [hu, chargeMatrix_quadratic c hr henergy]
    exact integral_nonneg fun k => mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

private theorem dot4_eq_sum (u p : Four) : dot4 u p = ∑ i, at4 u i * at4 p i := by
  simp [dot4, at4, Fin.sum_univ_succ, PiLp.inner_apply, mul_comm]

theorem quad_charge_integrable (c : Constants) {r : Amp} (hr : Amplitude r)
    (henergy : SmoothEnergy (toEnergy c r)) (u : Four) :
    Integrable (fun k => dot4 u (quantum c k) ^ 2 * sq r k) volume := by
  simp_rw [dot4_eq_sum, charge_sum_integrand]
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
    ((charge_second_moment c hr henergy i j).const_mul (at4 u j)).const_mul (at4 u i)

private abbrev ChargeSpace := EuclideanSpace ℝ Index

private def toFour (x : ChargeSpace) : Four :=
  (x 0, WithLp.toLp 2 (fun i : Axis => x i.succ))

private theorem measurable_toFour : Measurable toFour := by
  exact (PiLp.continuous_apply 2 (fun _ : Index => ℝ) 0).measurable.prodMk
    ((MeasurableEquiv.toLp 2 (Axis → ℝ)).measurable.comp (measurable_pi_iff.mpr fun i =>
      (PiLp.continuous_apply 2 (fun _ : Index => ℝ) i.succ).measurable))

private theorem dot4_toFour (u : Four) (x : ChargeSpace) :
    dot4 u (toFour x) = ⟪x, (WithLp.toLp 2 (at4 u) : ChargeSpace)⟫_ℝ := by
  have he (i : Index) : at4 (toFour x) i = x i := Fin.cases rfl (fun _ => rfl) i
  simp only [dot4_eq_sum, he, PiLp.inner_apply, Real.inner_apply, mul_comm]

theorem charge_gaussian (c : Constants) {r : Amp} (hr : Amplitude r)
    (henergy : SmoothEnergy (toEnergy c r)) :
    ∃ ν : Measure Four, IsProbabilityMeasure ν ∧
      ∀ u, characteristic ν u = Real.exp (-quadCharge c r u / 2) := by
  let μ : Measure ChargeSpace := multivariateGaussian 0 (chargeMatrix c r)
  let ν : Measure Four := μ.map toFour
  have hμ : IsProbabilityMeasure μ := inferInstance
  refine ⟨ν, (Measure.isProbabilityMeasure_map_iff measurable_toFour.aemeasurable).mpr hμ, ?_⟩
  intro u
  let v : ChargeSpace := WithLp.toLp 2 (at4 u)
  have hm : Measurable (fun p : Four => cis (dot4 u p)) := by
    unfold cis dot4
    fun_prop
  have hchar : characteristic ν u = charFun μ v := by
    change characteristic (μ.map toFour) u = charFun μ v
    rw [characteristic, integral_map measurable_toFour.aemeasurable hm.aestronglyMeasurable,
      charFun_apply]
    apply integral_congr_ae
    refine ae_of_all _ fun x => ?_
    change cis (dot4 u (toFour x)) = Complex.exp ((⟪x, v⟫_ℝ : ℝ) * Complex.I)
    rw [cis, dot4_toFour, mul_comm]
  have hv : v ⬝ᵥ (chargeMatrix c r *ᵥ v) = quadCharge c r u := by
    change at4 u ⬝ᵥ (chargeMatrix c r *ᵥ at4 u) = _
    rw [chargeMatrix_quadratic c hr henergy, quadCharge]
    simp only [dot4_eq_sum]
  rw [hchar]
  change charFun (multivariateGaussian 0 (chargeMatrix c r)) v = _
  rw [charFun_multivariateGaussian (chargeMatrix_posSemidef c hr henergy), hv]
  rw [Complex.ofReal_exp]
  congr 1
  simp [neg_div]

end QG.Scalar.Fields
