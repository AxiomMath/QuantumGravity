import QG.Scalar.Measurements.Area.Exterior.ShellProfile
import QG.Scalar.Measurements.Area.LowBlock.PairDensity
import QG.Scalar.Measurements.Area.LowBlock.JointPolynomial

/-! Integration in the marked momentum at fixed generator momentum. -/

noncomputable section

open Filter MeasureTheory QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson QG.Boson.Removal
open QG.Boson.TensorTests QG.Scalar.Barriers QG.Scalar.Measurements.Area.LowBlock
open scoped ComplexConjugate Polynomial Topology

namespace QG.Scalar.Measurements.Area.Exterior

set_option maxHeartbeats 1000000

open private shellAngular_continuousAt from QG.Scalar.Measurements.Area.Exterior.ShellProfile

def reduction (j l : ModeIndex) (s : ℕ) (Q : ℝ[X]) (k : Space3) : ℂ :=
  conj (Complex.I * whiteSlotAxis j) * (Complex.I * whiteSlotAxis l) *
    ((‖k‖^s / ‖k‖ * ‖k‖^(harmonicLiftDegree j) * Q.eval (‖k‖^2) * pairDensity k *
      (∑ i : Component, angularFiber modes j (‖k‖⁻¹ • k) i *
        angularFiber modes l (‖k‖⁻¹ • k) i) : ℝ) : ℂ)

private theorem reduction_zero_of_density {j l : ModeIndex} {s : ℕ} {Q : ℝ[X]}
    {k : Space3} (hk : pairDensity k = 0) : reduction j l s Q k = 0 := by
  simp [reduction, hk]

private theorem reduction_continuous (j l : ModeIndex) (s : ℕ) (Q : ℝ[X]) :
    Continuous (reduction j l s Q) := by
  refine continuous_iff_continuousAt.mpr fun k => ?_
  by_cases hk : k = 0
  · have h : ∀ᶠ x in 𝓝 k, ‖x‖ < (1/4 : ℝ) :=
      (continuous_norm.continuousAt.eventually_lt continuousAt_const) (by simp [hk])
    refine (show ContinuousAt (fun _ : Space3 => (0 : ℂ)) k from continuousAt_const).congr ?_
    filter_upwards [h] with x hx
    exact (reduction_zero_of_density (pairDensity_eq_zero_of_not_bandCore
      (fun hb => (not_le_of_gt hx) hb.1))).symm
  have hNorm : ContinuousAt (fun x : Space3 => ‖x‖^s / ‖x‖) k :=
    (continuous_norm.continuousAt.pow s).div continuous_norm.continuousAt (norm_ne_zero_iff.mpr hk)
  have hRow (a : Component) := shellAngular_continuousAt j a hk
  have hOther (a : Component) := shellAngular_continuousAt l a hk
  have hQ : Continuous (fun x : Space3 => Q.eval (‖x‖^2)) :=
    Q.continuous.comp (continuous_norm.pow 2)
  have hSum : ContinuousAt (fun x : Space3 => ∑ i : Component,
      angularFiber modes j (‖x‖⁻¹ • x) i * angularFiber modes l (‖x‖⁻¹ • x) i) k := by
    fun_prop
  have hReal := (((hNorm.mul (continuous_norm.continuousAt.pow (harmonicLiftDegree j))).mul
    hQ.continuousAt).mul pairDensity_continuous.continuousAt).mul hSum
  exact continuousAt_const.mul (Complex.continuous_ofReal.continuousAt.comp hReal)

theorem reduction_integrable (j l : ModeIndex) (s : ℕ) (Q : ℝ[X]) :
    Integrable (reduction j l s Q) := by
  apply (reduction_continuous j l s Q).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) 2)
  intro k hk
  have h : bandCore 1 k := by
    by_contra hn
    exact (Function.mem_support.mp hk)
      (reduction_zero_of_density (pairDensity_eq_zero_of_not_bandCore hn))
  simpa [Metric.mem_closedBall, dist_zero_right] using h.2

private theorem integrable_pairWeight_mul (k : Space3) {f : Space3 → ℝ} (hf : Continuous f) :
    Integrable (fun x => pairWeight k x * f x) := by
  have hmap : Continuous (fun x : Space3 => (k,x)) := Continuous.prodMk_right (Y := Space3) k
  have hW := pairWeight_continuous.comp hmap
  change Continuous (fun x : Space3 => pairWeight k x) at hW
  apply (hW.mul hf).integrable_of_hasCompactSupport
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Space3) 2)
  intro x hx
  have h : pairWeight k x ≠ 0 := fun h => (Function.mem_support.mp hx) (by simp [h])
  simpa [Metric.mem_closedBall, dist_zero_right] using (bandCore_of_pairWeight_ne_zero h).2.2

private theorem tensorQuadratic_continuous (j : ModeIndex) (k : Space3) :
    Continuous (tensorQuadratic j k) := by
  have hcoord (i : Axis) : Continuous (fun x : Space3 => x i) := PiLp.continuous_apply 2 _ i
  unfold tensorQuadratic
  fun_prop

private theorem tensorQuadratic_zero {j : ModeIndex} (hj : j.type = .scalar) (k x : Space3) :
    tensorQuadratic j k x = 0 := by simp [tensorQuadratic, angularFiber, hj, tt]

private theorem integrate_shellTensor {k : Space3} (hk : k ≠ 0) (j l : ModeIndex) :
    (∫ x, pairWeight k x * (4 * ‖k‖^4 * (tensorQuadratic j k x * tensorQuadratic l k x))) =
      pairDensity k * (∑ i : Axis, ∑ a : Axis,
        angularFiber modes j (‖k‖⁻¹ • k) (tt i a) * angularFiber modes l (‖k‖⁻¹ • k) (tt i a)) := by
  by_cases hj : j.type = .scalar
  · simp [tensorQuadratic_zero hj, angularFiber, hj, tt]
  by_cases hl : l.type = .scalar
  · simp [tensorQuadratic_zero hl, angularFiber, hl, tt]
  obtain ⟨J,hJ,hTurn⟩ := exists_tensorQuadratic_quarterTurn hk
  have hW (x : Space3) : pairWeight k (J x) = pairWeight k x := by
    calc
      _ = pairWeight (J k) (J x) := by rw [hJ]
      _ = _ := pairWeight_isometry J k x
  rw [pairDensity_eq_integral]
  exact (hTurn j l hj hl).2 (pairWeight k) hW
    (integrable_pairWeight_mul k ((tensorQuadratic_continuous j k).mul (tensorQuadratic_continuous l k)))

private def shellTensorTerm (j l : ModeIndex) (k x : Space3) : ℝ :=
  4 * ‖k‖^4 * (tensorQuadratic j k x * tensorQuadratic l k x)

private def shellScalarTerm (j l : ModeIndex) (k x : Space3) : ℝ :=
  (planeGram k x)^2 *
    (angularFiber modes j (‖k‖⁻¹ • k) sc * angularFiber modes l (‖k‖⁻¹ • k) sc)

private theorem integrate_shellKernel {k : Space3} (hk : k ≠ 0) (j l : ModeIndex) :
    (∫ x, pairWeight k x * (shellTensorTerm j l k x + shellScalarTerm j l k x)) =
      pairDensity k * (∑ i : Component,
        angularFiber modes j (‖k‖⁻¹ • k) i * angularFiber modes l (‖k‖⁻¹ • k) i) := by
  have hTk : Continuous (shellTensorTerm j l k) := continuous_const.mul
    ((tensorQuadratic_continuous j k).mul (tensorQuadratic_continuous l k))
  have hmap : Continuous (fun x : Space3 => (k,x)) := Continuous.prodMk_right (Y := Space3) k
  have hG := planeGram_continuous.comp hmap
  change Continuous (fun x : Space3 => planeGram k x) at hG
  have hSk : Continuous (shellScalarTerm j l k) := (hG.pow 2).mul continuous_const
  simp_rw [mul_add]
  rw [integral_add (integrable_pairWeight_mul k hTk) (integrable_pairWeight_mul k hSk)]
  rw [show (∫ x, pairWeight k x * shellTensorTerm j l k x) = _ from integrate_shellTensor hk j l]
  simp only [shellScalarTerm, ← mul_assoc,
    integral_mul_const, ← pairDensity_eq_integral, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fintype.sum_unique]
  change _ = pairDensity k * ((∑ i : Axis, ∑ a : Axis, _) + _)
  simp [mul_add, mul_assoc, tt, sc]

end QG.Scalar.Measurements.Area.Exterior
