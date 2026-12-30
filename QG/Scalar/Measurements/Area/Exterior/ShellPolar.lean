import QG.Scalar.Measurements.Area.Exterior.ShellContractionIntegral
import QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation

/-! Polar integration of the contracted shell profile. -/

noncomputable section

open MeasureTheory Set QG.ScalarModel QG.ScalarModel.BH QG.ScalarModel.Null QG.Boson QG.Scalar.Barriers
open QG.Scalar.Measurements.Area.LowBlock
open scoped Classical ComplexConjugate Polynomial

namespace QG.Scalar.Measurements.Area.Exterior

open private polarPoint polarPoint_measurePreserving polarPoint_measurableEmbedding
  from QG.Scalar.BlackHoles.Evaporation.Terminal.TerminalAngularTranslation

local instance : IsFiniteMeasure solid := by
  unfold solid
  infer_instance

private def shellRadialFactor (n s : ℕ) (Q : ℝ[X]) (r : ℝ) : ℝ :=
  r^s / r * r^n * Q.eval (r^2) * radialPairDensity r

private theorem shellPhase_self (j : ModeIndex) :
    conj (Complex.I * whiteSlotAxis j) * (Complex.I * whiteSlotAxis j) = 1 := by
  by_cases h : QG.Scalar.Evaporation.TerminalPhysicalReflection.angularParity j = 1 <;>
    simp [whiteSlotAxis, h, ← pow_two, Complex.I_sq]

private theorem integral_reduction_angle (j l : ModeIndex) (s : ℕ) (Q : ℝ[X])
    (r : Ioi (0 : ℝ)) :
    (∫ n : Angle, reduction j l s Q (polarPoint (n, r)) ∂solid) =
      if l = j then (shellRadialFactor (harmonicLiftDegree j) s Q r.val : ℂ) else 0 := by
  let c := conj (Complex.I * whiteSlotAxis j) * (Complex.I * whiteSlotAxis l)
  let b := shellRadialFactor (harmonicLiftDegree j) s Q r.val
  let A (n : Angle) := ∑ i : Component, angularFiber modes j n.val i *
    angularFiber modes l n.val i
  have hA : (∫ n, A n ∂solid) = if j = l then 1 else 0 :=
    QG.Scalar.Evaporation.angularFiber_inner modes j l
  have hPoint (n : Angle) : reduction j l s Q (polarPoint (n, r)) = (c * (b : ℂ)) * (A n : ℂ) := by
    have hn : ‖n.val‖ = 1 := mem_sphere_zero_iff_norm.mp n.property
    have hr : ‖polarPoint (n, r)‖ = r.val := by
      change ‖r.val • n.val‖ = r.val
      rw [norm_smul, hn, mul_one, Real.norm_of_nonneg r.property.le]
    have hdir : r.val⁻¹ • polarPoint (n, r) = n.val := inv_smul_smul₀ r.property.ne' n.val
    rw [reduction, pairDensity_eq_radial, hr, hdir]
    simp only [c, b, A, shellRadialFactor, Complex.ofReal_mul, mul_assoc]
  simp_rw [hPoint]
  rw [integral_const_mul, integral_complex_ofReal, hA]
  by_cases h : l = j
  · subst l
    simp [c, b, shellPhase_self]
  · simp [h, Ne.symm h]

private theorem integral_shellRadialFactor (n s : ℕ) (Q : ℝ[X]) :
    (∫ r : Ioi (0 : ℝ), shellRadialFactor n s Q r.val ∂Measure.volumeIoiPow 2) =
      ∫ x, x^s * Q.eval (x^2) ∂pairRadialMeasure n := by
  have hmeas : Measurable (fun r : Ioi (0 : ℝ) => Real.toNNReal (r.val ^ 2)) :=
    (measurable_subtype_coe.pow_const _).real_toNNReal
  simp only [Measure.volumeIoiPow, ENNReal.ofReal]
  rw [integral_withDensity_eq_integral_smul hmeas, integral_subtype_comap measurableSet_Ioi
    (fun r : ℝ => Real.toNNReal (r ^ 2) • shellRadialFactor n s Q r),
    integral_pairRadialMeasure]
  apply setIntegral_congr_fun measurableSet_Ioi
  intro x hx
  have hx0 : x ≠ 0 := (show 0 < x from hx).ne'
  simp only [NNReal.smul_def, Real.coe_toNNReal _ (sq_nonneg x), smul_eq_mul,
    shellRadialFactor, pow_succ x n]
  field_simp [hx0]

/-- Solid-angle orthonormality reduces the contracted shell integral to the
radial moment of the matching mode. -/
theorem integral_reduction_real (j l : ModeIndex) (s : ℕ) (Q : ℝ[X]) :
    (∫ k, reduction j l s Q k).re =
      if l = j then
        ∫ x, x^s * Q.eval (x^2) ∂pairRadialMeasure (harmonicLiftDegree j)
      else 0 := by
  have hInt := polarPoint_measurePreserving.integrable_comp_of_integrable
    (reduction_integrable j l s Q)
  rw [← polarPoint_measurePreserving.integral_comp polarPoint_measurableEmbedding,
    integral_prod_symm (fun p => reduction j l s Q (polarPoint p)) hInt]
  simp_rw [integral_reduction_angle]
  by_cases h : l = j
  · simp only [ite_eq_left h, integral_complex_ofReal, Complex.ofReal_re]
    exact integral_shellRadialFactor (harmonicLiftDegree j) s Q
  · simp [h]

end QG.Scalar.Measurements.Area.Exterior
