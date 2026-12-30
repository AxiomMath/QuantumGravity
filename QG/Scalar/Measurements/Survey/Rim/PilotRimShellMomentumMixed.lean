import QG.Scalar.Measurements.Survey.Rim.PilotRimShellMomentum
import QG.Scalar.Geometry.Dirichlet.PerturbJet

/-! Exact mixed momentum density on the affine auxiliary ray at a conformal seed. -/

noncomputable section

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Geometry.Hamiltonian
open Matrix Filter
open scoped Topology

open private momentum_cross momentumRates from QG.Scalar.Geometry.Dirichlet.TensorMomentum

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 2000000

private def symmetricShiftRate (D : DensityRates) : Mat3 :=
  Matrix.of fun i j => D.shiftGrad i j + D.shiftGrad j i

private theorem momentum_cross_conformal (c : Constants) (H : DensityValues) (D : DensityRates)
    (M : Mat3) (hTrace : M.trace = 0) {m : ℝ} (hm : 0 < m)
    (hH : H.metric = m • (1 : Mat3)) {u : Axis → ℝ}
    (hD : ∀ k i j, D.metricGrad k i j = u k * kr i j) :
    densityRatePair c H D (momentumRates M) + densityRatePair c H (momentumRates M) D =
      (1 + H.lapseCorrection) * (2*c.gamma*Real.sqrt m) * dot3 D.momentum M +
        m * dot3 (symmetricShiftRate D) M := by
  have hSymm : H.metric.IsSymm := by
    rw [hH]
    ext i j
    simp only [Matrix.transpose_apply, Matrix.smul_apply, Matrix.one_apply, eq_comm]
  have hOne : dot3 (1 : Mat3) M = 0 := by
    rw [dot3_comm,trace_pair,hTrace]
  have h₁ : dot3 H.metric M = 0 := by rw [hH,dot3_scale,hOne,mul_zero]
  have hVol : Real.sqrt H.metric.det = m * Real.sqrt m := by
    rw [hH,Matrix.det_smul,Matrix.det_one,mul_one,Fintype.card_fin,
      show m ^ 3 = m ^ 2 * m by ring,Real.sqrt_mul (sq_nonneg m),Real.sqrt_sq hm.le]
  have hMul : H.metric * D.momentum * H.metric = m^2 • D.momentum := by
    rw [hH]
    simp [smul_smul,pow_two]
  have hLie : metricLieOfRates H D = (∑ k, H.shift k * u k) • (1 : Mat3) +
      m • symmetricShiftRate D := by
    ext i j
    rw [metricLieOfRates,hH]
    simp [hD, Matrix.one_apply, kr, symmetricShiftRate, Finset.sum_add_distrib,
      mul_ite, ite_mul, mul_add, mul_comm, add_assoc]
  rw [momentum_cross c H D M hSymm]
  simp only [dot3_add_left,dot3_scale,speed,dot3_sub_left,h₁,mul_zero,sub_zero,hMul,hLie,
    hOne,zero_add,hVol]
  have hSq : (Real.sqrt m)^2 = m := Real.sq_sqrt hm.le
  field_simp [hm.ne', (Real.sqrt_pos.2 hm).ne']
  ring_nf
  rw [hSq]
  ring

/-- Differentiating the momentum coefficient on the
auxiliary line leaves exactly the weighted longitudinal and shift-gradient
contractions. This calculation is pointwise in the spatial variable. -/
theorem rimShell_momentumMixedDensity (c : Constants) (H : DensityValues) (D : DensityRates)
    (q : TT) (x : Space3) (a : Aux) {ψ : ℝ} (hψ : 0 < ψ)
    (hH : H.metric = ψ^4 • (1 : Mat3)) (hP : D.momentum = 0) (hY : D.shiftGrad = 0)
    {u : Axis → ℝ} (hD : ∀ k i j, D.metricGrad k i j = u k * kr i j) :
    let M := c.kappa⁻¹ • tensorAt q x
    let E := densityRatesDirection a x
    let L := fun t : ℝ =>
      densityRatePair c (H.shiftBy (densityValuesDirection a x) t) (D.shiftBy E t) (momentumRates M) +
        densityRatePair c (H.shiftBy (densityValuesDirection a x) t) (momentumRates M) (D.shiftBy E t)
    HasDerivAt L ((1+H.lapseCorrection) * (2*c.gamma*ψ^2) * dot3 E.momentum M +
      ψ^4 * dot3 (symmetricShiftRate E) M) 0 := by
  intro M E L
  let μ := fun t : ℝ => ψ^4 + t * a.1.1 x
  have hμ : Continuous μ := by fun_prop
  have hμ₀ : 0 < μ 0 := by simpa [μ] using pow_pos hψ 4
  have hpos : ∀ᶠ t : ℝ in 𝓝 0, 0 < μ t := hμ.continuousAt.eventually (lt_mem_nhds hμ₀)
  have hTrace : M.trace = 0 := by simp [M,tensorAt_trace]
  have hMetric (t : ℝ) : (H.shiftBy (densityValuesDirection a x) t).metric = μ t • (1 : Mat3) := by
    ext i j
    simp only [DensityValues.shiftBy,hH,densityValuesDirection,Matrix.add_apply,Matrix.smul_apply,
      Matrix.of_apply,smul_eq_mul,Matrix.one_apply,kr,μ]
    split <;> ring
  have hGrad (t : ℝ) (k i j : Axis) :
      (D.shiftBy E t).metricGrad k i j =
        (u k + t * partialD a.1.1 k x) * kr i j := by
    simp only [DensityRates.shiftBy,E,densityRatesDirection,hD]
    ring
  have hMom (t : ℝ) : (D.shiftBy E t).momentum = t • E.momentum := by
    simp only [DensityRates.shiftBy,hP,zero_add]
  have hShift (t : ℝ) : symmetricShiftRate (D.shiftBy E t) = t • symmetricShiftRate E := by
    ext i j
    simp only [symmetricShiftRate,Matrix.of_apply,DensityRates.shiftBy,hY,Pi.zero_apply,zero_add,
      Matrix.smul_apply,smul_eq_mul]
    ring
  let C := fun t : ℝ => (1+(H.shiftBy (densityValuesDirection a x) t).lapseCorrection) *
    (2*c.gamma*Real.sqrt (μ t)) * dot3 E.momentum M +
      μ t * dot3 (symmetricShiftRate E) M
  have he : L =ᶠ[𝓝 0] fun t => t * C t := by
    filter_upwards [hpos] with t ht
    change densityRatePair c (H.shiftBy (densityValuesDirection a x) t) (D.shiftBy E t) (momentumRates M) +
      densityRatePair c (H.shiftBy (densityValuesDirection a x) t) (momentumRates M) (D.shiftBy E t) = _
    rw [momentum_cross_conformal c _ _ M hTrace ht (hMetric t) (hGrad t),hMom,hShift,dot3_scale,dot3_scale]
    dsimp only [C]
    ring
  have hC : DifferentiableAt ℝ C 0 := by
    have hs : DifferentiableAt ℝ (fun t => Real.sqrt (μ t)) 0 :=
      (show DifferentiableAt ℝ μ 0 by fun_prop).sqrt hμ₀.ne'
    have hL : DifferentiableAt ℝ (fun t => 1+(H.shiftBy (densityValuesDirection a x) t).lapseCorrection) 0 := by
      simp only [DensityValues.shiftBy]
      fun_prop
    exact ((hL.mul ((differentiableAt_const _).mul hs)).mul (differentiableAt_const _)).add
      ((show DifferentiableAt ℝ μ 0 by fun_prop).mul (differentiableAt_const _))
  have hder := ((hasDerivAt_id' (0 : ℝ)).mul hC.hasDerivAt).congr_of_eventuallyEq he
  simpa only [C,μ,DensityValues.shiftBy,zero_mul,add_zero,one_mul,Real.sqrt_sq_eq_abs,
    show ψ^4 = (ψ^2)^2 by ring,abs_of_nonneg (sq_nonneg ψ)] using hder


end QG.Scalar.Geometry.Dirichlet
