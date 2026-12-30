import QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureFlowJacobian

/-! Exact group and generator on smooth spatial wave representatives. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology Interval

namespace QG.Scalar.Records

open ScalarModel ScalarModel.BH ScalarModel.BH.Driven
variable {d : Mesh} {R : ℝ}

open private slitVelocity slitVelocity_regular from QG.Scalar.BlackHoles.Records.OpticalTransport.ApertureFlowGeometry

theorem aperturePullback_zero (a : Aperture d R) (f : Wave) : aperturePullback a 0 f = f := by
  have he : a.G 0 = id := funext fun z => (a.flow z).1
  funext z
  have hd : deriv (id : ℝ → ℝ) z = 1 := (hasDerivAt_id z).deriv
  simp only [aperturePullback, he, hd, Real.sqrt_one, Complex.ofReal_one, id_eq, one_mul]

theorem aperturePullback_add (a : Aperture d R) (hR : 0 < R) (b c : ℝ) (f : Wave) :
    aperturePullback a (b + c) f = aperturePullback a c (aperturePullback a b f) := by
  have hG (s z : ℝ) : HasDerivAt (a.G s) (deriv (a.G s) z) z :=
    (aperture_flow_hasDerivAt_space a hR s z).differentiableAt.hasDerivAt
  funext z
  have h := (hG b (a.G c z)).comp z (hG c z)
  have he : deriv (a.G (b + c)) z = deriv (a.G b) (a.G c z) * deriv (a.G c) z := by
    exact ((h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x =>
      aperture_flow_add a hR b c x)).deriv)
  simp only [aperturePullback, he, aperture_flow_add a hR b c z,
    Real.sqrt_mul (aperture_flow_jacobian_pos a hR b _).le, Complex.ofReal_mul]
  ring

private theorem aperture_jacobianHalf_hasDerivAt (a : Aperture d R) (hR : 0 < R) (b z : ℝ) :
    HasDerivAt (fun s => Real.sqrt (deriv (a.G s) z))
      (Real.sqrt (deriv (a.G b) z) * (deriv (slitVelocity a) (a.G b z) / 2)) b := by
  let V := fun s => deriv (slitVelocity a) (a.G s z)
  have hG : Continuous (fun s => a.G s z) :=
    (aperture_flow_continuous_joint a hR).comp (continuous_id.prodMk continuous_const)
  have hV : Continuous V :=
    ((slitVelocity_regular a hR).2.continuous_deriv le_rfl).comp hG
  have hA : HasDerivAt (fun s => ∫ t in 0..s, V t) (V b) b :=
    intervalIntegral.integral_hasDerivAt_right (hV.intervalIntegrable _ _)
      hV.stronglyMeasurable.stronglyMeasurableAtFilter hV.continuousAt
  have hJ (s : ℝ) : Real.sqrt (deriv (a.G s) z) = Real.exp ((∫ t in 0..s, V t) / 2) := by
    rw [(aperture_flow_hasDerivAt_space a hR s z).deriv, Real.exp_half]
  simpa only [hJ, V] using (hA.div_const 2).exp

/-- The literal transport generator on smooth full-line wave functions. -/
def apertureTransportVector (a : Aperture d R) (f : Wave) (z : ℝ) : ℂ :=
  (slitVelocity a z : ℂ) * deriv f z + (deriv (slitVelocity a) z / 2 : ℝ) * f z

/-- Differentiation in signed optical time, with both the moving
argument and the Jacobian half-density on the original wave. -/
theorem aperturePullback_hasDerivAt (a : Aperture d R) (hR : 0 < R)
    {f : Wave} (hf : Differentiable ℝ f) (b z : ℝ) :
    HasDerivAt (fun s => aperturePullback a s f z)
      (aperturePullback a b (apertureTransportVector a f) z) b := by
  have hJ := (aperture_jacobianHalf_hasDerivAt a hR b z).ofReal_comp
  have hG : HasDerivAt (fun s => a.G s z) (slitVelocity a (a.G b z)) b := (a.flow z).2 b
  have hF := (hf (a.G b z)).hasDerivAt.scomp b hG
  convert hJ.mul hF using 1
  · rfl
  · dsimp only [aperturePullback, apertureTransportVector, Function.comp_apply]
    rw [Complex.real_smul, Complex.ofReal_mul]
    ring

end QG.Scalar.Records
