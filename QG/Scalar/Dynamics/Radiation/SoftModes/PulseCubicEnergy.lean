import QG.Scalar.Dynamics.Radiation.SoftModes.PulseCurvatureJet
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealFourierLegJet
import QG.Scalar.Dynamics.Radiation.PulseExpansion.ClosingListIdealFourierLegMixed
import QG.Geometry.Hamiltonian.Vertices

/-! Exact signed-plane representation of the classical cubic including
the spatial divergences and both mixed coordinates. -/

noncomputable section
open Filter MeasureTheory
open scoped Topology Matrix.Norms.Elementwise

namespace QG.Scalar.Dynamics.Radiation

open ScalarModel Boson QG.Geometry
open private cubicJet_line_derivative from QG.Boson.Symbol.CubicJet

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option synthInstance.maxSize 4096

private theorem pulse_energy_trace (z : Label) (x : Space3) :
    let J := pulseRealJet z x
    (J.1 * J.2.2.2 * J.2.2.2).trace =
      ((tensorAt z.1.1 x * tensorAt z.2.1 x * tensorAt z.2.1 x).trace : ℂ) := by
  simp only [pulseRealJet,Matrix.trace,Matrix.diag,Matrix.mul_apply,
    Matrix.map_apply,Complex.ofReal_sum,Complex.ofReal_mul]

private theorem pulse_jet_diagonal (z : Label) (x : Space3) :
    symmetrizedTrilinear cubicJetDifferential (fun _ => pulseRealJet z x) / 36 =
      (((tensorAt z.1.1 x * tensorAt z.2.1 x * tensorAt z.2.1 x).trace -
        2 * curvCoeff 3 z.1.1 x : ℝ) : ℂ) := by
  let J := pulseRealJet z x
  let M := (tensorAt z.1.1 x * tensorAt z.2.1 x * tensorAt z.2.1 x).trace
  let R (t : ℝ) := curvatureVolume (pureMetric z.1.1 t) x
  let P (t : ℝ) := t^3 * M - 2 * R t
  have hline : (fun t : ℝ => cubicJetFun ((t : ℂ) • J)) =ᶠ[𝓝 0]
      fun t : ℝ => (P t : ℂ) := by
    have ht : (J.1 * J.2.2.2 * J.2.2.2).trace = (M : ℂ) := pulse_energy_trace z x
    filter_upwards [pulse_curvature_germ z.1.1 x] with t hr
    change (R t : ℂ) = curvatureJet (1 + (t : ℂ) • J.1)
      ((t : ℂ) • J.2.1) ((t : ℂ) • J.2.2.1) at hr
    simp only [cubicJetFun, Prod.smul_fst, Prod.smul_snd, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.trace_smul,smul_eq_mul,P,Complex.ofReal_sub,Complex.ofReal_mul,
      Complex.ofReal_pow,Complex.ofReal_ofNat,ht,hr]
    ring
  have hR : AnalyticAt ℝ R 0 := pure_curvature_analytic _ _
  have hPow : AnalyticAt ℝ (fun t : ℝ => t^3 * M) 0 :=
    (analyticAt_id.pow 3).mul analyticAt_const
  have hP : AnalyticAt ℝ P 0 := hPow.sub (analyticAt_const.mul hR)
  have hd : iteratedDeriv 3 (fun t : ℝ => (P t : ℂ)) 0 = Complex.ofReal (iteratedDeriv 3 P 0) := by
    have h := Complex.ofRealCLM.iteratedFDeriv_comp_left (show ContDiffAt ℝ 3 P 0 from
      hP.contDiffAt) le_rfl
    exact congrArg (fun m : ℝ [×3]→L[ℝ] ℂ => m (fun _ => 1)) h
  have hCoeff : iteratedDeriv 3 P 0 / 6 = M - 2 * curvCoeff 3 z.1.1 x := by
    have hr : rayCoeff 3 (fun t : ℝ => t^3 * M) = M := by
      simp only [mul_comm _ M,rayCoeff, iteratedDeriv_const_mul_field,iteratedDeriv_fun_pow_zero]
      norm_num
    have h : rayCoeff 3 P = M - 2 * curvCoeff 3 z.1.1 x := by
      rw [show P = (fun t : ℝ => t^3 * M - 2 * R t) from rfl,rayCoeff_sub 3 hPow
        (show AnalyticAt ℝ (fun t => 2 * R t) 0 from analyticAt_const.mul hR),hr,rayCoeff_scale]
      rfl
    norm_num [rayCoeff] at h
    exact h
  have hD := cubicJet_line_derivative J
  rw [hline.iteratedDeriv_eq 3,hd] at hD
  change symmetrizedTrilinear cubicJetDifferential (fun _ => J) / 36 =
    ((M - 2 * curvCoeff 3 z.1.1 x : ℝ) : ℂ)
  rw [← hCoeff,Complex.ofReal_div]
  erw [symmetrizedTrilinear_apply cubicJetDifferential (fun _ => J)]
  simp only [Function.comp_def,Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
    nsmul_eq_mul]
  rw [hD]
  norm_num
  ring_nf
  rfl

/-- Tensor contribution plus the tensor-first mixed row at a momentum triple. -/
def pulsePhysicalCubic (c : Constants) (z : Label) (k : Shell 3) : ℂ :=
  ((c.kappa * (2*Real.pi)^(-3/2:ℝ) : ℝ) : ℂ) *
    (symmetrizedTrilinear cubicJetDifferential (fun j => pulseFourierJet z (k j)) / 36 +
      pulseFourierMixed z k / 2)

theorem pulse_cubicEnergy_fourier (c : Constants) (z : Label) :
    Integrable (fun p => pulsePhysicalCubic c z (planeTriple p)) ∧
      (cubicEnergy c z : ℂ) = ∫ p, pulsePhysicalCubic c z (planeTriple p) := by
  let D := symmetrizedTrilinear cubicJetDifferential
  let G (x : Space3) := gradPair (tensorAt z.1.1 x) (fun i => partialD z.1.2 i x)
  obtain ⟨hX,hY,hD⟩ := pulseFourierJet_integral z
  obtain ⟨hG,hM,hGM⟩ := pulseFourierMixed_integral z
  have he (x : Space3) : (cubicDensity c (curvCoeff 3) z x : ℂ) =
      (c.kappa : ℂ) * (D (fun _ => pulseRealJet z x) / 36 - (G x : ℂ) / 2) := by
    change ((c.kappa * ((tensorAt z.1.1 x * tensorAt z.2.1 x * tensorAt z.2.1 x).trace -
      G x / 2 - 2 * curvCoeff 3 z.1.1 x) : ℝ) : ℂ) = _
    rw [show D = symmetrizedTrilinear cubicJetDifferential from rfl,pulse_jet_diagonal]
    push_cast
    ring
  refine ⟨((hY.div_const 36).add (hM.div_const 2)).const_mul _,?_⟩
  rw [cubicEnergy,← integral_complex_ofReal]
  simp_rw [he,pulsePhysicalCubic]
  dsimp only [D,G]
  have hG' : Integrable (fun x => (G x : ℂ)) := hG.ofReal
  erw [integral_const_mul,integral_sub (hX.div_const 36) (hG'.div_const 2),
    integral_div,integral_div,integral_complex_ofReal,
    integral_const_mul,integral_add (hY.div_const 36) (hM.div_const 2),integral_div,integral_div]
  erw [hD,hGM,Complex.ofReal_mul]
  ring

end QG.Scalar.Dynamics.Radiation
