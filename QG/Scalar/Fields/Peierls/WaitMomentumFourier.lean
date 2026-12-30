import QG.Scalar.Fields.Peierls.WaitAngularFourier
import QG.Scalar.Fields.Peierls.WaitMomentumFlux
import QG.Scalar.Fields.Peierls.WaitMomentumFourierBound
import QG.Scalar.Geometry.Dirichlet.ScalarApprox

/-! Fourier identification of the spatial momentum-flux decomposition. -/

noncomputable section

open Filter MeasureTheory
open scoped ContDiff ENNReal Topology FourierTransform SchwartzMap LineDeriv InnerProductSpace

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Boson.Labels QG.Scalar.Geometry.Dirichlet
open QG.Scalar.Geometry (SpatialLpJets PhysicalL2 FourierLp)
open private angularScaleLp angularScaleLp_ae angularRep angularRep_qmp angularFactor angularUnit
  spectralMultiplier spectralMultiplier_ae from QG.Scalar.Geometry.Dirichlet.Plancherel
open private transformSchwartz_formula frequencyScale fourierFactor complexify
  from QG.Boson.Labels.Fourier

private theorem complexify_toLp (f : Test) :
    Complex.ofRealCLM.compLpL 2 volume (f.toLp 2 volume) = (complexify f).toLp 2 volume := by
  apply Lp.ext
  filter_upwards [Complex.ofRealCLM.coeFn_compLpL (f.toLp 2 volume),
    f.coeFn_toLp 2 volume,(complexify f).coeFn_toLp 2 volume] with k h₁ h₂ h₃
  rw [h₁,h₂,h₃]
  rfl

private theorem angularFourierL2_schwartz (f : Test) :
    ⇑(angularFourierL2 (f.toLp 2 volume)) =ᵐ[volume] transformSchwartz f := by
  change ⇑(angularScaleLp (𝓕 (Complex.ofRealCLM.compLpL 2 volume (f.toLp 2 volume)))) =ᵐ[volume] _
  rw [complexify_toLp, SchwartzMap.toLp_fourier_eq]
  apply (angularScaleLp_ae _).trans
  filter_upwards [angularRep_qmp.ae ((𝓕 (complexify f)).coeFn_toLp 2 volume)] with k hk
  rw [transformSchwartz_formula]
  unfold angularRep
  change angularFactor • ((𝓕 (complexify f)).toLp 2 volume) (angularUnit⁻¹ • k) = _
  rw [hk]
  rfl

private def derivativeScale (k : Space3) : ℂ := ((1 + ‖k‖ : ℝ)⁻¹ : ℝ)

private def derivativeMultiplier (i : Axis) (k : Space3) : ℂ :=
  derivativeScale k * (Complex.I * (k i : ℂ))

private theorem derivativeScale_bound (k : Space3) : ‖derivativeScale k‖ ≤ 1 := by
  simp only [derivativeScale, Complex.norm_real, Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ‖k‖)⁻¹)]
  exact inv_le_one_of_one_le₀ (le_add_of_nonneg_right (norm_nonneg k))

private theorem derivativeMultiplier_bound (i : Axis) (k : Space3) : ‖derivativeMultiplier i k‖ ≤ 1 := by
  simp only [derivativeMultiplier, derivativeScale, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ (1 + ‖k‖)⁻¹)]
  rw [← div_eq_inv_mul, div_le_one (by positivity)]
  exact (PiLp.norm_apply_le k i).trans (le_add_of_nonneg_left zero_le_one)

private def scaleCLM : FourierLp →L[ℝ] FourierLp :=
  spectralMultiplier (w := derivativeScale) (by unfold derivativeScale; fun_prop) derivativeScale_bound

private def derivativeCLM (i : Axis) : FourierLp →L[ℝ] FourierLp :=
  spectralMultiplier (w := derivativeMultiplier i) (by unfold derivativeMultiplier derivativeScale; fun_prop)
    (derivativeMultiplier_bound i)

private theorem scaleCLM_derivative_test (f : Test) (i : Axis) :
    scaleCLM (angularFourierL2 ((testD i f).toLp 2 volume)) =
      derivativeCLM i (angularFourierL2 (f.toLp 2 volume)) := by
  apply Lp.ext
  filter_upwards [spectralMultiplier_ae (w := derivativeScale) (by unfold derivativeScale; fun_prop)
    derivativeScale_bound (angularFourierL2 ((testD i f).toLp 2 volume)),
    spectralMultiplier_ae (w := derivativeMultiplier i) (by unfold derivativeMultiplier derivativeScale; fun_prop)
      (derivativeMultiplier_bound i) (angularFourierL2 (f.toLp 2 volume)),
    angularFourierL2_schwartz f,angularFourierL2_schwartz (testD i f)] with k hScale hDer hf hd
  rw [show scaleCLM (angularFourierL2 ((testD i f).toLp 2 volume)) k = _ from hScale,
      show derivativeCLM i (angularFourierL2 (f.toLp 2 volume)) k = _ from hDer, hf, hd]
  have he : testD i f = ∂_{axis i} f := rfl
  rw [he, transformSchwartz_lineDeriv]
  simp only [derivativeMultiplier,mul_assoc]

/-- Directional differentiation of a smooth field with (L^2) first jets
is multiplication by (ik_i) in the same angular coordinates. -/
theorem angularFourierL2_partialD {f : Function3} (H : SpatialLpJets 2 1 f) (i : Axis) :
    ⇑(angularFourierL2 ((H.diff i).value.toLp (partialD f i))) =ᵐ[volume]
      fun k => Complex.I * (k i : ℂ) * angularFourierL2 (H.value.toLp f) k := by
  obtain ⟨g,hg,_⟩ := exists_l2_cutoff 1 f H.smooth H.mem
  have h₀ : Tendsto (fun n => (g n).toLp 2 volume) atTop (𝓝 (H.value.toLp f)) :=
    tendsto_cutoffDerivative (a := []) H.value (hg [] (by simp))
  have hi : Tendsto (fun n => (testD i (g n)).toLp 2 volume) atTop
      (𝓝 ((H.diff i).value.toLp (partialD f i))) :=
    tendsto_cutoffDerivative (a := [i]) (H.diff i).value (hg [i] (by simp))
  have h₁ := (scaleCLM.continuous.tendsto _).comp ((angularFourierL2.continuous.tendsto _).comp hi)
  have h₂ := ((derivativeCLM i).continuous.tendsto _).comp ((angularFourierL2.continuous.tendsto _).comp h₀)
  have eq : scaleCLM (angularFourierL2 ((H.diff i).value.toLp (partialD f i))) =
      derivativeCLM i (angularFourierL2 (H.value.toLp f)) :=
    tendsto_nhds_unique h₁ (h₂.congr fun n => (scaleCLM_derivative_test (g n) i).symm)
  filter_upwards [spectralMultiplier_ae (w := derivativeScale) (by unfold derivativeScale; fun_prop)
    derivativeScale_bound (angularFourierL2 ((H.diff i).value.toLp (partialD f i))),
    spectralMultiplier_ae (w := derivativeMultiplier i) (by unfold derivativeMultiplier derivativeScale; fun_prop)
      (derivativeMultiplier_bound i) (angularFourierL2 (H.value.toLp f))] with k hScale hDer
  have hEq := congrArg (fun f : FourierLp => f k) eq
  change _ = derivativeCLM i _ k at hEq
  rw [show scaleCLM (angularFourierL2 ((H.diff i).value.toLp (partialD f i))) k = _ from hScale,
      show derivativeCLM i (angularFourierL2 (H.value.toLp f)) k = _ from hDer,
      derivativeMultiplier,mul_assoc] at hEq
  apply mul_left_cancel₀ (a := derivativeScale k) _ hEq
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))

end QG.Scalar.Fields
