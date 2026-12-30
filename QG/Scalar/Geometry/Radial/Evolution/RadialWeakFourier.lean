import QG.Scalar.Geometry.Radial.Evolution.RadialLinearProfileWords
import QG.Scalar.Fields.Peierls.WaitAngularFourierInverse
import Mathlib.Analysis.Distribution.FourierMultiplier

/-! Weak Cartesian differentiation in the same angular Lebesgue Fourier space. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate FourierTransform InnerProductSpace LineDeriv SchwartzMap

namespace QG.Scalar.Geometry.Dirichlet

open QG.ScalarModel QG.Geometry QG.Scalar.Fields QG.Boson.Labels

open private angularScaleLp angularScaleLp_ae angularRep angularRep_qmp angularFactor angularUnit
  angularUnit_pos realInverseAngular from QG.Scalar.Geometry.Dirichlet.Plancherel
open private real_inverse_pair from QG.Scalar.Geometry.Radial.Regularity.RadialPhysicalTTProjection
open private mateLp mateLp_ae from QG.Scalar.Geometry.Dirichlet.Fourier
open private angularFourierL2_schwartz from QG.Scalar.Fields.Peierls.WaitMomentumFourier
open private transform_conj_neg from QG.Boson.Labels.Fourier

set_option maxHeartbeats 1500000
set_option synthInstance.maxSize 4096

private theorem radial_weak_real_integral (f : PhysicalL2) (q : Test) :
    ⟪scalarL2 q,f⟫_ℝ = ∫ x, q x * f x := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [q.coeFn_toLp 2 volume] with x hx
  change ⟪q.toLp 2 volume x,f x⟫_ℝ = _
  rw [hx,Real.inner_apply,mul_comm]

private theorem radial_weak_postcomp_lineDeriv
    (A : ℂ →L[ℝ] ℝ) (q : 𝓢(Space3,ℂ)) (i : Axis) (x : Space3) :
    (testD i (q.postcompCLM A)) x = A ((∂_{axis i} q) x) := by
  change (∂_{axis i} (q.postcompCLM A)) x = _
  simp only [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  have he : ⇑(q.postcompCLM A) = A ∘ ⇑q := rfl
  rw [he, fderiv_comp x A.differentiableAt (q.differentiableAt),ContinuousLinearMap.fderiv,
    ContinuousLinearMap.comp_apply]

private theorem radial_weak_deriv_distribution (i : Axis) {u v : PhysicalL2}
    (h : ∀ q : Test, ⟪scalarL2 q,v⟫_ℝ = -⟪scalarL2 (testD i q),u⟫_ℝ) :
    let U := Complex.ofRealCLM.compLpL 2 volume u
    let V := Complex.ofRealCLM.compLpL 2 volume v
    (V : 𝓢'(Space3,ℂ)) = ∂_{axis i} (U : 𝓢'(Space3,ℂ)) := by
  intro U V
  ext q
  rw [TemperedDistribution.lineDerivOp_apply_apply,Lp.toTemperedDistribution_apply,
    Lp.toTemperedDistribution_apply]
  simp only [neg_apply, smul_eq_mul, neg_mul, integral_neg]
  have hVInt : Integrable (fun x => q x * V x) volume :=
    (q.memLp 2 volume).integrable_mul (Lp.memLp V)
  have hUInt : Integrable (fun x => (∂_{axis i} q) x * U x) volume :=
    ((∂_{axis i} q).memLp 2 volume).integrable_mul (Lp.memLp U)
  apply Complex.ext
  · rw [Complex.neg_re]
    change RCLike.re (∫ x, q x * V x) = -RCLike.re (∫ x, (∂_{axis i} q) x * U x)
    rw [← integral_re hVInt, ← integral_re hUInt]
    simp only [RCLike.re_eq_complex_re]
    have hL : (∫ x, (q x * V x).re) = ∫ x, (q.postcompCLM Complex.reCLM) x * v x := by
      apply integral_congr_ae
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL v] with x hx
      rw [show V x = (v x : ℂ) from hx]
      simp only [SchwartzMap.postcompCLM_apply,Complex.reCLM_apply,Complex.mul_re,
        Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    have hR : (∫ x, (((∂_{axis i} q) x) * U x).re) =
        ∫ x, (testD i (q.postcompCLM Complex.reCLM)) x * u x := by
      apply integral_congr_ae
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL u] with x hx
      rw [show U x = (u x : ℂ) from hx,radial_weak_postcomp_lineDeriv]
      simp only [Complex.reCLM_apply,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero]
    rw [hL,hR,← radial_weak_real_integral,← radial_weak_real_integral]
    exact h _
  · rw [Complex.neg_im]
    change RCLike.im (∫ x, q x * V x) = -RCLike.im (∫ x, (∂_{axis i} q) x * U x)
    rw [← integral_im hVInt, ← integral_im hUInt]
    simp only [RCLike.im_eq_complex_im]
    have hL : (∫ x, (q x * V x).im) = ∫ x, (q.postcompCLM Complex.imCLM) x * v x := by
      apply integral_congr_ae
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL v] with x hx
      rw [show V x = (v x : ℂ) from hx]
      simp only [SchwartzMap.postcompCLM_apply,Complex.imCLM_apply,Complex.mul_im,
        Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
    have hR : (∫ x, (((∂_{axis i} q) x) * U x).im) =
        ∫ x, (testD i (q.postcompCLM Complex.imCLM)) x * u x := by
      apply integral_congr_ae
      filter_upwards [Complex.ofRealCLM.coeFn_compLpL u] with x hx
      rw [show U x = (u x : ℂ) from hx,radial_weak_postcomp_lineDeriv]
      simp only [Complex.imCLM_apply,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,zero_add]
    rw [hL,hR,← radial_weak_real_integral,← radial_weak_real_integral]
    exact h _

private theorem radial_transformed_distribution_deriv (i : Axis) {u v : FourierLp}
    (h : (v : 𝓢'(Space3,ℂ)) = ∂_{axis i} (u : 𝓢'(Space3,ℂ))) :
    ⇑(𝓕 v : FourierLp) =ᵐ[volume]
      fun k => (2 * (Real.pi : ℂ) * Complex.I) * (⟪k,axis i⟫_ℝ : ℂ) * (𝓕 u : FourierLp) k := by
  let w (k : Space3) : ℂ := ⟪k,axis i⟫_ℝ
  let c : ℂ := 2 * (Real.pi : ℂ) * Complex.I
  let b (k : Space3) := c * w k
  have hcont : Continuous b := by dsimp [b,w]; fun_prop
  have hm (a : FourierLp) : LocallyIntegrable (⇑(𝓕 a : FourierLp)) volume :=
    (Lp.memLp _).locallyIntegrable (by norm_num)
  apply ae_eq_of_integral_contDiff_smul_eq (hm v) ((hm u).continuous_mul hcont)
  intro φ hφ hc
  let Ψ := (hc.comp_left (map_zero Complex.ofRealCLM)).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp hφ)
  have he := congrArg (fun a : 𝓢'(Space3,ℂ) => 𝓕 a) h
  rw [Lp.fourier_toTemperedDistribution_eq,TemperedDistribution.fourier_lineDerivOp_eq,
    Lp.fourier_toTemperedDistribution_eq] at he
  have ht := congrArg (fun a : 𝓢'(Space3,ℂ) => a Ψ) he
  have hw : w.HasTemperateGrowth := by dsimp [w]; fun_prop
  simp only [smul_apply,TemperedDistribution.smulLeftCLM_apply_apply,Lp.toTemperedDistribution_apply] at ht
  change (∫ k, Ψ k • (𝓕 v : FourierLp) k) = c • ∫ k,
    (SchwartzMap.smulLeftCLM ℂ w Ψ) k • (𝓕 u : FourierLp) k at ht
  rw [← integral_smul] at ht
  change (∫ k, Ψ k • (𝓕 v : FourierLp) k) = ∫ k, Ψ k * (b k * (𝓕 u : FourierLp) k)
  rw [ht]
  apply integral_congr_ae
  filter_upwards with k
  rw [SchwartzMap.smulLeftCLM_apply hw]
  simp only [smul_eq_mul,b]
  ring

/-- An L² weak real derivative against real Schwartz tests transforms to
the literal Cartesian angular Fourier multiplier, as a Lebesgue a.e. equality. -/
theorem radial_angularFourier_weak_derivative (i : Axis) {u v : PhysicalL2}
    (h : ∀ q : Test, ⟪scalarL2 q,v⟫_ℝ = -⟪scalarL2 (testD i q),u⟫_ℝ) :
    ⇑(angularFourierL2 v) =ᵐ[volume] derivWeight i (angularFourierL2 u) := by
  let U := Complex.ofRealCLM.compLpL 2 volume u
  let V := Complex.ofRealCLM.compLpL 2 volume v
  have hF : ⇑(𝓕 V : FourierLp) =ᵐ[volume]
      fun k => (2 * (Real.pi : ℂ) * Complex.I) * (⟪k,axis i⟫_ℝ : ℂ) * (𝓕 U : FourierLp) k :=
    radial_transformed_distribution_deriv i (radial_weak_deriv_distribution i h)
  change ⇑(angularScaleLp (𝓕 V)) =ᵐ[volume]
    derivWeight i (angularScaleLp (𝓕 U))
  filter_upwards [angularScaleLp_ae (𝓕 V),angularScaleLp_ae (𝓕 U),angularRep_qmp.ae hF]
    with k hV hU he
  have hAxis : ⟪k, axis i⟫_ℝ = k i := by simp [axis,EuclideanSpace.inner_single_right]
  rw [hV, derivWeight,hU,angularRep,angularRep,he,real_inner_smul_left,hAxis]
  simp only [Complex.real_smul,Complex.ofReal_mul]
  have hc : ((angularUnit⁻¹ : ℝ) : ℂ) * (2 * (Real.pi : ℂ)) = 1 := by
    exact_mod_cast (inv_mul_cancel₀ angularUnit_pos.ne')
  linear_combination (((k i : ℝ) : ℂ) * Complex.I * (angularFactor : ℂ) *
    (𝓕 U : FourierLp) (angularUnit⁻¹ • k)) * hc

/-- Inversion reconstructs any real spatial L² slot from its angular spectrum. -/
theorem radial_angularFourier_inverse (u : PhysicalL2) :
    realInverseAngular (angularFourierL2 u) = u := by
  let v := realInverseAngular (angularFourierL2 u) - u
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_right,real_inverse_pair,angularFourierL2_real_inner,sub_self]

/-- A real spatial L² slot gives an angular spectrum fixed by conjugate reflection. -/
theorem radial_angularFourier_reality (u : PhysicalL2) :
    (fun k => conj (angularFourierL2 u (-k))) =ᵐ[volume] ⇑(angularFourierL2 u) := by
  have hTest (v : Test) : mateLp (angularFourierL2 (scalarL2 v)) =
      angularFourierL2 (scalarL2 v) := by
    apply Lp.ext
    have hn := Measure.measurePreserving_neg (volume : Measure Space3)
    filter_upwards [mateLp_ae (angularFourierL2 (scalarL2 v)),
      angularFourierL2_schwartz v,hn.quasiMeasurePreserving.ae (angularFourierL2_schwartz v)]
      with k hm hv hnv
    change mateLp (angularFourierL2 (v.toLp 2 volume)) k = _ at hm
    change mateLp (angularFourierL2 (v.toLp 2 volume)) k = angularFourierL2 (v.toLp 2 volume) k
    rw [hm]
    change conj (angularFourierL2 (v.toLp 2 volume) (-k)) =
      angularFourierL2 (v.toLp 2 volume) k
    rw [hnv, hv]
    simpa only [transformSchwartz_apply] using transform_conj_neg v k
  have hDense : DenseRange scalarL2 :=
    SchwartzMap.denseRange_toLpCLM (E := Space3) (F := ℝ) (μ := (volume : Measure Space3))
      (p := 2) (by norm_num)
  have h : mateLp (angularFourierL2 u) = angularFourierL2 u := hDense.induction_on u
    (isClosed_eq (mateLp.continuous.comp angularFourierL2.continuous) angularFourierL2.continuous) hTest
  exact (mateLp_ae (angularFourierL2 u)).symm.trans (congrArg
    (fun p : FourierLp => (p : Space3 → ℂ)) h).eventuallyEq

end QG.Scalar.Geometry.Dirichlet
