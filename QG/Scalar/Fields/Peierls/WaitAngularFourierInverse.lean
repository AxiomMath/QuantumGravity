import QG.Scalar.Fields.Peierls.WaitAngularFourierLinear
import QG.Scalar.Fields.Peierls.WaitAngularFourierOrder
import QG.Scalar.Fields.Peierls.PeierlsBoundarySpatial

/-! Recover the real spatial slot from its angular L² Fourier spectrum. -/

noncomputable section

open Filter MeasureTheory
open scoped ComplexConjugate ContDiff ENNReal FourierTransform InnerProductSpace SchwartzMap Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Boson.Labels QG.Scalar.Geometry QG.Scalar.Geometry.Dirichlet
open private angularRep angularUnit angularUnit_pos angularFactor angularFactor_sq
  realInverseAngular realInverseAngular_toLp_ae inverseReal_eq_angularInv from QG.Scalar.Geometry.Dirichlet.Plancherel
open private momentumDecay momentumDecay_memLp from QG.Scalar.Geometry.Dirichlet.Fourier
open private angularFourierL2_schwartz from QG.Scalar.Fields.Peierls.WaitMomentumFourier
open private angularInv_toLp_ae from QG.Scalar.Fields.Peierls.PeierlsBoundarySpatial
open private angularScaleLp angularScaleLp_norm from QG.Scalar.Geometry.Dirichlet.Plancherel
open private transformSchwartz_formula complexify from QG.Boson.Labels.Fourier

private theorem inverseReal_transformSchwartz (f : Test) (x : Space3) :
    inverseReal (transformSchwartz f) x = f x := by
  let H : 𝓢(Space3, ℂ) := 𝓕 (complexify f)
  let F (k : Space3) : ℂ := Complex.exp (↑(angularUnit * ⟪k,x⟫_ℝ) * Complex.I) • H k
  have he (k : Space3) :
      Complex.exp (↑(angularUnit * ⟪k,angularUnit⁻¹ • x⟫_ℝ) * Complex.I) • transformSchwartz f k =
        angularFactor • F (angularUnit⁻¹ • k) := by
    rw [transformSchwartz_formula]
    change _ = angularFactor • (Complex.exp
      (↑(angularUnit * ⟪angularUnit⁻¹ • k, x⟫_ℝ) * Complex.I) • H (angularUnit⁻¹ • k))
    rw [real_inner_smul_left, real_inner_smul_right]
    change (_ : ℂ) • ((angularFactor : ℂ) * H (angularUnit⁻¹ • k)) = _
    rw [← smul_comm]
    rfl
  have hH : (∫ k, F k) = (f x : ℂ) := by
    calc
      (∫ k, F k) = 𝓕⁻ (H : Space3 → ℂ) x := by rw [Real.fourierInv_eq']; rfl
      _ = (𝓕⁻ H) x := (congrFun (SchwartzMap.fourierInv_coe H) x).symm
      _ = (f x : ℂ) := by rw [show H = 𝓕 (complexify f) from rfl, FourierTransform.fourierInv_fourier_eq]; rfl
  rw [inverseReal_eq_angularInv]
  unfold angularRep
  rw [Real.fourierInv_eq']
  change (angularFactor • (∫ k, Complex.exp (↑(angularUnit * ⟪k,angularUnit⁻¹ • x⟫_ℝ) *
    Complex.I) • transformSchwartz f k)).re = _
  rw [integral_congr_ae (Eventually.of_forall he), integral_smul,
    Measure.integral_comp_inv_smul_of_nonneg volume F angularUnit_pos.le,
    finrank_euclideanSpace, Fintype.card_fin, hH, smul_smul, smul_smul,
    ← pow_two, angularFactor_sq, one_smul, Complex.ofReal_re]

private theorem realInverseAngular_angularFourierL2_test (f : Test) :
    realInverseAngular (angularFourierL2 (f.toLp 2 volume)) = f.toLp 2 volume := by
  have hF : angularFourierL2 (f.toLp 2 volume) = (transformSchwartz f).toLp 2 volume := by
    apply Lp.ext
    exact (angularFourierL2_schwartz f).trans ((transformSchwartz f).coeFn_toLp 2 volume).symm
  rw [hF]
  apply Lp.ext
  filter_upwards [realInverseAngular_toLp_ae (transformSchwartz f).integrable
    ((transformSchwartz f).memLp 2 volume), f.coeFn_toLp 2 volume] with x hxf hx
  exact hxf.trans ((inverseReal_transformSchwartz f x).trans hx.symm)

/-- An integrable representative of the angular L² spectrum reconstructs
its original real spatial slot almost everywhere. -/
theorem slotFourier_inverse_ae {f : Function3} (H : SpatialLpJets 2 1 f) {s : Space3 → ℂ}
    (hs : Integrable s) (h : slotFourier f H.value =ᵐ[volume] s) :
    f =ᵐ[volume] inverseReal s := by
  obtain ⟨g,hg,_⟩ := exists_l2_cutoff 1 f H.smooth H.mem
  have h₀ : Tendsto (fun n => (g n).toLp 2 volume) atTop (𝓝 (H.value.toLp f)) :=
    tendsto_cutoffDerivative (a := []) H.value (hg [] (by simp))
  have hL := (realInverseAngular.continuous.tendsto _).comp ((angularFourierL2.continuous.tendsto _).comp h₀)
  have hInv : realInverseAngular (angularFourierL2 (H.value.toLp f)) = H.value.toLp f :=
    tendsto_nhds_unique (hL.congr fun n => realInverseAngular_angularFourierL2_test (g n)) h₀
  have h₂ : MemLp s 2 volume := (Lp.memLp (angularFourierL2 (H.value.toLp f))).ae_eq h
  have he : angularFourierL2 (H.value.toLp f) = h₂.toLp s := Lp.ext (h.trans h₂.coeFn_toLp.symm)
  rw [he] at hInv
  exact H.value.coeFn_toLp.symm.trans ((congrArg (fun a : PhysicalL2 => ⇑a) hInv.symm).eventuallyEq.trans
    (realInverseAngular_toLp_ae hs h₂))

/-- Two Euclidean L² derivatives suffice for absolute integrability of the
angular spectrum in three spatial dimensions. -/
theorem slotFourier_integrable {f : Function3} (H : SpatialLpJets 2 2 f) :
    Integrable (slotFourier f H.value) := by
  let P := angularFourierL2 (H.value.toLp f)
  have hP := memLp_bracket_pow_smul (Lp.memLp P) (angularFourierL2_norm_pow_memLp H)
  have hd : MemLp (fun k => (momentumDecay k : ℂ)) 2 volume := by
    exact momentumDecay_memLp.ofReal
  let _ : ENNReal.HolderTriple 2 2 1 := by
    have h : Real.HolderTriple 2 2 1 := by rw [Real.holderTriple_iff]; norm_num
    simpa using h.ennrealOfReal
  apply (memLp_one_iff_integrable.mp (hd.fun_mul hP)).congr
  refine Eventually.of_forall fun k => ?_
  change (momentumDecay k : ℂ) * (bracket k ^ 2 • P k) = P k
  have he : bracket k ^ 2 = 1 + ‖k‖ ^ 2 := Real.sq_sqrt (by positivity)
  rw [Complex.real_smul, ← mul_assoc, he, momentumDecay, Complex.ofReal_inv,
    inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity)), one_mul]

/-- Inversion also determines the original spectrum among real, integrable
L² spectra. -/
theorem slotFourier_eq_of_inverse {f : Function3} (H : SpatialLpJets 2 2 f) {s : Space3 → ℂ}
    (hs : Integrable s) (h₂ : MemLp s 2 volume) (hR : (fun k => conj (s (-k))) =ᵐ[volume] s)
    (h : f = inverseReal s) : slotFourier f H.value =ᵐ[volume] s := by
  let P := angularFourierL2 (H.value.toLp f)
  have h₁ := slotFourier_integrable H
  have hl : f =ᵐ[volume] inverseReal (⇑P) := slotFourier_inverse_ae (H.lower (by decide)) h₁ .rfl
  have hr : inverseReal (⇑P) =ᵐ[volume] inverseReal s := hl.symm.trans h.eventuallyEq
  have hp := angularInv_toLp_ae h₁ (Lp.memLp P) (angularFourierL2_reality (H.lower (by decide)))
  have hS := angularInv_toLp_ae hs h₂ hR
  rw [Lp.toLp_coeFn P] at hp
  have he : angularScaleLp (𝓕⁻ P) = angularScaleLp (𝓕⁻ (h₂.toLp s)) := by
    apply Lp.ext
    filter_upwards [hp,hS,hr] with k hk hks hkr
    rw [hk, hks, hkr]
  let D : FourierLp →ₗᵢ[ℝ] FourierLp := ⟨angularScaleLp.toLinearMap, angularScaleLp_norm⟩
  have hUnscaled := D.injective he
  have hLp : P = h₂.toLp s := (Lp.fourierTransformₗᵢ Space3 ℂ).symm.injective hUnscaled
  exact (congrArg (fun p : FourierLp => ⇑p) hLp).eventuallyEq.trans h₂.coeFn_toLp

end QG.Scalar.Fields
