import QG.Scalar.Fields.Peierls.PeierlsBoundaryForm
import QG.Scalar.Fields.Peierls.WaitCanonicalBoundary

/-! Plancherel for the spatial ADM form in angular frequency. -/

noncomputable section
open Filter MeasureTheory
open scoped Classical ComplexConjugate FourierTransform InnerProductSpace

namespace QG.Scalar.Fields
open ScalarModel Boson QG.Geometry QG.Scalar.Geometry QG.Geometry.Hamiltonian

open private fibrePair from QG.Scalar.Fields.Peierls.PeierlsBoundaryForm
open private angularScaleLp angularScaleLp_norm angularScaleLp_ae angularRep angularRep_qmp
  angularUnit angularUnit_pos realInverseAngular realInverseAngular_toLp_ae
  inverseReal_eq_angularInv from QG.Scalar.Geometry.Dirichlet.Plancherel

set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1600000

private theorem angularInv_real {f : Space3 → ℂ}
    (hf : (fun k => conj (f (-k))) =ᵐ[volume] f) (x : Space3) :
    conj (𝓕⁻ f (angularUnit⁻¹ • x)) = 𝓕⁻ f (angularUnit⁻¹ • x) := by
  rw [Real.fourierInv_eq', ← integral_conj]
  calc
    _ = ∫ k : Space3,
        conj (Complex.exp (↑(2 * Real.pi * ⟪-k, angularUnit⁻¹ • x⟫_ℝ) * Complex.I) • f (-k)) :=
      (integral_neg_eq_self _ volume).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [hf] with k hk
      simp only [smul_eq_mul, map_mul, hk, inner_neg_left, Complex.ofReal_mul, Complex.ofReal_neg,
        ← Complex.exp_conj, map_neg, Complex.conj_ofReal, Complex.conj_I]
      congr 2
      ring

private theorem angularInv_toLp_ae {f : Space3 → ℂ} (h₁ : Integrable f) (h₂ : MemLp f 2 volume)
    (hreal : (fun k => conj (f (-k))) =ᵐ[volume] f) :
    ⇑(angularScaleLp (𝓕⁻ (h₂.toLp f))) =ᵐ[volume] fun x => (inverseReal f x : ℂ) := by
  apply (angularScaleLp_ae _).trans
  filter_upwards [angularRep_qmp.ae (QG.Geometry.fourierInv_ae_eq_Lp h₁ h₂)] with x hx
  rw [inverseReal_eq_angularInv]
  simp only [angularRep, hx, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, Complex.ofReal_mul]
  congr 1
  have h := congrArg Complex.im (angularInv_real hreal x)
  apply Complex.ext
  · rfl
  · simp only [hx, Complex.conj_im] at h
    simp only [Complex.ofReal_im]
    linarith

private theorem inverseReal_pair_plancherel {f g : Space3 → ℂ}
    (hf₁ : Integrable f) (hg₁ : Integrable g)
    (hf₂ : MemLp f 2 volume) (hg₂ : MemLp g 2 volume)
    (hfR : (fun k => conj (f (-k))) =ᵐ[volume] f)
    (hgR : (fun k => conj (g (-k))) =ᵐ[volume] g) :
    (∫ x, inverseReal f x * inverseReal g x) =
        (∫ k, conj (f k) * g k).re := by
  let F : FourierLp := hf₂.toLp f
  let G : FourierLp := hg₂.toLp g
  let D : FourierLp →ₗᵢ[ℝ] FourierLp := ⟨angularScaleLp.toLinearMap, angularScaleLp_norm⟩
  let : InnerProductSpace ℝ FourierLp := InnerProductSpace.complexToReal
  have hA := D.inner_map_map (𝓕⁻ F) (𝓕⁻ G)
  have hB := (Lp.fourierTransformₗᵢ Space3 ℂ).symm.inner_map_map F G
  have he : (⟪D (𝓕⁻ F), D (𝓕⁻ G)⟫_ℂ).re = (⟪F, G⟫_ℂ).re := by
    exact hA.trans (congrArg Complex.re hB)
  simp only [L2.inner_def] at he
  have hfg : (fun k => ⟪F k, G k⟫_ℂ) =ᵐ[volume] fun k => conj (f k) * g k := by
    filter_upwards [hf₂.coeFn_toLp, hg₂.coeFn_toLp] with k hf hg
    change ⟪(hf₂.toLp f) k, (hg₂.toLp g) k⟫_ℂ = _
    rw [hf, hg, RCLike.inner_apply']
  have hDfg : (fun x => ⟪D (𝓕⁻ F) x, D (𝓕⁻ G) x⟫_ℂ) =ᵐ[volume]
      fun x => ((inverseReal f x * inverseReal g x : ℝ) : ℂ) := by
    filter_upwards [angularInv_toLp_ae hf₁ hf₂ hfR, angularInv_toLp_ae hg₁ hg₂ hgR]
      with x hf hg
    change ⟪angularScaleLp (𝓕⁻ F) x, angularScaleLp (𝓕⁻ G) x⟫_ℂ = _
    rw [hf, hg, RCLike.inner_apply', Complex.conj_ofReal, Complex.ofReal_mul]
  rw [integral_congr_ae hfg, integral_congr_ae hDfg, integral_complex_ofReal, Complex.ofReal_re] at he
  exact he

/-- The angular Fourier slots of a real spatial L² direction. -/
def BoundarySpectrumL2 (f : Amp) : Prop :=
  ∀ a, Integrable (fun k => f k a) ∧ MemLp (fun k => f k a) 2 volume ∧
    (fun k => conj (f (-k) a)) =ᵐ[volume] fun k => f k a

/-- Reconstruct all four ADM slots from their angular Fourier representatives. -/
def boundaryInverseDirection (q p : Amp) (x : Space3) : Direction :=
  ⟨Matrix.of fun i j => inverseReal (fun k => q k (tt i j)) x,
    Matrix.of fun i j => inverseReal (fun k => p k (tt i j)) x,
    inverseReal (fun k => q k sc) x, inverseReal (fun k => p k sc) x⟩

private theorem boundaryProduct_plancherel {q p : Amp}
    (hq : BoundarySpectrumL2 q) (hp : BoundarySpectrumL2 p) :
    (∫ x, ∑ a, inverseReal (fun k => q k a) x * inverseReal (fun k => p k a) x) =
      (∫ k, fibrePair (q k) (p k)).re := by
  have hq₂ (a : Component) : MemLp (inverseReal (fun k => q k a)) 2 volume :=
    (Lp.memLp (realInverseAngular ((hq a).2.1.toLp _))).ae_eq
      (realInverseAngular_toLp_ae (hq a).1 (hq a).2.1)
  have hp₂ (a : Component) : MemLp (inverseReal (fun k => p k a)) 2 volume :=
    (Lp.memLp (realInverseAngular ((hp a).2.1.toLp _))).ae_eq
      (realInverseAngular_toLp_ae (hp a).1 (hp a).2.1)
  have hcross (a : Component) : Integrable (fun x =>
      inverseReal (fun k => q k a) x * inverseReal (fun k => p k a) x) :=
    (hq₂ a).integrable_mul (hp₂ a)
  have hcross' (a : Component) : Integrable (fun k => conj (q k a) * p k a) :=
    (hq a).2.1.star.integrable_mul (hp a).2.1
  unfold fibrePair
  rw [integral_finsetSum _ (fun a _ => hcross a),
    integral_finsetSum _ (fun a _ => hcross' a)]
  simp only [Complex.re_sum]
  exact Finset.sum_congr rfl fun a _ =>
    inverseReal_pair_plancherel (hq a).1 (hp a).1 (hq a).2.1 (hp a).2.1 (hq a).2.2 (hp a).2.2

/-- The full spatial Lebesgue form equals the spectral form on the L² slots.
The scalar term is included with the same orientation as the tensor term. -/
theorem fullCanonicalForm_plancherel {q p Q P : Amp}
    (hq : BoundarySpectrumL2 q) (hp : BoundarySpectrumL2 p)
    (hQ : BoundarySpectrumL2 Q) (hP : BoundarySpectrumL2 P) :
    fullCanonicalForm (boundaryInverseDirection q p) (boundaryInverseDirection Q P) =
      spectralBoundaryForm q p Q P := by
  have h₂ {f : Amp} (hf : BoundarySpectrumL2 f) (a : Component) :
      MemLp (inverseReal (fun k => f k a)) 2 volume :=
    (Lp.memLp (realInverseAngular ((hf a).2.1.toLp _))).ae_eq
      (realInverseAngular_toLp_ae (hf a).1 (hf a).2.1)
  have hqp : Integrable (fun x =>
      ∑ a, inverseReal (fun k => q k a) x * inverseReal (fun k => P k a) x) :=
    integrable_finsetSum _ fun a _ => (h₂ hq a).integrable_mul (h₂ hP a)
  have hpq : Integrable (fun x =>
      ∑ a, inverseReal (fun k => p k a) x * inverseReal (fun k => Q k a) x) :=
    integrable_finsetSum _ fun a _ => (h₂ hp a).integrable_mul (h₂ hQ a)
  have hqp' : Integrable (fun k => fibrePair (q k) (P k)) :=
    integrable_finsetSum _ fun a _ => (hq a).2.1.star.integrable_mul (hP a).2.1
  have hpq' : Integrable (fun k => fibrePair (p k) (Q k)) :=
    integrable_finsetSum _ fun a _ => (hp a).2.1.star.integrable_mul (hQ a).2.1
  unfold fullCanonicalForm spectralBoundaryForm
  have he (x : Space3) : pairing (boundaryInverseDirection q p x) (boundaryInverseDirection Q P x) =
      (∑ a, inverseReal (fun k => q k a) x * inverseReal (fun k => P k a) x) -
      (∑ a, inverseReal (fun k => p k a) x * inverseReal (fun k => Q k a) x) := by
    simp only [pairing, boundaryInverseDirection, dot3, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Fintype.sum_unique, tt, sc, Matrix.of_apply]
    ring
  simp_rw [he]
  rw [integral_sub hqp hpq, boundaryProduct_plancherel hq hP, boundaryProduct_plancherel hp hQ,
    integral_sub hqp' hpq', Complex.sub_re]

/-- On chart lifts with square-integrable slots, the full spatial ADM
boundary form equals the physical amplitude symplectic form. -/
theorem fullCanonicalForm_chart_lifts (c : Constants) {u v : Amp}
    (hu : AmpCore c u) (hv : AmpCore c v) (U V : Space3 → ℂ) (Y Z : Axis → Space3 → ℂ)
    (hq : BoundarySpectrumL2 (boundaryMetricSpectrum c (boundaryPositionSpectrum u) U))
    (hp : BoundarySpectrumL2 (boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum u) Y))
    (hQ : BoundarySpectrumL2 (boundaryMetricSpectrum c (boundaryPositionSpectrum v) V))
    (hP : BoundarySpectrumL2 (boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum v) Z)) :
    fullCanonicalForm
      (boundaryInverseDirection (boundaryMetricSpectrum c (boundaryPositionSpectrum u) U)
        (boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum u) Y))
      (boundaryInverseDirection (boundaryMetricSpectrum c (boundaryPositionSpectrum v) V)
        (boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum v) Z)) =
      sourceSymplectic c (ampLp (toAmp c u)) (ampLp (toAmp c v)) :=
  (fullCanonicalForm_plancherel hq hp hQ hP).trans (spectralBoundaryForm_chart_lifts c hu hv U V Y Z)

end QG.Scalar.Fields
