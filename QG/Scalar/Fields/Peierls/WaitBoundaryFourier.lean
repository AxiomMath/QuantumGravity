import QG.Scalar.Fields.Peierls.WaitAngularFourier
import QG.Scalar.Fields.Peierls.PeierlsBoundarySpatial
import QG.Scalar.Fields.Peierls.PeierlsGaugeEnergy

/-! Plancherel for the actual real spatial Legendre slots. -/

noncomputable section

open Filter MeasureTheory
open scoped FourierTransform InnerProductSpace ComplexConjugate

namespace QG.Scalar.Fields

open ScalarModel Boson QG.Geometry.Hamiltonian QG.Scalar.Geometry
open private angularScaleLp angularScaleLp_norm from QG.Scalar.Geometry.Dirichlet.Plancherel
open private fibrePair positionSpectrum_screen momentumSpectrum_screen from QG.Scalar.Fields.Peierls.PeierlsBoundaryForm

/-- Angular Fourier transformation preserves the real pairing on spatial
Lebesgue L². Both unconstrained Legendre slots may have noncompact support. -/
theorem angularFourierL2_real_inner (f g : PhysicalL2) :
    (⟪angularFourierL2 f, angularFourierL2 g⟫_ℂ).re = ⟪f, g⟫_ℝ := by
  let D : FourierLp →ₗᵢ[ℝ] FourierLp := ⟨angularScaleLp.toLinearMap, angularScaleLp_norm⟩
  let : InnerProductSpace ℝ FourierLp := InnerProductSpace.complexToReal
  let F := Complex.ofRealCLM.compLpL 2 volume f
  let G := Complex.ofRealCLM.compLpL 2 volume g
  change (⟪D (𝓕 F), D (𝓕 G)⟫_ℂ).re = _
  calc
    _ = (⟪𝓕 F, 𝓕 G⟫_ℂ).re := D.inner_map_map _ _
    _ = (⟪F, G⟫_ℂ).re := congrArg Complex.re
      ((Lp.fourierTransformₗᵢ Space3 ℂ).inner_map_map F G)
    _ = ⟪f, g⟫_ℝ := by
      simp only [L2.inner_def]
      have he : (fun k => ⟪F k, G k⟫_ℂ) =ᵐ[volume]
          fun k => ((⟪f k, g k⟫_ℝ : ℝ) : ℂ) := by
        filter_upwards [Complex.ofRealCLM.coeFn_compLpL f, Complex.ofRealCLM.coeFn_compLpL g] with k hf hg
        rw [show F k = (f k : ℂ) from hf, show G k = (g k : ℂ) from hg]
        simp [mul_comm]
      rw [integral_congr_ae he, integral_complex_ofReal, Complex.ofReal_re]

private theorem angularFourierL2_spatial_product {f g : Space3 → ℝ}
    (hf : MemLp f 2 volume) (hg : MemLp g 2 volume) :
    (∫ x, f x * g x) = (∫ k,
      conj (angularFourierL2 (hf.toLp f) k) * angularFourierL2 (hg.toLp g) k).re := by
  have h := angularFourierL2_real_inner (hf.toLp f) (hg.toLp g)
  simp only [L2.inner_def] at h
  have he : (fun x => ⟪hf.toLp f x, hg.toLp g x⟫_ℝ) =ᵐ[volume] fun x => f x * g x := by
    filter_upwards [hf.coeFn_toLp, hg.coeFn_toLp] with x hx hy
    rw [hx, hy, Real.inner_apply, mul_comm]
  rw [integral_congr_ae he] at h
  simpa only [RCLike.inner_apply'] using h.symm

private def boundaryConfig (U : Space3 → Direction) (a : Component) (x : Space3) : ℝ :=
  Sum.elim (fun ij : Axis × Axis => (U x).metric ij.1 ij.2) (fun _ => (U x).phi) a

private def boundaryMomentum (U : Space3 → Direction) (a : Component) (x : Space3) : ℝ :=
  Sum.elim (fun ij : Axis × Axis => (U x).momentum ij.1 ij.2) (fun _ => (U x).pi) a

private theorem boundaryConfig_memLp {U : Space3 → Direction} (hU : CanonicalDirectionL2 U)
    (a : Component) : MemLp (boundaryConfig U a) 2 volume := by
  rcases a with ⟨i,j⟩ | a
  · exact hU.metric i j
  · exact hU.scalar

private theorem boundaryMomentum_memLp {U : Space3 → Direction} (hU : CanonicalDirectionL2 U)
    (a : Component) : MemLp (boundaryMomentum U a) 2 volume := by
  rcases a with ⟨i,j⟩ | a
  · exact hU.momentum i j
  · exact hU.scalarMomentum

/-- Configuration spectrum of the exact ADM tensor and scalar slots. -/
def canonicalConfigFourier {U : Space3 → Direction} (hU : CanonicalDirectionL2 U) : Amp :=
  fun k a => angularFourierL2 ((boundaryConfig_memLp hU a).toLp _) k

/-- Momentum spectrum of the exact ADM tensor and scalar slots. -/
def canonicalMomentumFourier {U : Space3 → Direction} (hU : CanonicalDirectionL2 U) : Amp :=
  fun k a => angularFourierL2 ((boundaryMomentum_memLp hU a).toLp _) k

/-- The full form on the real spatial slots agrees with the angular
spectral form, including both scalar terms and their signs. -/
theorem fullCanonicalForm_angularFourier {U V : Space3 → Direction}
    (hU : CanonicalDirectionL2 U) (hV : CanonicalDirectionL2 V) :
    fullCanonicalForm U V = spectralBoundaryForm (canonicalConfigFourier hU)
      (canonicalMomentumFourier hU) (canonicalConfigFourier hV) (canonicalMomentumFourier hV) := by
  let q := canonicalConfigFourier hU
  let p := canonicalMomentumFourier hU
  let Q := canonicalConfigFourier hV
  let P := canonicalMomentumFourier hV
  have hqp (a : Component) : Integrable (fun x => boundaryConfig U a x * boundaryMomentum V a x) := (boundaryConfig_memLp hU a).integrable_mul (boundaryMomentum_memLp hV a)
  have hpq (a : Component) : Integrable (fun x => boundaryMomentum U a x * boundaryConfig V a x) := (boundaryMomentum_memLp hU a).integrable_mul (boundaryConfig_memLp hV a)
  have hiqp (a : Component) : Integrable (fun k => conj (q k a) * P k a) :=
    (Lp.memLp (angularFourierL2 ((boundaryConfig_memLp hU a).toLp _))).star.integrable_mul
      (Lp.memLp (angularFourierL2 ((boundaryMomentum_memLp hV a).toLp _)))
  have hipq (a : Component) : Integrable (fun k => conj (p k a) * Q k a) :=
    (Lp.memLp (angularFourierL2 ((boundaryMomentum_memLp hU a).toLp _))).star.integrable_mul
      (Lp.memLp (angularFourierL2 ((boundaryConfig_memLp hV a).toLp _)))
  have hpoint (x : Space3) :
      pairing (U x) (V x) =
        (∑ a, boundaryConfig U a x * boundaryMomentum V a x) -
        ∑ a, boundaryMomentum U a x * boundaryConfig V a x := by
    simp [pairing, dot3, boundaryConfig, boundaryMomentum, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    ring
  change (∫ x, pairing (U x) (V x)) = (∫ k, fibrePair (q k) (P k) - fibrePair (p k) (Q k)).re
  simp_rw [hpoint]
  unfold fibrePair
  rw [integral_sub (integrable_finsetSum _ fun a _ => hqp a) (integrable_finsetSum _ fun a _ => hpq a),
    integral_sub (integrable_finsetSum _ fun a _ => hiqp a) (integrable_finsetSum _ fun a _ => hipq a)]
  simp only [integral_finsetSum _ (fun a _ => hqp a), integral_finsetSum _ (fun a _ => hpq a),
    integral_finsetSum _ (fun a _ => hiqp a), integral_finsetSum _ (fun a _ => hipq a),
    Complex.sub_re, Complex.re_sum]
  congr 1
  · exact Finset.sum_congr rfl fun a _ =>
      angularFourierL2_spatial_product (boundaryConfig_memLp hU a) (boundaryMomentum_memLp hV a)
  · exact Finset.sum_congr rfl fun a _ =>
      angularFourierL2_spatial_product (boundaryMomentum_memLp hU a) (boundaryConfig_memLp hV a)

/-- Exact angular Fourier descriptions of two spatial ADM lifts identify
their uncut pairing with the symplectic form of the physical amplitudes.
The spectral argument needs only the unweighted energy and physical
amplitude memberships of the free coordinates. -/
theorem fullCanonicalForm_of_chartFourier {c : Constants} {U V : Space3 → Direction}
    (hU : CanonicalDirectionL2 U) (hV : CanonicalDirectionL2 V) {u v : Amp}
    (hu : Amplitude u) (hv : Amplitude v)
    (huA : Amplitude (toAmp c u)) (hvA : Amplitude (toAmp c v))
    (a b : Space3 → ℂ) (Y Z : Axis → Space3 → ℂ)
    (hq : canonicalConfigFourier hU =ᵐ[volume] boundaryMetricSpectrum c (boundaryPositionSpectrum u) a)
    (hp : canonicalMomentumFourier hU =ᵐ[volume] boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum u) Y)
    (hQ : canonicalConfigFourier hV =ᵐ[volume] boundaryMetricSpectrum c (boundaryPositionSpectrum v) b)
    (hP : canonicalMomentumFourier hV =ᵐ[volume] boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum v) Z) :
    fullCanonicalForm U V = sourceSymplectic c (ampLp (toAmp c u)) (ampLp (toAmp c v)) := by
  rw [fullCanonicalForm_angularFourier hU hV]
  have he : spectralBoundaryForm (canonicalConfigFourier hU) (canonicalMomentumFourier hU)
      (canonicalConfigFourier hV) (canonicalMomentumFourier hV) =
      spectralBoundaryForm (boundaryMetricSpectrum c (boundaryPositionSpectrum u) a)
        (boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum u) Y)
        (boundaryMetricSpectrum c (boundaryPositionSpectrum v) b)
        (boundaryADMMomentumSpectrum c (boundaryMomentumSpectrum v) Z) := by
    unfold spectralBoundaryForm
    congr 1
    apply integral_congr_ae
    filter_upwards [hq, hp, hQ, hP] with k h₁ h₂ h₃ h₄
    rw [h₁,h₂,h₃,h₄]
  rw [he, spectralBoundaryForm_lifts c (positionSpectrum_screen hu) (momentumSpectrum_screen hu)
    (positionSpectrum_screen hv) (momentumSpectrum_screen hv),
    (spectralBoundaryForm_free c huA hvA).2, sourceSymplectic_apply, ampLp_inner huA hvA]

end QG.Scalar.Fields
