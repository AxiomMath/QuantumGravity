import QG.Scalar.Fields.Peierls.WaitWeakFourierPair

/-! Canonical Fourier duality between a homogeneous chart direction and
an inhomogeneous Legendre direction. -/

noncomputable section

open Filter MeasureTheory Set
open scoped ComplexConjugate ContDiff Topology

namespace QG.Scalar.Fields

open ScalarModel QG.Geometry QG.Geometry.Hamiltonian QG.Scalar.Geometry
open private boundaryConfig boundaryMomentum boundaryConfig_memLp boundaryMomentum_memLp
  angularFourierL2_spatial_product from QG.Scalar.Fields.Peierls.WaitBoundaryFourier
open private fibrePair positionSpectrum_screen momentumSpectrum_screen from QG.Scalar.Fields.Peierls.PeierlsBoundaryForm
open private spatialCutoff_product_spectral_pair from QG.Scalar.Fields.Peierls.WaitWeakFourierPair
open private scalarCutoffTest from QG.Scalar.Geometry.Dirichlet.ScalarApproxCutoff

private theorem spatialCutoff_integrable {f : Function3} (h : Integrable f) (n : ℕ) :
    Integrable (fun x => sobolevCutoff n x * f x) :=
  h.bdd_mul (sobolevCutoff n).continuous.aestronglyMeasurable (.of_forall fun x => by
    rw [Real.norm_of_nonneg (sobolevCutoff n).nonneg]
    exact (sobolevCutoff n).le_one)

private theorem spatialCutoff_integral_tendsto {f : Function3} (h : Integrable f) :
    Tendsto (fun n => ∫ x, sobolevCutoff n x * f x) atTop (𝓝 (∫ x, f x)) := by
  apply tendsto_integral_of_dominated_convergence (fun x => ‖f x‖)
    (fun n => (spatialCutoff_integrable h n).aestronglyMeasurable) h.norm
  · exact fun n => .of_forall fun x => by
      rw [norm_mul, Real.norm_of_nonneg (sobolevCutoff n).nonneg]
      exact mul_le_of_le_one_left (norm_nonneg _) (sobolevCutoff n).le_one
  · exact .of_forall fun x => tendsto_const_nhds.congr' (by
      filter_upwards [eventually_in_sobolevBall x] with n hn
      rw [(sobolevCutoff n).one_of_mem_closedBall (Metric.ball_subset_closedBall hn), one_mul])

/-- The configuration slot is measured in the Dirichlet completion,
and its spectrum is specified through the three spatial derivatives. -/
structure HomogeneousBoundarySpectrum (U : Space3 → Direction) (q p : Amp) : Prop where
  smooth : ∀ a n, ContDiff ℝ (n : ℕ) (boundaryConfig U a)
  config : ∀ a, MemLp (boundaryConfig U a) 6 volume
  gradient : ∀ a j, MemLp (partialD (boundaryConfig U a) j) 2 volume
  momentum : ∀ a, MemLp (boundaryMomentum U a) 2 volume
  gradientFourier : ∀ a j, ⇑(angularFourierL2 ((gradient a j).toLp _)) =ᵐ[volume]
    fun k => Complex.I * (k j : ℂ) * q k a
  momentumFourier : ∀ a, ⇑(angularFourierL2 ((momentum a).toLp _)) =ᵐ[volume] fun k => p k a

/-- The mixed spatial pairing converges to the full spectral ADM form.
An inverse radial frequency on the second momentum suffices. -/
theorem cutoffCanonicalForm_of_mixedFourier {U V : Space3 → Direction} {q p : Amp}
    (hU : HomogeneousBoundarySpectrum U q p) (hV : CanonicalDirectionL2 V)
    (hV₀ : ∀ a, MemLp (fun k => ‖k‖⁻¹ • canonicalMomentumFourier hV k a) 2 volume) :
    Tendsto (fun n => ∫ x, sobolevCutoff n x * pairing (U x) (V x)) atTop
      (𝓝 (spectralBoundaryForm q p (canonicalConfigFourier hV) (canonicalMomentumFourier hV))) := by
  let Q := canonicalConfigFourier hV
  let P := canonicalMomentumFourier hV
  have hFirst (a : Component) : Integrable (fun k => conj (q k a) * P k a) ∧
      Tendsto (fun n => ∫ x, sobolevCutoff n x * (boundaryConfig U a x * boundaryMomentum V a x))
        atTop (𝓝 ((∫ k, conj (q k a) * P k a).re)) :=
    spatialCutoff_product_spectral_pair (hU.smooth a) (hU.config a) (hU.gradient a)
      (boundaryMomentum_memLp hV a) (hV₀ a) (hU.gradientFourier a)
  have hSecond (a : Component) : Integrable (fun k => conj (p k a) * Q k a) ∧
      Tendsto (fun n => ∫ x, sobolevCutoff n x * (boundaryMomentum U a x * boundaryConfig V a x))
        atTop (𝓝 ((∫ k, conj (p k a) * Q k a).re)) := by
    have hp := hU.momentum a
    have hQ := boundaryConfig_memLp hV a
    have he : (fun k => conj (angularFourierL2 (hp.toLp _) k) * Q k a) =ᵐ[volume]
        fun k => conj (p k a) * Q k a := by
      filter_upwards [hU.momentumFourier a] with k hk
      rw [hk]
    refine ⟨((Lp.memLp (angularFourierL2 (hp.toLp _))).star.integrable_mul
      (Lp.memLp (angularFourierL2 (hQ.toLp _)))).congr he, ?_⟩
    convert spatialCutoff_integral_tendsto (hp.integrable_mul hQ) using 2
    exact ((angularFourierL2_spatial_product hp hQ).trans (congrArg Complex.re (integral_congr_ae he))).symm
  have hIf (a : Component) (n : ℕ) : Integrable (fun x => sobolevCutoff n x *
      (boundaryConfig U a x * boundaryMomentum V a x)) := by
    have hC := (scalarCutoffTest _ (hU.smooth a) n).memLp 2 volume
    apply (hC.integrable_mul (boundaryMomentum_memLp hV a)).congr
    exact .of_forall fun x => by
      change (boundaryConfig U a x * sobolevCutoff n x) * boundaryMomentum V a x = _
      ring
  have hIs (a : Component) (n : ℕ) : Integrable (fun x => sobolevCutoff n x *
      (boundaryMomentum U a x * boundaryConfig V a x)) :=
    spatialCutoff_integrable ((hU.momentum a).integrable_mul (boundaryConfig_memLp hV a)) n
  have hL := (tendsto_finsetSum Finset.univ (fun a _ => (hFirst a).2)).sub
    (tendsto_finsetSum Finset.univ (fun a _ => (hSecond a).2))
  change Tendsto _ atTop (𝓝 ((∫ k, (∑ a, conj (q k a) * P k a) -
      ∑ a, conj (p k a) * Q k a).re))
  rw [integral_sub (integrable_finsetSum _ fun a _ => (hFirst a).1)
      (integrable_finsetSum _ fun a _ => (hSecond a).1),
    integral_finsetSum _ (fun a _ => (hFirst a).1), integral_finsetSum _ (fun a _ => (hSecond a).1),
    Complex.sub_re, Complex.re_sum, Complex.re_sum]
  refine hL.congr ?_
  intro n
  rw [← integral_finsetSum _ (fun a _ => hIf a n), ← integral_finsetSum _ (fun a _ => hIs a n),
    ← integral_sub (integrable_finsetSum _ fun a _ => hIf a n)
      (integrable_finsetSum _ fun a _ => hIs a n)]
  apply integral_congr_ae
  exact .of_forall fun x => by
    simp [pairing, dot3, boundaryConfig, boundaryMomentum, Fintype.sum_sum_type,
      Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum]
    ring

end QG.Scalar.Fields
