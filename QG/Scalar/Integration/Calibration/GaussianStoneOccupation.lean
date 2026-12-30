import QG.Scalar.Integration.Calibration.GaussianCovarianceEnergy
import QG.Scalar.Geometry.Normalization.PriorGaussianMoments

/-! The ordinary Stone second moment on the ambient columns of the original
finite-carrier Gaussian density. -/

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped InnerProductSpace ProbabilityTheory ENNReal

namespace QG.Scalar.Integration

open ScalarModel ScalarModel.BH ScalarModel.BH.Composite Boson Witness Canonical.BH.Calibration Recognition
open QG.Scalar.Geometry QG.Scalar.Geometry.PriorGaussian
open private gaussian_smul from QG.Scalar.Geometry.Normalization.PriorGaussianMoments

set_option autoImplicit false

variable {H : Hilbert} {ħ : ℝ} {p : Prior} {n : ℕ} {S : Tangent}

private theorem ambient_carrier_read (F : Fock H ħ) (D : Difference p n S)
    (κ : Density (fockCarrier F (carrier D))) (f : Amp) :
    (⟨fun j => (κ.vec j : H.E), κ.trace_one⟩ : State H).read (unitaryOp (F.D f)) =
      κ.read (carrierWeyl F (carrier D) f) := by
  apply tsum_congr
  intro j
  exact (Submodule.inner_orthogonalProjectionOnto_eq_of_mem_left _ _).symm

/-- The Gaussian reads the ambient Weyl operators on any amplitude.
Orthogonal directions contribute the ordinary vacuum factor. -/
theorem carrierGaussian_ambientWeyl (F : Fock H ħ) (D : Difference p n S)
    (κ : Density (fockCarrier F (carrier D)))
    (hκ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      κ.read (carrierWeyl F (carrier D) f) = Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ))
    {f : Amp} (hf : Amplitude f) :
    (⟨fun j => (κ.vec j : H.E), κ.trace_one⟩ : State H).read (unitaryOp (F.D f)) =
      Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ) := by
  obtain ⟨u, hu, hU, _, hFactor⟩ := characteristic_factors D hf
  let v := f - u
  have huA := (DifferenceProof.mem_regular.mp hu).1
  have hv : Amplitude v := amplitude_sub hf huA
  have huC : ampLp u ∈ carrier D :=
    hU.symm ▸ ((carrier D).orthogonalProjectionOnto (ampLp f)).property
  have hvC : ampLp v ∈ (carrier D)ᗮ := by
    rw [show ampLp v = ampLp f - ampLp u from ampLp_sub hf huA, hU]
    exact (carrier D).sub_starProjection_mem_orthogonal _
  have hsum : u + v = f := by simp [v, add_sub_cancel]
  have hW : carrierWeyl F (carrier D) f =
      Complex.exp (-(normAmp v ^ 2 / 2 : ℝ) : ℂ) • carrierWeyl F (carrier D) u :=
    (congrArg (carrierWeyl F (carrier D)) hsum.symm).trans
      (carrierWeyl_add_orthogonal _ _ huA hv huC hvC)
  rw [ambient_carrier_read, hFactor, hW, ← hκ u huA huC]
  exact (Recognition.readScale _ _ _).trans (mul_comm _ _)

/-- The ordinary spectral law on the actual, undilated density columns. -/
theorem carrierGaussian_ordinaryLaw (F : Fock H ħ) (D : Difference p n S)
    (κ : Density (fockCarrier F (carrier D)))
    (hκ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      κ.read (carrierWeyl F (carrier D) f) = Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ))
    {f : Amp} (hf : Amplitude f) {A : Spectrum H} (hA : Stone A (fun t => F.D (t • f))) :
    stateLaw (⟨fun j => (κ.vec j : H.E), κ.trace_one⟩ : State H) A =
      gaussianReal 0 (gaussian p n S f).toNNReal := by
  let ρ : State H := ⟨fun j => (κ.vec j : H.E), κ.trace_one⟩
  change stateLaw ρ A = _
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_gaussianReal, ← waveChar, ← readSpectral _ _ (waveBB t)]
  have hW : A.bounded (wave t) = unitaryOp (F.D (t • f)) := by
    ext v
    exact (hA.1 t v).symm
  rw [hW]
  have hChar : ρ.read (unitaryOp (F.D (t • f))) =
      Complex.exp (-(gaussian p n S (t • f) / 2 : ℝ) : ℂ) :=
    carrierGaussian_ambientWeyl F D κ hκ (amplitude_smul (t : ℂ) hf)
  rw [hChar, gaussian_smul D hf,
    Real.coe_toNNReal _ (show 0 ≤ gaussian p n S f by unfold gaussian; positivity)]
  push_cast
  congr 1
  ring

/-- Every actual column is in the ordinary Stone graph and the square
sum of its outputs is the exact Gaussian variance. -/
theorem carrierGaussian_ordinaryGraphMoment (F : Fock H ħ) (D : Difference p n S)
    (κ : Density (fockCarrier F (carrier D)))
    (hκ : ∀ f, Amplitude f → ampLp f ∈ carrier D →
      κ.read (carrierWeyl F (carrier D) f) = Complex.exp (-(gaussian p n S f / 2 : ℝ) : ℂ))
    {f : Amp} (hf : Amplitude f) {A : Spectrum H} (hA : Stone A (fun t => F.D (t • f))) :
    ∃ u : ℕ → H.E, (∀ j, Graph A.operator (κ.vec j : H.E) (u j)) ∧
      HasSum (fun j => ‖u j‖ ^ 2) (gaussian p n S f) := by
  let v := (gaussian p n S f).toNNReal
  let ρ : State H := ⟨fun j => (κ.vec j : H.E), κ.trace_one⟩
  have hLaw : stateLaw ρ A = gaussianReal 0 v := carrierGaussian_ordinaryLaw F D κ hκ hf hA
  have hMem : MemLp id 2 (gaussianReal 0 v) := memLp_id_gaussianReal 2
  have hI : Integrable (fun e : ℝ => e ^ 2) (stateLaw ρ A) := by
    rw [hLaw]
    simpa only [ENNReal.toReal_ofNat, Real.norm_eq_abs, Real.rpow_two, sq_abs, id_eq] using
      hMem.integrable_norm_pow (by decide)
  have hVariance : (∫ e : ℝ, e ^ 2 ∂stateLaw ρ A) = gaussian p n S f := by
    rw [hLaw]
    have hV := variance_eq_sub hMem
    rw [variance_id_gaussianReal] at hV
    change (v : ℝ) = (∫ e : ℝ, e ^ 2 ∂gaussianReal 0 v) -
      (∫ e : ℝ, e ∂gaussianReal 0 v) ^ 2 at hV
    rw [integral_id_gaussianReal] at hV
    simpa [v, Real.coe_toNNReal _ (show 0 ≤ gaussian p n S f by unfold gaussian; positivity)]
      using hV.symm
  obtain ⟨hEach, hSum⟩ := integrable_sum_measure_iff.mp hI
  have hd (j : ℕ) : ρ.vec j ∈ A.operator.domain := by
    apply (multMem A freqMeas _).mpr
    rw [memLp_two_iff_integrable_sq_norm freqMeas.aestronglyMeasurable]
    simpa [Complex.norm_real, Real.norm_eq_abs, freq, sq_abs] using hEach j
  let u (j : ℕ) := A.operator ⟨ρ.vec j, hd j⟩
  have hu (j : ℕ) : Graph A.operator (ρ.vec j) (u j) := ⟨hd j, rfl⟩
  refine ⟨u, hu, ?_⟩
  have hEq (j : ℕ) : ‖u j‖ ^ 2 = ∫ e : ℝ, e ^ 2 ∂A.law (ρ.vec j) := by
    simpa [Complex.norm_real, Real.norm_eq_abs, freq, sq_abs] using graphNorm A freqMeas (hu j)
  simp_rw [hEq]
  rw [← hVariance, stateLaw, integral_sum_measure hI]
  apply Summable.hasSum
  exact hSum.congr fun j => integral_congr_ae
    (ae_of_all _ fun e => Real.norm_of_nonneg (sq_nonneg e))

end QG.Scalar.Integration
