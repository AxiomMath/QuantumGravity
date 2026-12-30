import QG.Scalar.Measurements.NullFaces.Operators.FaceGreenSmoothInfrared
import QG.Scalar.Measurements.NullFaces.Flux.FaceLocalizedWardGreen

/-! The infrared estimate reduced to the normalized original master current, its order-one
probe bound and the original inverse frame. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Topology

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson

attribute [local instance] InnerProductSpace.complexToReal

@[reducible] local instance faceGreenAssemblyRealNormed : NormedSpace ℝ FaceOneBody :=
  (InnerProductSpace.complexToReal (G := FaceOneBody)).toNormedSpace

@[reducible] local instance faceGreenAssemblyInner (N : Submodule ℝ FaceOneBody) : InnerProductSpace ℝ N :=
  Submodule.innerProductSpace N

@[reducible] local instance faceGreenAssemblyNormed (N : Submodule ℝ FaceOneBody) : NormedSpace ℝ N :=
  (faceGreenAssemblyInner N).toNormedSpace

@[reducible] local instance faceGreenAssemblyOpNorm (N : Submodule ℝ FaceOneBody) : Norm (N →L[ℝ] FaceOneBody) :=
  @ContinuousLinearMap.hasOpNorm ℝ ℝ N FaceOneBody _ _ _ _
    (faceGreenAssemblyNormed N) inferInstance (RingHom.id ℝ)

private theorem amplitude_ae {f g : Amp} (hf : Amplitude f) (h : f =ᵐ[volume] g) : Amplitude g := by
  refine ⟨fun i => (hf.1 i).ae_eq (h.fun_comp fun p => p i), ?_⟩
  filter_upwards [hf.2, h] with k hk he
  exact he ▸ hk

/-- Weighting the incident representative of an (i)-rotated label
preserves the amplitude bound and its exact constant. -/
theorem faceGreen_rotated_core {f : Amp} (hf : Amplitude f) (W : Space3 → ℝ)
    (hfw : Amplitude (weightAmp W f)) :
    let v := Complex.I • faceOneBodyOfAmp f hf
    Amplitude (weightAmp W (frameRep v)) ∧ normAmp (weightAmp W (frameRep v)) = normAmp (weightAmp W f) := by
  dsimp only
  have hv : frameRep (Complex.I • faceOneBodyOfAmp f hf : FaceOneBody) =ᵐ[volume] Complex.I • f :=
    (frameRep_smul Complex.I _).trans ((frameRep_ampLp hf).const_smul Complex.I)
  have he : weightAmp W (frameRep (Complex.I • faceOneBodyOfAmp f hf : FaceOneBody)) =ᵐ[volume]
      Complex.I • weightAmp W f := by
    filter_upwards [hv] with k hk
    change (W k : ℂ) • frameRep (Complex.I • faceOneBodyOfAmp f hf : FaceOneBody) k =
      Complex.I • ((W k : ℂ) • f k)
    rw [hk, Pi.smul_apply, smul_comm]
  have hI := amplitude_smul Complex.I hfw
  have ha := amplitude_ae hI he.symm
  refine ⟨ha, ?_⟩
  rw [← ampLp_norm ha, ampLp_congr ha hI he, ampLp_smul _ hfw, norm_smul,
    Complex.norm_I, one_mul, ampLp_norm hfw]

/-- The order-one probe estimate and the order-zero duality of the original
master current give the annulus pairing bound. The normalization is the
dimensionless one, with two in the incident Green identity. -/
theorem faceGreen_master_test {hbar δ B P : ℝ} {e : Amp}
    (Y : Amp → FaceMasterCauchy) (z : FaceMasterCauchy)
    (orderZero orderOne : FaceMasterCauchy → ℝ)
    (hZero : 0 ≤ orderZero z)
    (hCurrent : ∀ w : Amp, Amplitude w →
      |faceMasterCauchySigma B (Y (weightAmp (faceGreenLowAnnulus hbar δ) w)) z| ≤
        orderOne (Y (weightAmp (faceGreenLowAnnulus hbar δ) w)) * orderZero z)
    (hLift : ∀ w : Amp, Amplitude w →
      orderOne (Y (weightAmp (faceGreenLowAnnulus hbar δ) w)) ≤ P * normAmp w)
    (hGreen : ∀ w : Amp, Amplitude w →
      2 * (pairAmp (weightAmp (faceGreenLowAnnulus hbar δ) w) e).im =
        faceMasterCauchySigma B (Y (weightAmp (faceGreenLowAnnulus hbar δ) w)) z) :
    ∀ w : Amp, Amplitude w →
      |(pairAmp (weightAmp (faceGreenLowAnnulus hbar δ) w) e).im| ≤
        (P * orderZero z / 2) * normAmp w := by
  intro w hw
  have hg := congrArg abs (hGreen w hw)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hg
  have h := (hCurrent w hw).trans
    (mul_le_mul_of_nonneg_right (hLift w hw) hZero)
  rw [← hg] at h
  nlinarith only [h]

/-- The same normalized current yields the smooth annular estimate used
in the infrared exhaustion. The lift is bounded against the positive
homogeneous half-energy norm of the actual probe. -/
theorem faceGreen_master_smooth_test {hbar B P : ℝ} {e : Amp}
    (Y : Amp → FaceMasterCauchy) (z : FaceMasterCauchy)
    (orderZero orderOne : FaceMasterCauchy → ℝ) (hZero : 0 ≤ orderZero z)
    (hCurrent : ∀ u : Amp, Annular u → (∃ R : ℝ, R < 1 ∧ ∀ k, R ≤ hbar * ‖k‖ → u k = 0) →
      |faceMasterCauchySigma B (Y u) z| ≤ orderOne (Y u) * orderZero z)
    (hLift : ∀ u : Amp, Annular u → (∃ R : ℝ, R < 1 ∧ ∀ k, R ≤ hbar * ‖k‖ → u k = 0) →
      orderOne (Y u) ≤ P * normAmp (weightAmp (fun k => Real.sqrt (hbar * ‖k‖)) u))
    (hGreen : ∀ u : Amp, Annular u → (∃ R : ℝ, R < 1 ∧ ∀ k, R ≤ hbar * ‖k‖ → u k = 0) →
      2 * (pairAmp u e).im = faceMasterCauchySigma B (Y u) z) :
    ∀ u : Amp, Annular u → (∃ R : ℝ, R < 1 ∧ ∀ k, R ≤ hbar * ‖k‖ → u k = 0) →
      |(pairAmp u e).im| ≤ (P * orderZero z / 2) *
        normAmp (weightAmp (fun k => Real.sqrt (hbar * ‖k‖)) u) := by
  intro u hu hs
  have hg := congrArg abs (hGreen u hu hs)
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at hg
  have h := (hCurrent u hu hs).trans (mul_le_mul_of_nonneg_right (hLift u hu hs) hZero)
  rw [← hg] at h
  nlinarith only [h]

/-- Construct the bounded weight on the specified original rotated closure.
The parameters expose the localized master bound, the unweighted
comparison to incident coordinates, and preservation of the negative
homogeneous half-weight by the same inverse frame. -/
theorem faceGreen_continuousWeight_of_master_core {ι : Type*} {hbar P D U F : ℝ}
    (hh : 0 < hbar) (hP : 0 ≤ P) (hD : 0 ≤ D) (hU : 0 ≤ U) (hF : 0 ≤ F)
    (e : ι → Amp) (he : ∀ z, Amplitude (e z))
    (Tinv : Amp → Amp) (hf : ∀ z, Amplitude (Tinv (e z)))
    (sizeZero : ι → ℝ) (hZero : ∀ z, 0 ≤ sizeZero z)
    (hCompare : ∀ z, normAmp (e z) ≤ U * normAmp (Tinv (e z)))
    (hOrder : ∀ z, sizeZero z ≤ D * normAmp (Tinv (e z)))
    (hTest : ∀ z (u : Amp), Annular u → (∃ R : ℝ, R < 1 ∧ ∀ k, R ≤ hbar * ‖k‖ → u k = 0) →
      |(pairAmp u (e z)).im| ≤ (P * sizeZero z / 2) *
        normAmp (weightAmp (fun k => Real.sqrt (hbar * ‖k‖)) u))
    (hInverse : ∀ z, let m := fun k : Space3 => (Real.sqrt (hbar * ‖k‖))⁻¹
      Amplitude (weightAmp m (e z)) →
      Amplitude (weightAmp m (Tinv (e z))) ∧
        normAmp (weightAmp m (Tinv (e z))) ≤ F * normAmp (weightAmp m (e z)))
    (N : Submodule ℝ FaceOneBody)
    (hN : (N : Set FaceOneBody) ⊆ closure (range fun z => Complex.I • faceOneBodyOfAmp (Tinv (e z)) (hf z))) :
    ∃ C : N →L[ℝ] FaceOneBody, ‖C‖ ≤ 1 + F * (U + P * D / 2) ∧ ∀ v : N,
      frameRep (C v : FaceOneBody) =ᵐ[volume]
        weightAmp (fun k => 1 + (Real.sqrt (hbar * ‖k‖))⁻¹) (frameRep (v : FaceOneBody)) := by
  apply faceGreen_continuousWeight_of_core N _ hN hbar (by positivity)
  rintro _ ⟨z, rfl⟩
  have hz := faceGreen_lowWeight_of_smooth_tests hh (he z) (by positivity [hZero z] :
    0 ≤ P * sizeZero z / 2) (hTest z)
  have hEinv := faceGreen_inverseWeight_of_low (he z) hz
  obtain ⟨hAmpInv, hFinv⟩ := hInverse z hEinv.1
  have hFbound := faceGreen_continuousWeight_of_inverse (hf z) ⟨hAmpInv, hFinv⟩
  obtain ⟨hA, hNorm⟩ := faceGreen_rotated_core (hf z) _ hFbound.1
  refine ⟨hA, ?_⟩
  rw [hNorm, norm_smul, Complex.norm_I, one_mul]
  change _ ≤ (1 + F * (U + P * D / 2)) * ‖ampLp (Tinv (e z))‖
  rw [ampLp_norm (hf z)]
  apply hFbound.2.trans
  have hZeroBound : P * sizeZero z / 2 ≤ (P * D / 2) * normAmp (Tinv (e z)) := by
    have h := mul_le_mul_of_nonneg_left (hOrder z) hP
    nlinarith only [h]
  have hE := hEinv.2.trans (add_le_add (hCompare z) hZeroBound)
  have h := mul_le_mul_of_nonneg_left hE hF
  nlinarith only [h]

end QG.Scalar.Laboratory
