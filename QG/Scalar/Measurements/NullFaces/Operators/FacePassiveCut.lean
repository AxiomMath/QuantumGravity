import QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedStepEnergy
import QG.Scalar.Measurements.NullFaces.Operators.FaceCombinedEnergy

/-! The exact passive path commutes with all combined step-energy spectral cuts. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition

variable {H Y : Hilbert} {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}
  {e : Space3 → ℝ} {w : s → ℝ}

open private faceCoherent_total faceSwap_pairTotal from QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock

variable (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)

private theorem faceSelected_merge (c : s → ℂ) {r : Amp} (hr : Amplitude r)
    (hPerp : ∀ i ∈ s, pairAmp (u i) r = 0) :
    F.expVec (faceModeWave u s c + r) =
      (faceSelectedSplit (s := s) F hu hOrtho).pair
        (faceSelectedExp F u s c) (faceRemainderExp F u s ⟨r, hr⟩) := by
  let f := faceModeWave u s c + r
  have hf : Amplitude f := amplitude_add (faceModeWave_valid hu c) hr
  have hC (i : s) : pairAmp (u i) f = c i := by
    rw [pair_add_right (faceModeWave_valid hu c) hr (hu i), faceModeWave_coord hu hOrtho,
      hPerp i i.2, add_zero]
  have hP0 := faceFamilyAmplitude_zero_of_orthogonal hPerp
  have hF : f - faceFamilyAmplitude u s f = r - faceFamilyAmplitude u s r := by
    change faceModeWave u s c + r - faceFamilyAmplitude u s (faceModeWave u s c + r) = _
    rw [faceFamilyAmplitude_add hu (faceModeWave_valid hu c) hr,
      faceModeWave_self hu hOrtho, hP0, add_zero, add_sub_cancel_left, sub_zero]
  have h := faceSelectedSplit_coherent (s := s) F hu hOrtho ⟨f, hf⟩
  change F.expVec f = (faceSelectedSplit (s := s) F hu hOrtho).pair
    (faceSelectedExp F u s fun i => pairAmp (u i) f)
    (faceRemainderExp F u s ⟨f, hf⟩) at h
  rw [funext hC] at h
  rw [h]
  congr 1
  exact Subtype.ext (congrArg F.expVec hF)

private theorem faceStepPhase_add (e : Space3 → ℝ) (t : ℝ) (f g : Amp) :
    faceStepPhase e t (f + g) = faceStepPhase e t f + faceStepPhase e t g := by
  funext k
  exact smul_add _ _ _

private theorem faceStepEnergy_splitPhase (he : Measurable e)
    (hSupport : ∀ i : s, ∀ᵐ k ∂volume, e k ≠ w i → u i k = 0)
    (t : ℝ) (c : s → ℂ) (g : {g : Amp // Amplitude g}) :
    let r := (g : Amp) - faceFamilyAmplitude u s g
    let hR := amplitude_sub g.2 (faceFamilyAmplitude_valid hu s g)
    let q := faceStepPhase e t r
    let hQ := faceStepPhase_valid he t hR
    (faceStepEnergy F he).bounded (wave t)
      ((faceSelectedSplit (s := s) F hu hOrtho).pair
        (faceSelectedExp F u s c) (faceRemainderExp F u s g)) =
      (faceSelectedSplit (s := s) F hu hOrtho).pair
        (faceSelectedExp F u s (faceStepCoordinates w t c)) (faceRemainderExp F u s ⟨q, hQ⟩) := by
  let r := (g : Amp) - faceFamilyAmplitude u s g
  have hR := amplitude_sub g.2 (faceFamilyAmplitude_valid hu s g)
  have hPerp : ∀ i ∈ s, pairAmp (u i) r = 0 :=
    faceFamilyAmplitude_remainder_orthogonal hu hOrtho g.2
  have hRemainder : faceRemainderExp F u s ⟨r, hR⟩ = faceRemainderExp F u s g := by
    apply Subtype.ext
    change F.expVec (r - faceFamilyAmplitude u s r) = F.expVec r
    rw [faceFamilyAmplitude_zero_of_orthogonal hPerp, sub_zero]
  let q := faceStepPhase e t r
  have hQ := faceStepPhase_valid he t hR
  have hPerpQ (i : ι) (hi : i ∈ s) : pairAmp (u i) q = 0 := by
    change pairAmp (u (⟨i, hi⟩ : s)) (faceStepPhase e t r) = 0
    rw [faceStepPhase_pair t ⟨i, hi⟩ (hSupport ⟨i, hi⟩), hPerp i hi, mul_zero]
  change (faceStepEnergy F he).bounded (wave t)
      ((faceSelectedSplit (s := s) F hu hOrtho).pair (faceSelectedExp F u s c)
        (faceRemainderExp F u s g)) =
      (faceSelectedSplit (s := s) F hu hOrtho).pair
        (faceSelectedExp F u s (faceStepCoordinates w t c)) (faceRemainderExp F u s ⟨q, hQ⟩)
  rw [← hRemainder, ← faceSelected_merge F hu hOrtho c hR hPerp,
    faceStepEnergy_exp F he t (amplitude_add (faceModeWave_valid hu c) hR),
    ← faceSelected_merge F hu hOrtho (faceStepCoordinates w t c) hQ hPerpQ]
  rw [faceStepPhase_add]
  exact faceStepExp_congr F
    (amplitude_add (faceStepPhase_valid he t (faceModeWave_valid hu c)) hQ)
    (amplitude_add (faceModeWave_valid hu _) hQ)
    ((faceStepPhase_modeWave t c hSupport).add EventuallyEq.rfl)

private theorem faceStepCoordinates_passiveLeft (w : s → ℝ) (t θ : ℝ) (a b : s → ℂ) :
    faceStepCoordinates w t (facePassiveLeft θ a b) =
      facePassiveLeft θ (faceStepCoordinates w t a) (faceStepCoordinates w t b) := by
  funext i
  simp only [faceStepCoordinates, facePassiveLeft]
  ring

private theorem faceStepCoordinates_passiveRight (w : s → ℝ) (t θ : ℝ) (a b : s → ℂ) :
    faceStepCoordinates w t (facePassiveRight θ a b) =
      facePassiveRight θ (faceStepCoordinates w t a) (faceStepCoordinates w t b) := by
  funext i
  simp only [faceStepCoordinates, facePassiveRight]
  ring

variable (J : Split H (faceSelectedFock F u s) Y)

/-- The two step energies are the actual system symbol and its restriction to
the selected copies. The exact passive path commutes with their combined
spectral measure, for every angle and every measurable energy set. -/
theorem facePassiveStepEnergy_exists (he : Measurable e)
    (hSupport : ∀ i : s, ∀ᵐ k ∂volume, e k ≠ w i → u i k = 0) :
    ∃ (B : Spectrum (faceSelectedFock F u s)) (C : Spectrum Y),
      (∀ c : s → ℂ, B.law (faceSelectedExp F u s c) =
        (faceStepEnergy F he).law (F.expVec (faceModeWave u s c))) ∧
      (∀ v a, C.law (J.pair v a) = faceCombinedLaw (faceStepEnergy F he) B v a) ∧
      (∀ t v a, C.bounded (wave t) (J.pair v a) =
        J.pair ((faceStepEnergy F he).bounded (wave t) v) (B.bounded (wave t) a)) ∧
      ∀ θ (E : Set ℝ), MeasurableSet E → ∀ v : Y.E,
        C.P E (facePassivePath F hu hOrtho J θ v) = facePassivePath F hu hOrtho J θ (C.P E v) := by
  obtain ⟨B, hAux, hAuxTime⟩ := faceSelectedStepSpectrum_exists F hu hOrtho he hSupport
  obtain ⟨C, hCombined, hTime⟩ := faceCombinedEnergy_exists J (faceStepEnergy F he) B
  refine ⟨B, C, hAux, hCombined, hTime, fun θ E hE v => ?_⟩
  apply faceEnergy_commute_of_character C (facePassivePath F hu hOrtho J θ) _ hE v
  intro t
  let U := facePassivePath F hu hOrtho J θ
  let D := faceSelectedSplit (s := s) F hu hOrtho
  let A := C.bounded (wave t)
  have hR : Total (faceRemainderExp F u s) := faceCoherent_total _
  have hTotal := faceSwap_pairTotal J (faceSwap_pairTotal D (faceSelectedExp_total F u s) hR)
    (faceSelectedExp_total F u s)
  have hComm : A.comp U.toLinearIsometry.toContinuousLinearMap =
      U.toLinearIsometry.toContinuousLinearMap.comp A := by
    apply onTotal hTotal
    rintro ⟨⟨a,g⟩,b⟩
    change C.bounded (wave t) (facePassivePath F hu hOrtho J θ
      (J.pair ((faceSelectedSplit (s := s) F hu hOrtho).pair (faceSelectedExp F u s a)
        (faceRemainderExp F u s g)) (faceSelectedExp F u s b))) =
      facePassivePath F hu hOrtho J θ (C.bounded (wave t)
        (J.pair ((faceSelectedSplit (s := s) F hu hOrtho).pair (faceSelectedExp F u s a)
          (faceRemainderExp F u s g)) (faceSelectedExp F u s b)))
    simp only [facePassivePath_pair, hTime, ← hAuxTime, faceSelectedStepUnitary_exp F hu hOrtho w t,
      faceStepEnergy_splitPhase F hu hOrtho he hSupport,
      faceStepCoordinates_passiveLeft, faceStepCoordinates_passiveRight]
  exact DFunLike.congr_fun hComm

end QG.Scalar.Laboratory
