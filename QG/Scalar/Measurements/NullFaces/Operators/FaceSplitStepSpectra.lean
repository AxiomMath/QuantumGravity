import QG.Scalar.Measurements.NullFaces.Operators.FaceTensorCut
import QG.Scalar.Measurements.NullFaces.Operators.FacePassiveCut

/-! Energy and occupation laws on the original coherent subspaces. -/

noncomputable section
open Filter MeasureTheory Set
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory
open QG.ScalarModel QG.Boson QG.Recognition QG.Witness

open private faceCoherentSpace faceCoherentHilbert faceCoherentVector faceCoherent_total
  faceSwap_map_mem_of_total faceSwap_pairTotal from QG.Scalar.Measurements.NullFaces.Operators.FaceSelectedFock
open private faceEnergyPhase faceEnergyPhase_add from QG.Scalar.Measurements.NullFaces.Operators.FaceCombinedEnergy
open private faceStepEnergy_splitPhase from QG.Scalar.Measurements.NullFaces.Operators.FacePassiveCut

variable {H : Hilbert} {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}
  {e : Space3 → ℝ} {w : s → ℝ}

private theorem faceRestrictedSpectrum {I : Type} (g : I → H.E) (A : Spectrum H)
    (hg : ∀ t i, ∃ j, A.bounded (wave t) (g i) = g j) :
    ∃ B : Spectrum (faceCoherentHilbert g),
      (∀ v, B.law v = A.law (v : H.E)) ∧
      ∀ t (v : (faceCoherentHilbert g).E), (B.bounded (wave t) v : H.E) = A.bounded (wave t) v := by
  let S := faceCoherentSpace g
  have hMem (t : ℝ) (v : S) : A.bounded (wave t) (v : H.E) ∈ S := by
    apply faceSwap_map_mem_of_total (faceCoherent_total g)
      ((A.bounded (wave t)).comp S.subtypeL) S (Submodule.isClosed_topologicalClosure _)
    intro i
    change A.bounded (wave t) (g i) ∈ S
    obtain ⟨j, hj⟩ := hg t i
    rw [hj]
    exact (faceCoherentVector g j).2
  let U (t : ℝ) : Unitary (faceCoherentHilbert g) (faceCoherentHilbert g) :=
    { toFun := fun v => ⟨_, hMem t v⟩
      invFun := fun v => ⟨_, hMem (-t) v⟩
      left_inv := fun v => Subtype.ext (by
        change faceEnergyPhase A (-t) (faceEnergyPhase A t v) = (v : H.E)
        rw [faceEnergyPhase_add, neg_add_cancel]
        change A.bounded (wave 0) v = (v : H.E)
        rw [waveZero, boundedOne])
      right_inv := fun v => Subtype.ext (by
        change faceEnergyPhase A t (faceEnergyPhase A (-t) v) = (v : H.E)
        rw [faceEnergyPhase_add, add_neg_cancel]
        change A.bounded (wave 0) v = (v : H.E)
        rw [waveZero, boundedOne])
      map_add' := fun x y => Subtype.ext ((A.bounded (wave t)).map_add x y)
      map_smul' := fun c x => Subtype.ext ((A.bounded (wave t)).map_smul c x)
      norm_map' := fun x => (faceEnergyPhase A t).norm_map (x : H.E) }
  have hGroup (t q : ℝ) (v : S) : U t (U q v) = U (t + q) v :=
    Subtype.ext (faceEnergyPhase_add A t q (v : H.E))
  have hChar (i : I) (t : ℝ) :
      ⟪faceCoherentVector g i, U t (faceCoherentVector g i)⟫_ℂ = ∫ z, wave t z ∂A.law (g i) :=
    boundedDiag A (waveBB t) (g i)
  obtain ⟨B, _, hWave⟩ := spectralOfCharacters wave waveBB waveZero waveAdd waveNeg
    waveDetermines U hGroup (faceCoherent_total g) (fun i => A.finite (g i)) hChar
  have hAct (t : ℝ) (v : S) : (B.bounded (wave t) v : H.E) = A.bounded (wave t) v :=
    congrArg (fun y : S => (y : H.E)) (hWave t v).symm
  refine ⟨B, fun v => ?_, hAct⟩
  let := A.finite (v : H.E)
  let := B.finite v
  apply Measure.ext_of_charFun
  ext t
  rw [← waveChar, ← waveChar, ← boundedDiag A (waveBB t), ← boundedDiag B (waveBB t)]
  change ⟪(v : H.E), (B.bounded (wave t) v : H.E)⟫_ℂ =
    ⟪(v : H.E), A.bounded (wave t) v⟫_ℂ
  rw [hAct]

variable (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)

include hu in
theorem faceSelectedStepRestricted_exists (he : Measurable e)
    (hSupport : ∀ i : s, ∀ᵐ k ∂volume, e k ≠ w i → u i k = 0) :
    ∃ B : Spectrum (faceSelectedFock F u s),
      (∀ v, B.law v = (faceStepEnergy F he).law (v : H.E)) ∧
      ∀ t c, B.bounded (wave t) (faceSelectedExp F u s c) =
        faceSelectedExp F u s (faceStepCoordinates w t c) := by
  obtain ⟨B, hLaw, hAct⟩ := faceRestrictedSpectrum
    (fun c : s → ℂ => F.expVec (faceModeWave u s c)) (faceStepEnergy F he)
    (fun t c => ⟨_, faceStepEnergy_exp_mode F he t hu c hSupport⟩)
  refine ⟨B, hLaw, fun t c => Subtype.ext ?_⟩
  rw [hAct]
  exact faceStepEnergy_exp_mode F he t hu c hSupport

include hOrtho in
theorem faceRemainderStepRestricted_exists (he : Measurable e)
    (hSupport : ∀ i : s, ∀ᵐ k ∂volume, e k ≠ w i → u i k = 0) :
    ∃ R : Spectrum (faceRemainderFock F u s),
      (∀ v, R.law v = (faceStepEnergy F he).law (v : H.E)) ∧
      ∀ t (g : {f : Amp // Amplitude f}),
        let r := (g : Amp) - faceFamilyAmplitude u s g
        let hR := amplitude_sub g.2 (faceFamilyAmplitude_valid hu s g)
        R.bounded (wave t) (faceRemainderExp F u s g) =
          faceRemainderExp F u s ⟨faceStepPhase e t r, faceStepPhase_valid he t hR⟩ := by
  let g (f : {f : Amp // Amplitude f}) := F.expVec ((f : Amp) - faceFamilyAmplitude u s f)
  have hPhase (t : ℝ) (f : {f : Amp // Amplitude f}) :
      let r := (f : Amp) - faceFamilyAmplitude u s f
      let hr := amplitude_sub f.2 (faceFamilyAmplitude_valid hu s f)
      (faceStepEnergy F he).bounded (wave t) (g f) =
        g ⟨faceStepPhase e t r, faceStepPhase_valid he t hr⟩ := by
    dsimp only
    dsimp only [g]
    rw [faceStepEnergy_exp F he t (amplitude_sub f.2 (faceFamilyAmplitude_valid hu s f))]
    have hPerp := faceFamilyAmplitude_remainder_orthogonal (s := s) hu hOrtho f.2
    have hQ (i : ι) (hi : i ∈ s) :
        pairAmp (u i) (faceStepPhase e t ((f : Amp) - faceFamilyAmplitude u s f)) = 0 := by
      rw [faceStepPhase_pair t (⟨i, hi⟩ : s) (hSupport ⟨i, hi⟩), hPerp i hi, mul_zero]
    rw [faceFamilyAmplitude_zero_of_orthogonal hQ, sub_zero]
  obtain ⟨R, hLaw, hAct⟩ := faceRestrictedSpectrum g (faceStepEnergy F he)
    (fun t f => ⟨_, hPhase t f⟩)
  refine ⟨R, hLaw, fun t f => Subtype.ext ?_⟩
  rw [hAct]
  exact hPhase t f

theorem faceStepEnergy_splitLaw (he : Measurable e)
    (hSupport : ∀ i : s, ∀ᵐ k ∂volume, e k ≠ w i → u i k = 0)
    (B : Spectrum (faceSelectedFock F u s))
    (hB : ∀ t c, B.bounded (wave t) (faceSelectedExp F u s c) =
      faceSelectedExp F u s (faceStepCoordinates w t c)) :
    ∃ R : Spectrum (faceRemainderFock F u s),
      (∀ v, R.law v = (faceStepEnergy F he).law (v : H.E)) ∧
      ∀ v r, (faceStepEnergy F he).law ((faceSelectedSplit F hu hOrtho).pair v r) =
        faceCombinedLaw B R v r := by
  obtain ⟨R, hLaw, hAct⟩ := faceRemainderStepRestricted_exists F hu hOrtho he hSupport
  let T := faceSelectedSplit (s := s) F hu hOrtho
  obtain ⟨A, hA, hWave⟩ := faceCombinedEnergy_exists T B R
  have hEq (t : ℝ) : (faceStepEnergy F he).bounded (wave t) = A.bounded (wave t) := by
    apply onTotal (faceSwap_pairTotal T (faceSelectedExp_total F u s)
      (show Total (faceRemainderExp F u s) from faceCoherent_total _))
    rintro ⟨c, g⟩
    rw [hWave, hB, hAct, faceStepEnergy_splitPhase F hu hOrtho he hSupport]
  exact ⟨R, hLaw, fun v r => (faceSpectrum_same_wave_law
    (fun t x => DFunLike.congr_fun (hEq t) x) (T.pair v r)).trans (hA v r)⟩

end QG.Scalar.Laboratory
