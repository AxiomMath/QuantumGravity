import QG.Scalar.Measurements.NullFaces.Operators.FaceStepEnergy
import QG.Scalar.Measurements.NullFaces.Operators.FacePassivePath

/-! Copied oscillator energy takes the identical step value in each selected mode. -/

noncomputable section

open Filter MeasureTheory
open scoped Classical ComplexConjugate InnerProductSpace

namespace QG.Scalar.Laboratory

open QG.ScalarModel QG.Boson QG.Recognition

variable {H : Hilbert} {hbar : ℝ} {ι : Type} {u : ι → Amp} {s : Finset ι}
  {e : Space3 → ℝ} {w : s → ℝ}

def faceStepCoordinates (w : s → ℝ) (t : ℝ) (c : s → ℂ) : s → ℂ :=
  fun i => wave t (w i) * c i

theorem faceStepCoordinates_add (w : s → ℝ) (t q : ℝ) (c : s → ℂ) :
    faceStepCoordinates w t (faceStepCoordinates w q c) = faceStepCoordinates w (t + q) c := by
  funext i
  simp only [faceStepCoordinates, waveAdd, Pi.mul_apply, mul_assoc]

@[simp] theorem faceStepCoordinates_zero (w : s → ℝ) (c : s → ℂ) :
    faceStepCoordinates w 0 c = c := by
  funext i
  simp only [faceStepCoordinates, waveZero, Pi.one_apply, one_mul]

private theorem faceStepCoordinates_inner (w : s → ℝ) (t : ℝ) (c d : s → ℂ) :
    (∑ i, conj (faceStepCoordinates w t c i) * faceStepCoordinates w t d i) =
      ∑ i, conj (c i) * d i := by
  apply Finset.sum_congr rfl
  intro i _
  have h := congrFun (waveAdd (-t) t) (w i)
  rw [neg_add_cancel, waveZero, waveNeg] at h
  change 1 = conj (wave t (w i)) * wave t (w i) at h
  simp only [faceStepCoordinates, map_mul]
  rw [show conj (wave t (w i)) * conj (c i) * (wave t (w i) * d i) =
      (conj (wave t (w i)) * wave t (w i)) * (conj (c i) * d i) by ring, ← h, one_mul]

theorem faceStepPhase_modeWave (t : ℝ) (c : s → ℂ)
    (hSupport : ∀ i : s, ∀ᵐ k ∂volume, e k ≠ w i → u i k = 0) :
    faceStepPhase e t (faceModeWave u s c) =ᵐ[volume] faceModeWave u s (faceStepCoordinates w t c) := by
  have hAll : ∀ᵐ k ∂volume, ∀ i : s, e k ≠ w i → u i k = 0 :=
    ae_all_iff.mpr hSupport
  filter_upwards [hAll] with k hk
  funext a
  simp only [faceStepPhase, faceModeWave, faceStepCoordinates, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : e k = w i
  · rw [h, mul_assoc]
  · rw [hk i h]
    simp

theorem faceStepPhase_pair (t : ℝ) {f : Amp} (i : s)
    (hSupport : ∀ᵐ k ∂volume, e k ≠ w i → u i k = 0) :
    pairAmp (u i) (faceStepPhase e t f) = wave t (w i) * pairAmp (u i) f := by
  rw [pairAmp, pairAmp, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hSupport] with k hk
  by_cases h : e k = w i
  · simp only [faceStepPhase, Pi.smul_apply, smul_eq_mul, h, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  · rw [hk h]
    simp

theorem faceStepExp_congr (F : Fock H hbar) {f g : Amp}
    (hf : Amplitude f) (hg : Amplitude g) (h : f =ᵐ[volume] g) :
    F.expVec f = F.expVec g := by
  apply (faceFockSectors F).ext
  intro n
  have hAll : ∀ᵐ k : Shell n ∂volume, ∀ i, f (k i) = g (k i) :=
    ae_all_iff.mpr fun i => (Measure.quasiMeasurePreserving_eval
      (fun _ : Fin n => (volume : Measure Space3)) i).ae h
  filter_upwards [F.exponential f hf n, F.exponential g hg n, hAll]
    with k hf' hg' hk
  change F.wave n (F.expVec f) k = F.wave n (F.expVec g) k
  rw [hf', hg']
  funext a
  simp only [exponentialSector, hk]

theorem faceStepEnergy_exp_mode (F : Fock H hbar) (he : Measurable e) (t : ℝ)
    (hu : ∀ i, Amplitude (u i)) (c : s → ℂ)
    (hSupport : ∀ i : s, ∀ᵐ k ∂volume, e k ≠ w i → u i k = 0) :
    (faceStepEnergy F he).bounded (wave t) (F.expVec (faceModeWave u s c)) =
      F.expVec (faceModeWave u s (faceStepCoordinates w t c)) := by
  rw [faceStepEnergy_exp F he t (faceModeWave_valid hu c)]
  exact faceStepExp_congr F (faceStepPhase_valid he t (faceModeWave_valid hu c))
    (faceModeWave_valid hu _) (faceStepPhase_modeWave t c hSupport)

variable (F : Fock H hbar) (hu : ∀ i, Amplitude (u i))
  (hOrtho : ∀ i j, pairAmp (u i) (u j) = if i = j then 1 else 0)

include hu hOrtho in
private theorem faceSelectedStepUnitary_exists (w : s → ℝ) (t : ℝ) :
    ∃ U : Unitary (faceSelectedFock F u s) (faceSelectedFock F u s),
      ∀ c, U (faceSelectedExp F u s c) = faceSelectedExp F u s (faceStepCoordinates w t c) := by
  let g (c : s → ℂ) := faceSelectedExp F u s (faceStepCoordinates w t c)
  have hRange : Set.range g = Set.range (faceSelectedExp F u s) := by
    ext x
    constructor
    · rintro ⟨c,rfl⟩
      exact ⟨_,rfl⟩
    · rintro ⟨c,rfl⟩
      refine ⟨faceStepCoordinates w (-t) c, ?_⟩
      simp only [g, faceStepCoordinates_add, add_neg_cancel, faceStepCoordinates_zero]
  have hTotal : Total g := (totalSpan _).mpr (hRange ▸ (totalSpan _).mp (faceSelectedExp_total F u s))
  apply totalEquiv (faceSelectedExp_total F u s) hTotal
  ext c d
  simp only [Matrix.gram_apply, g, faceSelectedExp_inner F hu hOrtho, faceStepCoordinates_inner]

def faceSelectedStepUnitary (w : s → ℝ) (t : ℝ) :
    Unitary (faceSelectedFock F u s) (faceSelectedFock F u s) :=
  (faceSelectedStepUnitary_exists F hu hOrtho w t).choose

theorem faceSelectedStepUnitary_exp (w : s → ℝ) (t : ℝ) (c : s → ℂ) :
    faceSelectedStepUnitary F hu hOrtho w t (faceSelectedExp F u s c) =
      faceSelectedExp F u s (faceStepCoordinates w t c) :=
  (faceSelectedStepUnitary_exists F hu hOrtho w t).choose_spec c

private theorem faceSelectedStepUnitary_add (w : s → ℝ) (t q : ℝ)
    (a : (faceSelectedFock F u s).E) :
    faceSelectedStepUnitary F hu hOrtho w t (faceSelectedStepUnitary F hu hOrtho w q a) =
      faceSelectedStepUnitary F hu hOrtho w (t + q) a := by
  have h : (faceSelectedStepUnitary F hu hOrtho w q).trans (faceSelectedStepUnitary F hu hOrtho w t) =
      faceSelectedStepUnitary F hu hOrtho w (t + q) := by
    apply unitaryOnTotal (faceSelectedExp_total F u s)
    intro c
    rw [LinearIsometryEquiv.trans_apply, faceSelectedStepUnitary_exp F hu hOrtho w q c,
      faceSelectedStepUnitary_exp F hu hOrtho w t (faceStepCoordinates w q c),
      faceSelectedStepUnitary_exp F hu hOrtho w (t + q) c, faceStepCoordinates_add]
  exact DFunLike.congr_fun h a

theorem faceSelectedStepSpectrum_exists (he : Measurable e)
    (hSupport : ∀ i : s, ∀ᵐ k ∂volume, e k ≠ w i → u i k = 0) :
    ∃ B : Spectrum (faceSelectedFock F u s),
      (∀ c : s → ℂ, B.law (faceSelectedExp F u s c) =
        (faceStepEnergy F he).law (F.expVec (faceModeWave u s c))) ∧
      ∀ t a, faceSelectedStepUnitary F hu hOrtho w t a = B.bounded (wave t) a := by
  refine spectralOfCharacters wave waveBB waveZero waveAdd waveNeg waveDetermines
    (faceSelectedStepUnitary F hu hOrtho w) (faceSelectedStepUnitary_add F hu hOrtho w)
    (faceSelectedExp_total F u s) (fun c => (faceStepEnergy F he).finite _) ?_
  intro c t
  rw [faceSelectedStepUnitary_exp, ← boundedDiag _ (waveBB t), faceStepEnergy_exp_mode F he t hu c hSupport]
  rfl

end QG.Scalar.Laboratory
